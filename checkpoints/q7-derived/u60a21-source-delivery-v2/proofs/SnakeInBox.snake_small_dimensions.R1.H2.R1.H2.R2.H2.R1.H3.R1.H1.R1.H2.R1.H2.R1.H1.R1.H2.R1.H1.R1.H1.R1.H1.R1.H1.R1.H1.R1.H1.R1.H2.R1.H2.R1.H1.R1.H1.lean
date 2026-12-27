import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 139104933028021)) (leaf 437603017411)) (.fork (.fork (leaf 4407791) (leaf 1247920940039705221737177874552)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 133605898084451)) (leaf 55646835)) (.fork (leaf 68727060930605) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 66524816023605)) (leaf 123705863938193)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 135805726941411)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 42145980485) (leaf 46574649350)) (leaf 136905372803301)) (.fork (leaf 53332287348809) (leaf 95110776053773))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 123709890863261)) (leaf 139103053652125)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4555261)) (leaf 55433817))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 45099130993)) (leaf 4522491)) (.fork (leaf 4522431) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 140200686117023)) (leaf 53332690001951)) (.fork (.fork (leaf 48051224604) (leaf 1030033818471898054197563752480)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4538779) (leaf 445120127705)) (leaf 4555235)) (.fork (leaf 4555201) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 16 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 132506252353681)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 69827243728991) (leaf 112707257475149)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 460020114175) (leaf 53332690001999)) (leaf 906244044492244896076461097006)) (.fork (leaf 4473319) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 72019286777859)) (leaf 54876693)) (.fork (.fork (leaf 132506789404841) (leaf 4260113)) (leaf 172))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 53221707)) (leaf 56892171)) (.fork (leaf 88521223397517) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 460154348287)) (leaf 53331750395977)) (.fork (.fork (leaf 4292909) (leaf 464584073995)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 4563499) (leaf 53286355050)) (leaf 123709622509769)) (.fork (leaf 68727597867061) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 55974555)) (leaf 87420906365063)) (.fork (.fork (leaf 70926889607261) (leaf 841863304062557166928214392852)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 99509359386645)) (leaf 871577492225609516479488393296)) (.fork (leaf 871577492225609516479488393248) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1134023806189564056888371396682)) (leaf 80823433846787)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 117110136348821)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 841863304062557166928214507588)) (leaf 40134925950983)) (.fork (leaf 136905775308983) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 56695539)) (leaf 4497955)) (.fork (.fork (leaf 444985893593) (leaf 4276569)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4325659) (leaf 4440571)) (leaf 134705544077493)) (.fork (leaf 655) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 141304358969585)) (leaf 35737416605737)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 138005287166179)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 76424849481731)) (leaf 110512261111943)) (.fork (leaf 4588027) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 7147429601283)) (leaf 4522397)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4276581)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4342099) (leaf 457335431929)) (leaf 4456943)) (.fork (leaf 138003407855771) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4473299)) (leaf 138004481663099)) (.fork (.fork (leaf 140202833862871) (leaf 26940249612297)) (leaf 141303956300009))) (.fork (.fork (.fork (leaf 4506029) (leaf 4440477)) (leaf 4588001)) (.fork (leaf 22541129293829) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 53385567)) (leaf 4489643)) (.fork (.fork (leaf 575) (leaf 7129)) (leaf 5021748))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4292891)) (leaf 250)) (.fork (leaf 4497955) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4465183)) (leaf 136905372803303)) (.fork (.fork (leaf 4571573) (leaf 737863646672391243276268879882)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4374829) (leaf 4489713)) (leaf 931005867666333555936184696888)) (.fork (leaf 35738356228129) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4473305)) (leaf 4555181)) (.fork (leaf 53008689) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4538769) (leaf 1109271653573455062323789299776)) (leaf 4456865)) (.fork (leaf 52883652708) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(limitC h true)⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 51132995575837)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 70926889525313) (leaf 4342101)) (leaf 53582199))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 1049828770395719859609753681960)) (leaf 140202833862815)) (.fork (leaf 45636067449) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 132504104607917)) (leaf 68725718556749)) (.fork (.fork (leaf 4210971) (leaf 66528305913909)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 57285435) (leaf 123709085556937)) (leaf 111610833232003)) (.fork (leaf 85214097530891) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 911196409186092210184164016176)) (leaf 4309361)) (.fork (.fork (leaf 56548065) (leaf 643)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 53598585) (leaf 62127843434573)) (leaf 131407277777123)) (.fork (leaf 123709085556881) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 123709085573325)) (leaf 35736342749201)) (.fork (.fork (leaf 54909465) (leaf 109410601984131)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 140204578889967)) (leaf 599)) (.fork (leaf 57729259741193) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4506027)) (leaf 4424161)) (.fork (.fork (leaf 118208171532423) (leaf 950815326183454880137059500096)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 109411541508227)) (leaf 4407743)) (.fork (leaf 439213826761) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 135805324288227)) (leaf 48934106603603)) (.fork (.fork (leaf 55528894341157) (leaf 4407695)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 469148033815)) (leaf 55056939)) (.fork (leaf 48856629288) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 136905775440055)) (leaf 4301323)) (.fork (.fork (leaf 4473317) (leaf 47380054034)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 1084509830141125496230477217846)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 76425118900227) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 441898509007)) (leaf 136905775440087)) (.fork (leaf 55269957) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4391269) (leaf 4407755)) (leaf 1143928535577245169356555534414)) (.fork (leaf 473846227747) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 54430590853123)) (leaf 132507057627309)) (.fork (.fork (leaf 44535523156041) (leaf 5021876)) (leaf 4227357))) (.fork (.fork (.fork (leaf 467537224469) (leaf 50064736314)) (leaf 136904298930377)) (.fork (leaf 4211071) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 54712833)) (leaf 464718308107)) (.fork (.fork (leaf 58203051) (leaf 1129071441495734758279226654792)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4587983) (leaf 454113813233)) (leaf 99513654485013)) (.fork (leaf 101716972740661) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 85218258280459)) (leaf 139100905971885)) (.fork (.fork (leaf 4276601) (leaf 4465183)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4243787) (leaf 4522453)) (leaf 822024830477183337389646970892)) (.fork (leaf 52212482138) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 85214097530899)) (leaf 56171187)) (.fork (.fork (leaf 4555179) (leaf 4456849)) (leaf 4235779))) (.fork (.fork (.fork (leaf 122) (leaf 30239724216359)) (leaf 85218258313243)) (.fork (leaf 1163737994057491022556762914902) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 11 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 116008879808643)) (leaf 24740152582149)) (.fork (.fork (leaf 22541129293831) (leaf 69823216607263)) (leaf 4407803))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 70926621089889)) (leaf 4407719)) (.fork (leaf 4374813) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 141303956250849)) (leaf 124808194449539)) (.fork (.fork (leaf 464852542219) (leaf 871577492225609516479219892256)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 673482905652448238364382052364)) (leaf 95115071070253)) (.fork (leaf 4555177) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 53689057392)) (leaf 53778831)) (.fork (.fork (leaf 53330676293661) (leaf 58384705)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 51809779796) (leaf 107212249784323)) (leaf 66526426882133)) (.fork (leaf 931005867408065628105368862776) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 466060649233)) (leaf 69827243532351)) (.fork (leaf 57105189) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4325685) (leaf 55040553)) (leaf 34637770743823)) (.fork (leaf 455456154355) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 472235418401)) (leaf 68727329169461)) (.fork (.fork (leaf 57056031) (leaf 58384737)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 452503003883) (leaf 451026428647)) (leaf 1084509830362490931464203714614)) (.fork (leaf 56187573) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4555249)) (leaf 40134925950981)) (.fork (.fork (leaf 62125695672361) (leaf 437468783299)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 447939044063)) (leaf 101717107974313)) (.fork (leaf 747768376060085868192602570766) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 432904823479)) (leaf 35736342732817)) (.fork (.fork (leaf 130307497500845) (leaf 66528037642313)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 443375084243)) (leaf 4358525)) (.fork (leaf 129207986053219) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1188499817268455151218130681952)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 127008828317795) (leaf 103916265447477)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 48453926946) (leaf 58219437)) (leaf 452368769771)) (.fork (leaf 4473315) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1247918824308831417896466317432)) (leaf 80814775779332)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 141304358904033)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4374837)) (leaf 120407194820635)) (.fork (leaf 641) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1158785629216065251710269030484)) (leaf 132505178546321)) (.fork (.fork (leaf 647) (leaf 1105924)) (leaf 4325717))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 67627817787491)) (leaf 42336097181701)) (.fork (leaf 4424129) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 54155709)) (leaf 99517413531813)) (.fork (.fork (leaf 51407077454) (leaf 4571583)) (leaf 4506063))) (.fork (.fork (.fork (leaf 54696447) (leaf 118209782145159)) (leaf 138004616012003)) (.fork (leaf 4227417) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 43891023967)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 50601672770) (leaf 4473257)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4292987) (leaf 4563499)) (leaf 69823350956087)) (.fork (leaf 35738356211759) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4407707)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 35738356211743) (leaf 23641312026627)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 119311441764563)) (leaf 53332555767885)) (.fork (leaf 4235779) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 4292929)) (leaf 4587977)) (.fork (.fork (leaf 70926621024345) (leaf 99517815234611)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 56367819) (leaf 4292989)) (leaf 653673446877058986333161201670)) (.fork (leaf 53959077) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 136905775325399)) (leaf 68726792233005)) (.fork (.fork (leaf 54663675) (leaf 53332555702301)) (leaf 4260225))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1257824460501553204927940493436)) (leaf 53330676293649)) (.fork (leaf 70927023825015) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 135804653068487)) (leaf 66526426865737)) (.fork (.fork (leaf 58384725) (leaf 55531042086981)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 649)) (leaf 4210991)) (.fork (leaf 70926084153425) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 124808731320451)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4424177) (leaf 4366867)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4538837) (leaf 66526963769429)) (leaf 4276521)) (.fork (leaf 4522497) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 53332555735117)) (leaf 4440531)) (.fork (.fork (leaf 4530727) (leaf 85218258296859)) (leaf 53002939))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53332287299657)) (leaf 841863303177095435342177665044)) (.fork (leaf 58384761) (leaf 4227453))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 118210990497927)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 92918464454791) (leaf 137997098901595)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4325757) (leaf 67626072694811)) (leaf 127005875314855)) (.fork (leaf 445388595929) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 51132727140421)) (leaf 61026049810447)) (.fork (leaf 911196409186092210184164016208) (leaf 56711925))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 133606435217507)) (leaf 74225826193411)) (.fork (leaf 131407143526567) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 99513654517813)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 18143082831881) (leaf 97318389293101)) (leaf 4456945))) (.fork (.fork (.fork (leaf 601) (leaf 26)) (leaf 4530727)) (.fork (leaf 443643552467) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4342045)) (leaf 99509627953173)) (.fork (.fork (leaf 124802288099427) (leaf 1228113899115955198962762645616)) (leaf 4489627))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 72019286745091)) (leaf 926053502972486242928262037558)) (.fork (leaf 132506789388457) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4538781)) (leaf 39033266823171)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4440525)) (leaf 4391281))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4489633)) (leaf 135802505322675)) (.fork (leaf 58384693) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 127004935774343)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 137997233119323) (leaf 56924943)) (leaf 4342113))) (.fork (.fork (.fork (leaf 450892194535) (leaf 15971647750865510403)) (leaf 911196409186092209084383756336)) (.fork (leaf 593) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 140204578791547)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 17043571204103) (leaf 68726792429613)) (leaf 54680061))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 911196409186092210183895384112)) (leaf 46843117578)) (.fork (leaf 4588017) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 42280214599)) (leaf 58384717)) (.fork (.fork (leaf 136905641205941) (leaf 123709085573321)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 43756789853) (leaf 62126769446957)) (leaf 4456953)) (.fork (leaf 55073325) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 475188568873)) (leaf 62129453998121)) (.fork (.fork (leaf 453979579121) (leaf 125909316690019)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 140202833862863)) (leaf 445254361817)) (.fork (leaf 4260169) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 57809787)) (leaf 58006419)) (.fork (leaf 1079557465668652625655670014100) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4522395)) (leaf 53331750412365)) (.fork (leaf 4424149) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 54893079)) (leaf 56531679)) (.fork (.fork (leaf 139105067245789) (leaf 53025075)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 85222151577731)) (leaf 4325661)) (.fork (leaf 66527500738601) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 132506252353741)) (leaf 4391267)) (.fork (.fork (leaf 141304358985951) (leaf 87421711769627)) (leaf 4276563))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 625)) (leaf 52231030431771)) (.fork (leaf 83022322917507) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 48933703852041)) (leaf 54303183)) (.fork (.fork (leaf 72022507954179) (leaf 140203907735783)) (leaf 56351433))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 127007486189767)) (leaf 141304224555201)) (.fork (leaf 437334549187) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 16084238292916330507)) (leaf 45501833335)) (.fork (.fork (leaf 140204578660475) (leaf 95115071037483)) (leaf 4506087))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 139104664461493)) (leaf 56138415)) (.fork (leaf 85214231748619) (leaf 113810124955783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 134702322327605)) (leaf 615)) (.fork (.fork (leaf 4325683) (leaf 58039191)) (leaf 4268551))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 56154801)) (leaf 72022507970563)) (.fork (leaf 120406926319643) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4374811)) (leaf 55253571)) (.fork (.fork (leaf 141300197695649) (leaf 33538661785629)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 4571523) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4325755)) (.fork (leaf 140204713140347) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 43433863553039)) (leaf 4506061)) (.fork (.fork (leaf 105014032031895) (leaf 1158785629363652716749034913876)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 55450203) (leaf 4211019)) (leaf 70927023743073)) (.fork (leaf 58399683) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 881482221023039860632889884708)) (leaf 62129454227497)) (.fork (leaf 35737416622125) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 137996964618331)) (leaf 69827243728959)) (.fork (leaf 35737953558581) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 123708011454621)) (leaf 121509793341517)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1049843277800703140339202981928)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 990405230067978467210733617168)) (leaf 43432789811215)) (.fork (leaf 57729796874249) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1138976170883411369896697168012)) (leaf 57645927)) (.fork (.fork (leaf 141304224751841) (leaf 633)) (leaf 40134926016521))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4538849)) (leaf 55958169)) (.fork (leaf 140204578824383) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4407687)) (leaf 434515632827)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 61027123585063)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 42817151055) (leaf 35738356146207)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4325697) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 2698708711537573147103288501221146424141955106)) (leaf 139103322218701)) (.fork (.fork (leaf 54430859288579) (leaf 473711993635)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 53331750395921)) (leaf 4571537)) (.fork (leaf 55530505150469) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4211027)) (leaf 124802288083011)) (.fork (.fork (leaf 53017886822) (leaf 88521357615247)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 673) (leaf 40266702889)) (leaf 4292939)) (.fork (leaf 25840603750407) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4555259)) (leaf 4210987)) (.fork (.fork (leaf 457201197817) (leaf 140200551833759)) (leaf 4571563))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 130306155323469)) (leaf 1109271653573455062324326301760)) (.fork (leaf 56908557) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 679)) (leaf 135805189939383)) (.fork (.fork (leaf 4243837) (leaf 29139004465157)) (leaf 54335955))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 127008828350631)) (leaf 4342043)) (.fork (leaf 1228113899115946189564484649072) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4260111)) (leaf 443509318355)) (.fork (.fork (leaf 117111747322053) (leaf 4555257)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 141303956119769)) (leaf 671)) (.fork (leaf 665) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 140203907735759)) (leaf 51129237069845)) (.fork (.fork (leaf 44964896879) (leaf 452905706219)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 52828443) (leaf 139105067032699)) (leaf 106114751766673)) (.fork (leaf 58022805) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4211043)) (leaf 52229017165851)) (.fork (.fork (leaf 4489679) (leaf 141303419248833)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4358445)) (leaf 1030033819615609697566438064160)) (.fork (leaf 112711552868493) (leaf 1267728283084220669928156954752))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 26941189365801)) (leaf 4538839)) (.fork (.fork (leaf 4489697) (leaf 57629541)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4489645)) (leaf 436126442177)) (.fork (leaf 1158785629363652716749034520660) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 140204578824415)) (leaf 57088803)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 49259331630)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4424185) (leaf 4571575)) (leaf 53332287332425)) (.fork (leaf 91818818592899) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 14 28 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 70926889607277)) (leaf 4227373)) (.fork (.fork (leaf 53565813) (leaf 106115557138605)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4424189) (leaf 57072417)) (leaf 448073278175)) (.fork (leaf 132503030833297) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 67627683438643)) (leaf 140204578857083)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 70926889590881)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 53926305) (leaf 16084304263614980227)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4424105) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 945862961526514563876414799934)) (leaf 457066963705)) (.fork (.fork (leaf 623) (leaf 132506252353737)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 97318390276241)) (leaf 62128917192777)) (.fork (leaf 1188499817268455153417153937504) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 78624276406403)) (leaf 4440573)) (.fork (leaf 53330676293663) (leaf 4473289))) (.fork (.fork (.fork (leaf 55220799) (leaf 46734412161093)) (leaf 473980461859)) (.fork (leaf 807196751205662006868798095366) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 38521659407)) (leaf 57449295)) (.fork (.fork (leaf 136905372803241) (leaf 138005018534011)) (leaf 4260129))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 58384753)) (leaf 439079592649)) (.fork (leaf 113809185431687) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4407683)) (leaf 569)) (.fork (.fork (leaf 4473321) (leaf 4292941)) (leaf 4538755))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 141303956299993)) (leaf 53942691)) (.fork (leaf 16079734143533146123) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 112706183602245)) (leaf 122606352326811)) (.fork (.fork (leaf 4374801) (leaf 53762445)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4506097) (leaf 140204444672215)) (leaf 454248047345)) (.fork (leaf 137997098901619) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 931005867666333557035696324664)) (leaf 121509793849421)) (.fork (.fork (leaf 4292907) (leaf 112705378295877)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 70927023808609)) (leaf 123709890928845)) (.fork (leaf 101716973494325) (leaf 87421577519247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4243797)) (leaf 54532587)) (.fork (.fork (leaf 55614063) (leaf 86322064891931)) (leaf 4522465))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 52642485)) (leaf 133605897429091)) (.fork (leaf 123709890896077) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 55466589)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4587981) (leaf 54499815)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 141304224686305)) (leaf 4391251)) (.fork (leaf 46734143692805) (leaf 54548973))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4571553)) (leaf 127008023044231)) (.fork (.fork (leaf 4473237) (leaf 4374849)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 58384681) (leaf 66524279136309)) (leaf 1188499817268446144018875940960)) (.fork (leaf 18143888236565) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1030033819615609698665949691936)) (leaf 4538785)) (.fork (leaf 14844279480323) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 49796268086) (leaf 112706183602251)) (leaf 4391287)) (.fork (leaf 1059748007188411278803332268172) (leaf 122609976631495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 15 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 133606166782051)) (leaf 86322065793051)) (.fork (.fork (leaf 4424097) (leaf 121510330736797)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4588003)) (leaf 955748349207967563039883952259)) (.fork (leaf 127007083520135) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4309289)) (leaf 46732801122309)) (.fork (.fork (leaf 4334095) (leaf 132507057823917)) (leaf 4309291))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 42334217674757)) (leaf 4596271)) (.fork (leaf 4522457) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 62129722662957)) (leaf 5014110)) (.fork (.fork (leaf 136905775554777) (leaf 4506057)) (leaf 4506089))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 69827243663455)) (leaf 469282267927)) (.fork (leaf 631) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 891386950410734484999266664520)) (leaf 4260193)) (.fork (.fork (leaf 4276565) (leaf 55089711)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4571561) (leaf 827006209981051255601953849414)) (leaf 132506789159081)) (.fork (leaf 70926889525345) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 452637237995)) (leaf 4522421)) (.fork (.fork (leaf 67626206978075) (leaf 443777786579)) (leaf 4309293))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 136904835670185)) (leaf 58384685)) (.fork (leaf 4456905) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4260145)) (leaf 98416693764227)) (.fork (.fork (leaf 99515801968661) (leaf 657)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 140200686117047)) (leaf 1153833264669796396540917596242)) (.fork (leaf 841863304062539150880236142612) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 455858856691)) (leaf 29140078370853)) (.fork (.fork (leaf 4358513) (leaf 34637770743847)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4588005) (leaf 4243741)) (leaf 140204578889919)) (.fork (leaf 62127843385361) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 1109252612881106658073752371264)) (leaf 127008023060679)) (.fork (leaf 141304358969569) (leaf 4358465))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4358443)) (leaf 4473301)) (.fork (leaf 635) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4440499)) (leaf 4342093)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 72018481422339)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 4309257) (leaf 4473337)) (leaf 639)) (.fork (leaf 4325729) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 123708011454623)) (leaf 4407731)) (.fork (.fork (leaf 4227457) (leaf 112713163448397)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4227369)) (leaf 653)) (.fork (leaf 70927023611969) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 53328528793617)) (leaf 114912724033613)) (.fork (.fork (leaf 120407060602907) (leaf 4260167)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1143928535577249675704961974350)) (leaf 51944013910)) (.fork (leaf 448207512287) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 54368727)) (leaf 52822711)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 138003542139035)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 53332287348821)) (leaf 103915996749877)) (.fork (leaf 4506001) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 226)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 135805190037703) (leaf 62125695688749)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 54139323) (leaf 139103322218709)) (leaf 45631544647683)) (.fork (leaf 128106594902153) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4391293)) (leaf 137997233119347)) (.fork (.fork (leaf 53795217) (leaf 1188490447982663666200514658400)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 105014032031887)) (leaf 990414901474535384244131266576)) (.fork (leaf 4227429) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1143923699357457876775989264462)) (leaf 58186665)) (.fork (.fork (leaf 47834058006599) (leaf 4309347)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4260137) (leaf 55630449)) (leaf 461765157637)) (.fork (leaf 141303956250817) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 95118293082253)) (leaf 53331750412361)) (.fork (leaf 51132995575877) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4571585) (leaf 34636696870927)) (leaf 727958917284696619459446849542)) (.fork (leaf 141302345244833) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 47782756376)) (leaf 69826572574767)) (.fork (.fork (leaf 442301211343) (leaf 4440501)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4506095) (leaf 124807791796355)) (leaf 4456961)) (.fork (leaf 4489725) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 127008962797667)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 44535388905489) (leaf 51129505521691)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 54352341) (leaf 114912724066501)) (leaf 861672762837928402911926845468)) (.fork (leaf 473577759523) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70926084087873)) (leaf 44533509398537)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 99509896421429)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4292893) (leaf 61027123585067)) (leaf 67627683438675)) (.fork (leaf 4424133) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 70927023743041)) (leaf 70926620958785)) (.fork (.fork (leaf 44) (leaf 4407779)) (leaf 4522493))) (.fork (.fork (.fork (leaf 58384741) (leaf 85221748859011)) (leaf 70926889394241)) (.fork (leaf 4432411) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 50467438656)) (leaf 55401045)) (.fork (.fork (leaf 57465681) (leaf 46173003905)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 1163730740281207899548793618518)) (leaf 114912724066449)) (.fork (leaf 4432411) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 70926620958809)) (leaf 70926889607285)) (.fork (.fork (leaf 4440475) (leaf 136904835899561)) (leaf 4227441))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 461630923525)) (leaf 139105067163771)) (.fork (leaf 130) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 66527500738633)) (leaf 645)) (.fork (.fork (leaf 53205321) (leaf 836910939368709853920291733522)) (leaf 4555191))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4374835)) (leaf 58383297)) (.fork (leaf 132505178595533) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 88521223397525)) (leaf 4587989)) (.fork (leaf 4571549) (leaf 4276579))) (.fork (.fork (.fork (leaf 40132468775) (leaf 990414902064898750246649167888)) (leaf 4440493)) (.fork (leaf 100615985488007) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4505987)) (leaf 123709622493385)) (.fork (.fork (leaf 136901614280873) (leaf 125908377215173)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 4407723)) (leaf 123705863954577)) (.fork (leaf 1143928535577249675705230868558) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4424137)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 70927023349823) (leaf 57432909)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 103915728511021)) (leaf 53332689952847)) (.fork (leaf 136901614297269) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 467671458581)) (leaf 141304358772929)) (.fork (.fork (leaf 7194383321030331514884) (leaf 69827109511223)) (leaf 57269049))) (.fork (.fork (.fork (leaf 470893077275) (leaf 57990033)) (leaf 629)) (.fork (leaf 130303739076653) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 478275953455)) (leaf 4555247)) (.fork (.fork (leaf 4243795) (leaf 4489665)) (leaf 681))) (.fork (.fork (.fork (leaf 4374827) (leaf 136904835915945)) (leaf 112707257376845)) (.fork (leaf 4276533) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 95115071168557)) (leaf 72019286728707)) (.fork (.fork (leaf 31339772813353) (leaf 1208304440598833875863278780520)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4522401) (leaf 112705378295821)) (leaf 4260161)) (.fork (leaf 57613155) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 4260151)) (leaf 98)) (.fork (.fork (leaf 57662313) (leaf 931005867666333557036501762104)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4407775) (leaf 136903762043093)) (leaf 1049843277800734667185996464168)) (.fork (leaf 935920755438411884356153589818) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4571565)) (leaf 54494462076)) (.fork (.fork (leaf 42334217707533) (leaf 54843921)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4489723) (leaf 438945358537)) (leaf 114912858317001)) (.fork (leaf 138004481728715) (leaf 1223161534459014884901141201006)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 762606125262424593148619816980)) (leaf 107211175518211)) (.fork (leaf 139103322218653) (leaf 4440451))) (.fork (.fork (.fork (leaf 4506083) (leaf 56875785)) (leaf 140204444672231)) (.fork (leaf 69827243729007) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4243755)) (leaf 4309265)) (.fork (.fork (leaf 4440533) (leaf 4260209)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4276489)) (leaf 136904835801289)) (.fork (leaf 53823291506) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 137997233135739)) (leaf 129208120270947)) (.fork (.fork (leaf 4391295) (leaf 56515293)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 476933612333) (leaf 767577834835439091427274276902)) (leaf 4571547)) (.fork (leaf 1223161534422098876556561989742) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1208304440340565946931072008296)) (leaf 4407759)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 120406926254107)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4227393) (leaf 66528037642341)) (leaf 752720740753933180650568089616)) (.fork (leaf 121509793800269) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 132506789388489)) (leaf 69823350956063)) (.fork (.fork (leaf 95115071037453) (leaf 140204577906811)) (leaf 55777923))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 577)) (leaf 26939175854089)) (.fork (leaf 136905372803273) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 69825498701903)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 107211712913411) (leaf 4268551)) (leaf 4506085))) (.fork (.fork (.fork (leaf 455724622579) (leaf 44531361898505)) (leaf 130304007577645)) (.fork (leaf 464449839883) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 138004750229731)) (leaf 134702322458677)) (.fork (.fork (leaf 64328477483107) (leaf 53975463)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 985462537371051437238592258062)) (leaf 4596271)) (.fork (leaf 4243835) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 42951385169)) (leaf 138005018599603)) (.fork (.fork (leaf 469013799703) (leaf 70927023824991)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 87421577420827)) (leaf 85214231765019)) (.fork (leaf 11545476112387) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 55531042054213)) (leaf 4407783)) (.fork (leaf 4407767) (leaf 54729219))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4325715)) (leaf 118209782210711)) (.fork (leaf 123710025162959) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120a680c55b109d33f666a8ab119b233f424c831307460a640cf8cf10e8a053c67282af0be60c7a67fc479072a049c3ef8aab0c5a03a44fc8105123133e623c8c1d182e33e267ec6f50b4233ec01c82af029e183c678848307460fa424c831f196a0d6267dc9330c9e26a44278cee99f32afc01a867d19ef1a4c59382c099eb2bb45798aa519a62604035892b108a33ce221852c99e3062426986bb0ab633be1f88c65044533b63498ce718362a142968277011d33a650c8ce899d71ac4674c7db08b5339e6738b27165e0b046098a6899cf1a4c6088c1905822ca45344ce5995232bc671c46f17661fb2670cbb51772337e2378ca70fd9337666e8c7312c1337618f8bb512c232ac2374cdb844631b44b04cd9947a335e4e28cd595620df2669c7350c4d33463a585b0999f0e0c2d84ccd91a616c2665c57b0b6133260d185b0998f27242d84cc58cd616c2661c29d0b6133063f485b0997f08742d84cbd807e16c265dc70b0b6132e612f85b0996f16c421881d8996b16c450581d8996716c416e81d8996316c441681d8995f16c425981d8995b16c448981d8995716c42db81d8995316c40ef81d8994f16c41de81d8994b16c423f8826994716c40658826994316c45288826993f16c43748826993b18743504c9b848a1a8264cc79f0d41325e20c86a0992b01943504c9395361a82648c8270e5e16c2647c82706de16c2646c827117e16c2645c8270aca16c2644c963104d321e1138826990b0fd44134c83808e209a640ca81104d31fe389882698fb22a44134c7b8a92209a63cc77b104d31de4138901095d31d641381c9095d31ce41389f5095d31c641382c5095d31be413881b095d31b6413849f095d31ae4138a6d095d31a641386fd095d319e4138345095d31964138897095d318e2d881fb01e931862d883d101e9317e2d8801d01e931762d88ac701e9316e4138835076d316641384b9076d315e4138101076d31564138917076d314e51986a098a30ccc3504c4f91121a82626c5130d41312e0a886a0989325cc3504c478c261a82622c3eb0d41310e350803d05ad3106350834f05ad30fe350853f05ad30f6350816d05ad30ee350898f05ad30e6350863705ad30de4d380f4986b09f407a4c338f9603d2618c44b01e930be04b80f4985b288c07a4c2b8d7203d2614c77101e9309e1d080f4984b23dc07a4c23892e03d2610c0f514be243260fc0f5067a243260ec0f50a4a243260dc0f512fe243260cc0f50c3e243260bc0f5048e243260ac0f508362432609c0f500ce2432608c0f5153a2432607c0f510720eda606c0f509760eda605c0f502060eda604c0f5123a0eda603c75d0d4130161c986a09807239c3504c01876e162407a4bff876e06c407a4bfd876e275c07a4bfb876e19ec07a4bf982220eda5fbc929076d2fd60fe83b697e70f4c1db4bf195920eda5f7c76d076d2fb61ce83b697d723cc1db4be9876e25e40004be7876e08fc0004be5876e10440004be3876e017c0004be1876e1ca40004bdf876e0da40004bdd89f207625edc13703b12f664ad81d897af17f40ec4bd5844207625e9c3ef03b12f4602081d8979f29fc0ec4bcd8e1e07625e5c35503b12f2617081d8978f20cc0ec4bc5896e07625e1c1d915be16c25e0c1d90f0616c25dfc3af03b12ef60ec89fd0b612eee0ec82cd0b612ee60ec84a70b612ede0ec8a750b612ed60ec834b0b612ece0ec889f0b612ec60ec88b3095d2ebe0ec8557095d2eb60ec8187095d2eae0ec89a5095d2ea622a82d6974f028c16b4ba5945a0b5a5d1c6c705ad2e8618082d6973f216c16b4b9d8d2212ba5cdc2bf095d2e66257852b104d2e5e2578625104d2e5612684ae972712bc2118826972312bc3308826971f12bc1468826971b07640a9890c971707644ba890c9713076430a890c970f076411d890c970b12bc34a8000970712bc1618000970312bc40c800096ff2af416b4b7d831e0b5a5bdc9ad05ad2de632982d696ef0a1416b4b758fa20b5a5b9c45105ad2dc651382d696df1b0c16b4b6d85fa0b5a5b5c85305ad2da616b807b0d412d9e16b8a0d0d412d9635382d696c70b5c16f86a096c30b5c41786a096bf0b5c07d86a096bb0b5c2dc86a096b70b5c0f086a096b30b5c56e86a096af0b5c3c086a096ab0b5c07586a096a711ec16b4b518b3a24325a7c9e712192d36249890c9697036c4864b498de224325a3c41312192d1654b890c96871cac4864b4186d6243259fc90d0fae03d259ec90d014203d259dc90d145603d259cc6c512192cde486885901e92cd6486811f01e92cce48685d901e92cc648683dd01e92cbe486802701e92cb64868ab501e92cae486838901e92ca648688d901e92c9e486857f01e92c96486852700012c8e486815b00012c86486862300012c7e0bf82d6963b266c16b4b1b8c860b5a58cc26f05ad2c5e3df82d6962b10e416b4b138002021c4864b11800228544864b0f80021ab44864b0d80020bac4864b0b889a0002584c09b00012c1e35e8000960b1d1c0004b0386fe0002580c8d100012bfe00084ef076d2bf60008951076d2bee00085f5076d2be6000803b076d2bde0008709076d2bd600088a1076d2bce000853d076d2bc6000898d076d2bbe0008635076d2bb6000825d076d2bae000842f076d2ba60008079076d2b9e0008a07076d) (ReplayFast.packedGroup 6 0x2ffc6224e5780ae21e272ac5af17de0b4a729cb7f1a7629541204e5199a624ac0898d1309c61f7c555862d01d227e408289189c9f382c5344e4d9496162c2718e4b8fbe246455581050c5a27e40744e4997be14b2723c6090fee0b02722c1051231385670a8ae49c870ea46c08d9f034e0b4a720c3b91c62072a71fce2d12e138f64f287fa9c77360c6db83310dd60ea40408c471b3e00a435482d301061e1c43887b899e70f040b089829a172bd46798d0a9c7335ac1798857084d38de1ca87190802182452587f70ebe339a71ac703039538ce5f18be71a3138c64f281f09c5f301464e84c30692220a716c3b115c938ae4388a4c9c53369c22287c7106e1a3c2ae80449c4f080c4988a590f4e15aa712c3d708bd388e4f283c09c43166c2e14e1f8e06220a70ec33b1c3721c410f4e198f4e260c52c89e512620f041018d8b0d1d385e3798e158762004a709c3c70a1a002a708c2d31c1f1a3c706cae507622b3a68fcbe917ce29a457a8b2f1a1614b468f844319ce26843af8e070e3134a65938b290d2629a43af8d289c0f292c3044e059a12162c27181c49c172a1413b4d0f838a25140d98d0e9bfb37f47058cdd090608dc6fe8e051be608ac05f88e1127a1f6454f889113de25846338c6d18ea32dc1ac8bb71bf234bc2d086f5083a197426c87530fe204fc1728b911c0d382e4b08c73196e0c7c5de83589c1331ac6388e0787e2088c4d481189c0b25846588cb70fda2eec1ac4cdd92c231cc6558cb119ba37cc3f68bb31772380a66ec76509da0a64334831307d23372701c46f063e3354700c31307d137fe6f987ec9bfb34cc4b04dfb85ca34066358c711a0134ce11580bf11c224f43ec8a9f14c216846368c751a6631b46338b911a0134ce172813f0fe21d4c26c865d083a12641d18d3309a537e614c831307d2120c205860f14a625845618cab1bef13b4334846e9beb08ac05f88e1127a1f6454f8a610b42193c69684d30746126420e865d09b21d4c3f8813f05ca2e4467d4df395621d1266accd5033d335e66b80b29be323a46874d09818e3422686c96f1a1937be39a89bc9bdb02b451b4deb8d9e0c226f4c86309b9379e09189409bcb178c1094de387c600c26f0cabb0eb1377e1c888e49bbb161c0d64ddb93aa19e26ecc2a50fe5375e23b80c49bab29243704dd3864a21fa6e8c5070285373e1fd804a9b9b2a0c38a4dcb86b622b26e4c54f0301371e4ce86449b8b09cc3e04dc3887a022a6e0c10d124536fe2e481f69b7b0f3400c4dbb93be1a1a6dcc2b1101536de24580d49b6b16446744db3836e33a26d8c9dd19d136be33f8ce89b5b0ab46744dab900233a26d4c7350f6d369e67484590d41369667480a90d41314e6298ce89b47083c6744da1805a33a26cfc75519d136761c78ce89b3716146744d99835233a26cbc2ed19d13656674883d19d5364e67484bf19d53646674810919d5363e67485c719d5363667481f519d5362e67483cb19d53626674801519d5361e6748ac519d53616674876719d5360e67487e50d41360667484650d4135fe39a80849afb28446744d7b8e6a146c1db4d798f1a33aa6bbc40519d535d60298cea9ae72a246754d718e3a33aa6b7c36119d535b6675803305ad2dfe5bf8cea9ad733ac3ad82d69ad31b8c6754d67910233aa6b2c14519d5358e4b58cea9ac308bc6754d5f87fa33aa6aecce90ed233aa6adcce9073233aa6acc8ef19d5355e675859919d1355667581bb19d1354e67589e119d13546675868919d1353e675880d19d13536674848d19d5352e67580d719d135266758a5719d1351e6758a9519d1351667582a905ad350e67587f905ad2d4e5a98cea9a8333ac15d8ce89a7f126c6754d3d81ca33aa69dca6319d534e652486e101dd33fe67f81489a47259c43d87f105ca1d4c5c884d919fa107432e4cd999b2335455880390be60c4c18f8299033e1d146704d1f872a2fa45f38be31a3e1fdc534860915ea342c38c8d230a5934de6878d090b1623a452580c70c122a146734d3598ea258437a85a11a5a31dc6388c6b0c1e120c69a8cd51562336463b8c710532067c695874506b2338424c831f074617cc26982af029e34ca69ac31300720fa4157831f029e2e3c680c3f11a02088a699c55b044534b64998c711a5934c615287f318ae316c49b4d2f926634b64d482229a5733545588bbb176e0a640cf874519bd34a65258d278c122a12692ccd312562a9459b8b3500d610944c0852d14d221142008d239342110a690cb0904ad347e6848395018e1fdc3af86090d262a1460d82771a313476327860f09062e3c01c83e9055e0c7c0a78c6f0ab6088a68dc9df0d0e0b1a68cca1d1a322b9c57489810a5a023c2634d1999a624ac0898845011e2604577852c9a2f33545588299033e1d146724d139a1e3424689858b1496182447480c719ce2a1413b808f1a2e14b45938c150581345e372858b1496182406388e919d934561f1803110ee257c040887902d2325c1b14d139a12343c474858b018e2cac5988d11858230443494d0f8dca34261198d0d916209dc50e8d0b1a1a2ba45778d089a1b343417887c511620d7413b8a69011e2f942964d0d8226131c4958cd315ce26045ef8be10a5a29a435a835d0f89342e5758af11a132a9466989811a0f21144954d0596aa29c2681c31307d2)) (q (ReplayFast.packedGroup 6 0x33862bb84670cd2233c6704ee398b6315c62a80bf11c224f43ec8a9f1122168447c86f5008a107432e89b709b221840bc875304ca3afc151821f010229645568ee29e832dfc59d8ba90d0a3cfe5b282410c761f2428e4f3d89da337e2338669119e337a79dce2507d93ce615a86d69d33360c74c4f379b9e1e7279aceeb1dd202fc470893d0fb22a7c53080210ee6126435d841d07e219744db84d902f21d4c151808100e63c8e5078f229e672dfc59d861908663a4278bcdf9063e32a478b8e849e6337e418f8e8719523c5e3078f1708dd3cbe40288789e5b045443c4f2b8ace05e2674c75f00e233a2794c195060a00ac4e8813f0c8220ec2d484a1102e059468680711496198c793c30d0ebd3c960bc80810ace0a8c26c87529d5332d4754831e9dc3159c26c4ee58cba13643a987f112ce2d645768ae71dca21e40318ef3044a2e546ec8ee09e47360c6da88df1d313c8605f88e1127a1f6454f8891183a317c6308cad196632dc23787ed12c237cc33484ed0eca120c3078cfb0b4223e437a8045083a197476084d9043e1d4c52c82a30be21e9c040898900de2a9c1f380369e3f21c43d34f1d8ea63b1a759c6410cc63acc0384f1b856a296a78ccdf30c1e3c5e334848309da1d92770ccd916b23a546f18ee103893c566ec8ee09df302fc470893d0fb22a7c53083a30ee61264022841d0cba26dc26c81790ea60a8c77c4f13817e238449e87d9153e22442d088f90dea011420e865d136e3b0426c8179043e1d4c52c82a306763be604082e31df13c463c887cc9e1f120c3074f0d9bc611c4785c8fd1ae202ea722ce4513f13c26775889d02d20114040802105463c1e24c8ed29e0b369c4aa4f0390e21832779cdd100c63bcc08a4e8399b21a047414f01992e379c05f88e1127a26dc0bc865d09b21d4c151808105c62a64447833b0de60cdc52c849115ae087c4b88ec100ae328c6468c789dff0f5c17f4efd861a059477dc0710cc53be64c482429def059477ac071138133ae6e18cea9de72f3c4ed4ef194c22a7a764c5a10dea107432e84d90ea6316c62b8c55017e3b0415188e1043e020449e8a590fb20cec54f8243112226247644ce98cc60c32675c43f0f8633ac0aa8ce89ddf34b420e85a10de93bb65668eeb85f23ba60c48cdd99ba0abc66cc03919b2345c1894ee1855e33745ac8ee109a6193c2ad822318da258468e860f0626335c3408cd510f211bc74a81151b4e3274773c95f1bda235c05d8dab12aa13cc52c85ad01e236846d188370752205c2a58eb71a193b9632e84d90ea602fc76082a311c2087c040893d14b205a44db833b02f20b8c1214ee38676090a770c0bf11c224f43ec8a9f14c20e8c3b98499008a107432e84d90ea60a8c040898900c2223c19d833714b203f410f8ea51d8302fc4708ec112793b7e20e86411dbb197476dc13f09b23b663a987f09daf11e41ca830d1d6b3ad43314ed59a3a134a766c0bf11c224f43ec8a9f14c20e8c3b98499008a107432e89b709b205e43a98ecc9da71d4c20e8ed18cba1362767c8e10b4224f437a87d9083a2a7c32e89b7112213640bc88f90ea60114766c2a3081e0202765cd2f1d9323e40224ec785460202762c3e919ae02ea761c9e511093b0632e89b709b205e43a98ebf05460b8c0404ebf94fa36543864ebd983a34a448c830d0d5615b41d6842b1d77207444c4eb987523ade525858b09c6270475ac07112323ace0b28eb190763abe2d484a09d5b2c9c60e8693123237c441d84e30b522704755c4a102ca01c2754ccad196e11bc681c96119aa340c3074ea798de32d468b83590626298401c85a10d023a0c6974ea5981e316c6308ca303c53a8e08c89ee9d432c9c60e8693123237c408284e31d3f27e474ec7df01d218b45554e9b909e168266ec237029e33742414e9981062a6473a87b89d07102c3078cdd10093a5e3ef84e299b72e6466c8681171e22444f78cdb112227bc1028b9919b21a045c7827f1d2e337474188051d31336e66d82231d2e31943e6811907e13a6608c840b13513a5e307879119f620142d0876514c213b41ac8cad1966398a74acde709993a4e5bf8b3b12f61ecc748c24114422d92747c6991d1b29bc12a8e8b8e7611746874e89954a2602743ce8519ba120c11b8cdb063e156c4278e829d0b31cc4b04e83971e0fc463389609d0337c427187df155618b407489f9020a1ef411586010c8212f441d83ad0b522074250889902ca10ac03881970cc628ec18680350ebe11e452581490c1238dc4d08d0b14d22a1413b8e331a320b945768aa49cff05e404089b708e639f649e88e09cf7312c5d188789cf3166c0ed4e779c3a2a6273ac871067539ce21388369c8721e462783310dd60ea40408e6d02d2390c71f8e569ce30ec44b84e6f8a1a052a71acc051c6939b66f18d43034e0a844e7808110f202ec3bc8b9f1cd735c447e4e699b020752733c1d50751399663882229cc711bc3f68df30cd1398648c81eb10762412728ce5115ce26042638d1309c61f7c555862d01d227e408289189cbf2f0421a4e5b8dea168449987cd0f22294c56184ed1cb61fb46f98df90cd2193c23784d3195a0e8c24c83589cbb24b45ae82f49cb7329c659846f06b2335424c831307460fa426984830c1e193a72ccd8318d60e943ba833714b2222c2fb8d7b17f6) (q (ReplayFast.packedGroup 6 0x31b463784d910c205e44b0831f0ea609943c883e90546294c4028081158625742768ef90cd20cec2378a591b4e32747b08db309e6255443c8ded1eb9399e5bf8b3b165a2c0c5828b0115da2ba45d486851cce09027b1c95d00c139de05f88e1127a26dc0bc865d09b21d4c151808105c6232443c8ea51d2a37546f18e771d813de666e865d017e23844308265119225846fe8641038a3de463a865d09b21d4c1518f6301013de61d48eb71a1a205a752c0bf11c224f44db81790cba13643a982a301020b8c46488791d2a04546f18ded1532223c19d86f3066e296424880fd043e094c760806f07fe3a927bbc31f1eeb25847b9c3e91e1d3dc66d88da71b06379c74a81151bc637b4041895504d20ec418b4f23993602fc470893d0cba26dc26c886102f21d4c132807f054623240408f231d3221e46f18e949dbf2cec5968b0516022bb45748e5314aa399e30c851d062a0a6c4be80551e6e15627aec41702293d966308b2d017e238449e864f09a63d6c1d180e304922bb46968d2f038a0b9479d80450ee61bd420e865d136e3b0426c886102f2087c3a9826514b20a8c19d808105c615bc4ae82429e7724645938c1d0d263bcc3a987f1027e190441d85a9094205940388663061a1d7c5258d0d102d3bce6318c6118be0654182802b09b21b2c2b3826502f223247798641027e274404082e312ba3afc79d88669de724645938c1d0d2620ec2d484a102ca01c4331830d0ebe292c68688169eb70e8c3ec8a9f18ba0d6453084990ee6107402289b70b9605e2772c75304ca0a8c4ae80809bf732dc6318c6118be02fc470893d0fb22a7c44885a111f21bd4022841d0cba26dc76084d910c205e41f6821f0ea6099419b8a590546232422f820106761e9c040812900de0b8c54c8095003d3b26286863e9e8302fc470893d0fb22a7c596820d0bbe2c0c5808d4315da3d045ac8ba9174e3ccc748831519de224c5ca4f4195a602fc470893d0fb22a7c596820d0bbe2c0c5808d431e8233745698b7f16762c9c106893f0bbe0cc43758dbb1b722c0c5808db715da2ba45738b5514e2128c40f82cb0d360c5451f84690536186435b88e3148e1d8434e86f70b7a090472984751bba1a144f58ec9171e2ee479081c51bf633745c78cf107462cb467d8f1906b2126420e865d09b21d4c3f8813f0c82246441d85a9094214cc55587df09c6162c5258d0d102d3b265968aed15d634e45df8ec91d063aa41ac8ee5165a3aa41ac8f5b038a3bb415c8249032a0c14015867510f63a0c5738ef31eca3bac0108499083a197426c87530fe204fc3208f5c9ecb325c0228eed19ba3c245cb82b904920654182802b1eca134c2ad822318da258468e831319aa11bc6d389ab1232399c5558533094216a441d8641027e1fc44e88753010213643f7856702f236cc1718f669ecb0e8c7b284991dbd3d9668783a30932107432e84d90ea60a8c04089891ec211bc66a83131eca343c05f88e1127a26dc0bc865d09b21d4c151808105c6328c7608919043e20ec52c85a90676128454c85330bb62aac14883a89ecb0c7c1f484830c1e25846368f649de733645768ae71de53d6e5768b949dcb0b9462b8c5b1a6a10747724ec995da3b240e2864f09a60e8c0718249032a0c140158b2d1eb60d646fa86411eb93d067a08e910aee33bc78b8b03041a2cec5808b7f1a86177c5b2863b053614741208ddd1ca61bac6db8aed1d922c0c1068b011a86177c5968f41017e238449e87d9153e3a4467785771ee23dbc1ac8df50c823d740e24f718f9a24cc0e285a11e293dbe6568cb5196e11bc18f89610cd21e447b6c4ed1ed72b0c5294f6999ba2e3c67883a30932107432e84d90ea60a8c0408989017e238449e89b702f20b8c67d8f19175e2e646f38f611e460fc4427855b044631b43f78a99111e1bcc19b84910c7225c465c8a2514ba1e3a790c0bf11c224f43ec8a9f16762cb42d08a611e420d627b3c955153239d42794e679a1e379c3ef829109c60ea46898d8118960a842638363130225c4466849115ca399a76ec41d1db93d8605f88e1127a0e8c24c841d136e05e432e84d90ea60a8c04082e31312369c7a589ab1b66255409984f3066e296407e833b0f4e3d847524f6598ea246441d85a9094214cc555829107523d8e62585db1e013d8677c87eb00dd3b261728d2d1d913bce77988789ebf1e444b04f15965a2c9c37a8a61083a0d6432e8c1d09b21a4c48c87531be21fc4271813f0fbe1904555883b1d5f3abc2994ef380c63a547798de31b963c541124f5d923220ec2d484a10a662aac3ef84e30b16292c68688169eb719d443d817d164e307434989190d560eb440e834700e2198c186875f1496343440b4eb18a663ac448c4f5991c211ca748cb7f16763a42779cde71de53d5e6788cfb1d9a3c641ac4f039e061ee27aac56710c13b3e76780be9d2318cc29d8e909ea71fb446787e69ea32eac5d780049e9f03747a6c16107713d2e6d387d9136e2a7c0bc8a611d7e36cc3b985fb008a12444d5831712a93d266ea8ea49e8f0ec43794f19977232b46598cb708de1fb478c896099df22444f78b8f19de2ee47a185a114c20d646568cb3196e11bc3f68961119e1e447a2c7e714a6253c4764cef840a1f3413f811919dd3d0e67084ed0eca120c2bb8b8f19f637e4743c60f1d0d) (ReplayFast.packedGroup 6 0x19047218eed038a2464320883b0b5212840b280710cc60c341ca8ed7164e1a4c64e8da7172e0ae4124819516fe350c5748ae70f2e103c6d9881701760204686850b1ae20a8c72687f719da23f43a98999098e257c3658f69130221e4132855d016e3c24070814712aa251c71281329c8705e42b384d910c21d4c13282a3010214647214e6d808a008424c841d0cba26dc26c886102f21d4c13287f1054604fc04086410c2e390a785ceed1dd23bac3758ecf165a3c841ac8ecd09a6193c7988577121629e46f98e830d760ae412480bf11c224f45bf8aed07e2319c6348c6b1936258418f82e5038a183c24183e90626335c66a846f194e36c43f68f0b1b6207145768c6b05ca326c5bf83310dd63cac09f86411cda36c46d38c9b1b0601fc40b8f711a1a21e475b89ab075225541c686d71d92020a736c1790ace13643a982a3010214647364f0b808a008424c841d0cba26dc26c81790ea61fc4151813f0102190430b8e6c9dcf2bb45ca4f798ea614647634bcf9bc21d5c5e782109c87205c05d8d0d1ae2393475b88fd1332257c7b4887901c2390a736c817017634347268eb7133238ec7b44f2396aa2c9c6dc8ae915ce11d453888e30c7a207a790cecf164e2bb460e8ea90d2624643278d2d09a6071417283a301c6092473b80450ee61bd420e865d09b21d4c3f8813f0c823c827b4c837034a109a73bcf2b027e1904790c83b102e16a468684a1149633a60b28ce89ef73cac09f8641107616a4250853315561f7c271858b1496343440b4f2b832a0c1401587f113a21d4c04084d9081e3caa7a0cb03041a2cec5808b7f1e8220241208633017e238449e87d9153e2cb47338ba7175233bc5768b0316762c045bf82410c320c544498b949ccf2c0c1068b3b16022dfc120851d0536015431d8619062a25f42518b2d127e177c5828d4315da2ba45b2855916aa29c46e7887d0f393d0666e8f4110fa02fc470893d0fb22a7c5bf8b3b165a083449f85df0dd636ec5818b011b6e350c7338f7b171e2ee46778cdb19e218cc4858e91074609047298b5909ea37747908cfb1e320d6453084990ee61074022865d10c2099473b8c971ed13dee10685df16062c046a18aed1ef62d645d38f33062a224c5ca4f7b9dd633747a0887d017e238449e87d9153e2dfc59d8b2d041a24fc2ef83310dd62c0c5808db71a862bb476f8f7b1d063aa41ac8a610b423cc42bb863303ae242c748824109ea37747918b971cda3bb405f88e1127a1f6454f8b2d1d520d6453085a11e6215dc48581d71be60ae41248195060a00ac33a8e8306621bac5828db71a863de46368c6f18e2258418f81c50c1e348c24183e90626335c66a846f194e369c64e87ed1dce3bb464e8da7057209246f38f0913563c2c64e8da7032a02fc47086cb10c21d4c2b382a302f202046d982e30fde3d9a785c26501c23c2c5cb8f0c9e171e3c306897114b2124427986f312aa36cc0bc856709b21d4c1518f6301013b9e43c8e95022a378c7734f7999ba02fc470893d0fb22a7c5968ea906b229842d08f310aee242c74186eb1b6e088c2ad84d30746126420e865d10c2099473b8c9719ba02fc470893d165a3aa41ac82230ab6134c1d18499083a26dc0bc86eb0cba13643a982a301020b8c430826511922e5c3ec8a9f14c21684798857703ae0cc45828db71a863de430784831e1633542378f611baa3d2a785c765017e238449e89b702f2197426c8753054602041718b9706260fa4369831f19463b0410f8a5906762a646f183df1e1539b602280210ee61264269841d0ab619744db822309b221840bc8c6d18e21d4c132896105ca07143f882a31a3a04fc040831319ae1904171856f12ba3354121846f067603746d38c9d1b6629644f2821f09e60ee40b98955102e362c6c88ded1a1a3adc1d48e6d05a6312c7964f2399ba2cb475483591d0602fc4708aed15d613d47918eeb1dd202fc470893d0fb22a7c5308e8300421dcc24c86bb083a0fc432e89b718d2326c26c886102f20c7c3a9826500fe36d46fc82a31e6a15dc0408879121615bc74a8de31d313c8e0228f2318da31bc5ca8cf112c20c7c4498a670c1e33f418a829b0906107435b89ff07d2197469c831310c23354132846f1d4a32747b04f2399ba02fc470893d0fb22a7c5968ea906b229842d08e8315da2e54678822311260e8c2ad83150932213c35b841d07e226dc7918db502f13dee32784d307463d0443e80bf11c224f43ec8a9f165a083449f85df0dd636ec6dc8b03160236dc6a18aed15d63d6c7bd8b2d017e238449e864f09a63d6c1d187d9153e2cec6dc84f51df22cb405f88e1127a193c2698f5b0746038c12487d9153e22445768c6119663d942d08ee311f237ec78986f505ca011420e81c50cba3bcc4308ee49df30d6453084990b421dcc20e8d2d1a5e011432e8c6f09b221843a9826505462324040895d1df2223c19d86f3066e2964248888b08be03f417f821f129a094c7608c0f1baa078c6ec83ff10ce251c553806f180232041f38d7b07b208a401b4f7b9d263ccc7488a3f062a15dc50f882300120a6469c8bbf06263dec59680bf11c224f432784d31eb60e8c07182490fb22a7c44889ef040a2bb47b28f6f1dc623e413f82e5008a088c79d81c49ef70d6453084990b421dcc20e89331a5e011432e89b70f9a)))) (q (q (ReplayFast.packedGroup 6 0x3e640308e97191a37946418c7912c23c045cc8d17083a0c4c24c8edb1daa0e8a680c87b1a4634041724d2386b23bb41248195060a00ac33a89671a461fc469a8ed29e47360443c85db13563c8a739cd81106e04947d58e7310f237b464b85db1e45340e6538caf196211bc681831e9f573eac41b4f639f1e36040cd812b10f2099462582d30772279406e8f629f5f107c7d6c7c9068539c673889069ec73d8c6974fab824a235c7394fa9971e33ea7d3c04509423e842d4864110753e966fe846f19aa0c4c1f48fa305ca04fc3f8875309b2197420e84991bf20e8c7c984d29f4731dc680831e9f433bac3b984991dba39962698f571cc9336e6378d2e9d4f20141f48ea7063e2ee466d4eaf923220ec7578ad29f3f12842994f9d9cde002a7cdc4e31be21a4a798c57719de3a145d98f309f3300a47cbc6a915313d8e0d38f629f2b2e3c6784f939a3a3dda7c8c78714b21ee41d983370c7236041f88c6718d200a464d86a9197236c40414cf39b8e314c2ae84c319e53e3e0d38d2e9f1b3a145d98f169f132cb46778de11b023cb47c4887912e2176c2488ae505a53ca60d38f289d5332dc4b08cb50c1e3aa42414ebd92ce05f460f8ead1d7a190413b8f8b827e38cc1724f89965a33bc5df8f2d107e21e401781690bb6325c6f6836299df2ed46774ef789423bdc1d44f8787ae0302754ccb31d513e163a680ba9f07151c00284a915c13aa67548bb3176a1fb418f8df31e330fa414c83129d533c647544f81998a32e27b5c93313521f341118c6d18de258418f8f6b0f213dfe2698f5704453d7643c8ba31eb93d0e74389610c1e120c7be82d51e8633927becf5115c23dd479dcd7301753a460e28e91102d3b966bb8ae09e7f36ec58d8b3b1386394c4dc897b0c7a2a82752cdbb16fe2cec2978343147e0a6c4bd841f1d4939d673a8a4c9a0b13b42338669119e338a704cc7512c231dc63882050eca120c3078e089d2736ec58d8d3b16fe2cec6a18ae91d26341425183150e6618647524e939b762dfc59d8e93147e2a844dc81ff0b9e3cfa704ce09063e2b0c1118a531de71e4413f4f138fb204826fdccfb0b413b8e18a8009177d3d9649985a09df336ec5bf8b3b0f6218cc752c9b903fe090274bcc5518ae1e62742cce50906102c3078a531d0a258474b831e9edb1bd424c85a106b224cc7b687cc9a73375c1dd4f358d523a626fccb8f19e20e8c37a84990b420d6478c8cfa9e97375c5704f2d8aee3c5c672889113de081404c88051e5a32b465a8cb708de0c7c4b0866900b213b47a54f2d86b229842d08f5f926634bc3e68c6d1ebd3d2e56180ce9ec32e545df86f70c5e0792786c59b03cd3d9e2a588369d9334b42d04f718c9e134c3b988f90dea34b476ecedd05c93da66f487e29c87197443082649eeb335c3698cd51a2e11bc18f8cab1ee93c3e787896099e715ac679868e9cef246441d85a89cdb02ec2378cd50da53a1e2058a530eca2b0c2418e869e1701bc1f38aa69d3336b43a88e989db712641d18ee91eee0fc41898cd718ce31a43548cd512c20c7c2378e5b1b623a646f1875111be02ec43c866f1cb93ca618d80609e2b17ec1d880c89c7736c471d4f6d996632d465b87ed063e2584467879108ce3db274bcac31962337627687ed119e119a672c57705320c4c3b283e909da0c7c2338669119e33927bbc4d31dd2193c1f88c6718d23dda7b7cf170c9e134c1d186f5093216841ac89331ede1f327a8cdd71ea13a3e2e28e8e9d1b07347464e8b930a3a2a775ceeb0041336666c86809a1f0a446874cf199ba33c2776ceed05713ba677486ba9eaf33742ad4d3399ba34ca6feccdd1bf93c8e1b18e3f05a53b3e37983b104a53a4611586411dae2bb45758d0d0a1639343de860105ca2fa47278e3299bf15dc66f4f539ea6253a704cb8f1c11340666e8b8f1a013b9e5298ac3063d2c065808ee703893cce1728b598c021ef2773c22b0c822bb45758ee705ca18043de8e4d1a1a205a773ced717d238cc5348277150a142c40b4e67876217ea7a0c50d00052c065bf8b3b041a2c0c5828b011e82376c7338dd71012090430c8157062a11a444982db0b6a2b845d78d791dcd399e7a08ddb017e238449e87d9153e2cb4106893f0bbe1bac5818b011a86399c5ac8ba914423a4c7998e91147e0c542bb8cef09b600245df8bcf1d9e3c8479883590c9e134c7664e6799ba3d0459686eb1cce1a1452a8ecf1e462e3c7ab4f2399ba3bac3758f411cce295476786851bba02fc470893d16fe2cb4106893f0bbe36e45818b05160236dc6a18aed1e463bb466e8eeb0dd62cb43428f4114aa2bb443e8ad31d2e3b3c05f88e1127a1f6454f8b2715da307475486931232193c6968df109a6071417284e307463c543ef80e30ee62aac12480450a663ca425080810b52103c41d81790c82159c76d4e9786b20ae4766824909a6156c1118c7105ca071448c8f7b008a008424c841d0cba13643a987f1027e190441d88170b5234342508a4b0a66162c5558e969e473c841ac8ecd09a6193c2ad8e831e6215dc6f98a7903ae3a4479185f909ea3c2c5cb822318da31c44b082e5038a34741898cd719aa11bc6538c9d0fda39b47768cdd123232743758ecd09a6156c11181c515da31c41728b970c9e3a0c15c8249017e23845bf8b051b6e350c7958e77027e) (q (ReplayFast.packedGroup 6 0x34760e28fb1088a34744c481c50c823a4405f88e1127a1f6454f8b2d06b229842d08b1b1b6e1bac1988fb11462029c7428919107616a4250816500e2198c1868f311216075c16a853b1d0e13b474187c7168a11146de8d3b16fe2c9c6a18c53102e34345258eb70b161d7c27186930fbe2aac2998ad31d66314c05f88e1127a1f6454f8a610b423a1c7418eed04921bac5828d431bb614642078f7d1d263b340bc8f751a063c5c7748567017637cc26c87ed0ea60a8c757868f074a002c19b82b50c72052c71d8d15172e2e9c7354e3b87e2319c6348c9b1c7632e2759ccf31d6611bc3478f810cd23abc6ff4d1d906e26647268d0d102d3e46022877309a63ba47ca8f751a063e4462388371332393468688169f233d5c6c08e831f22088c63681a712c20b4c68e8ae50626124466a8acf08de3ea4629868f0ca237b40c680bb10f2257c5cf85cc9f5320dc4cc8e4d1a1a205a731c3a91d6e343440b4e29888a20dc6de8c530d1e23ec66287c7008a38a47578e629f2336047c883f100520b4a757cded15263d72759c9891b021dd456783c114b212444f285f715ca260c1698de30bb621e45d18b650b9a2d546f6856b00a2100c6224e858c8202fc470893d0fb22a7c596835914c2168432784d307461dcc24c841d0cba13643a982a301023a147698cdb1f1e3b544cc8e4d1a1a205a742c3a91d6e343440b4eb19d6e343440b4f8198a6113c46081c29dab36043e38045088a36f441b8c53188e0b4c1d98ae5066e124431c8acf1c523b547c0868e9f63071440b8d0d1496162c27187df15563a4419886eb163634ec5bf8b3b165a2c9c5768aeb1f622d745b38b6f16fa2de422b8eb117662ed434282410c663a1432784d307463db420e865d09b21d4c3f88eb31d0a37d43208eae9d670d6460e8c1f0d2629a448c875f1d4a3acc1864eb19a1a292c0e280bf11c224f43ec8a9f112236dc58d8d3b16fe2cec5968b2715da2bac7588c1d183e317462f8cad1d521a4c534891908de193c3af8cd509a60c3418983a30cc6038c038824902ca065425083050b5200ac41d86750c823ea47b88ea507521fc44e88d810ea6020426c865d083a1bd46fc8f6f0b4215dc7af8d2d1f1e18cc75382e505a60904729887910f62b944048045113a152c2488f21106e094c7854eb1838a3434525858b09c61f7c55580bf11c224f43ec8a9f1b6e2c6c69d8b7f16762cb457683591dda298412485a1032a0c140158eb1017e238449e87d9153e29842d08db716362cec5968e5314aa3b7c30c897b0c660c5451f857719de3cc400484db1ede37d420e86410cba3adc26c83a90ea63e247634eb19d623a0c7988879123218cc78482411bba202479685a112322cb41ac8eed049234345258b271d6e19046fe8fa10c1e3404022848302fa152c7d286ab106e0eb440e8899085615b418683950ebe11e43fb869319ce142c4438a8519e609dc7958f8a9e5b0ea479683591d0602fc470893d0fb22a7c53085a11e62242c77682491e023b3473282e515a614cc7bd8fa69e5b020415189d10ea6136432e841d1a6a0b9409f8641107616a47964fb1902e343452581c516022c6c69d8b2d164e2bb45758fb117662ed479f8c1d183e3aa43498a691232193c3af84d3061a0e8c331807102ca12842d4883b0c823a943f8875309b2197420e8ef91ed93cfe5808e91017e238449e87d9153e2c6c69d8b2d06b229842d08f3f1df23cc279fc6eb1d22193c26983a30932107432e84d90ea60a8c04080bf11c2218419888171a1a07146fa86411d6e0ea449e87d9153e29842d08fb1176a1dcc7af8b01160a36dc6dd8b1b1a762dfc59d8f3f008a262477c868519ca0904402897b02ae28fc2348aa105b626e47b18ddb081e3b947664f2d894214cc5694eb19a1a292c2c584e30fbe2aac6fa86411d622b4a79fcb011e7d3ec640b8d0d149607145808b1b1a762cb45938aed15d63ec460e8c1f0d2629a448c875f061a198c0388165094216a441d86411d4a1fc43a984d90cba10746fc8f6f1df215da752c967027e05f417286ab1c660eb413b881d150a2264285842b19f233a60cb8a3a9f5314044558a1315b60b2437f87ab06ea15b451d842b19f22264285881d150a0eb413b86ab1c6605f443d82e49f632c0474880bf11c224f43ec8a9f163634ec596835914c216847d88ef91e613a4e6ed8bab175e3e541dd8ecc9a030d647768249032a0c1401586751a013ec67d88e91017e238449e87d9153e2cb41ac8a610b422c0474981c5102e343472683310dd636dc58d8d3b16fe193c7d48f6b1bea134c276864113320e8c3b98eb709320ea420e865d09b21d4c151808119d2011477c8ea513123cb466f8e731f56312c43c4ce996023cfa7d8cb2d06b23a4405f88e1127a1f6454f8a610b422c0458d8d3b1f623be47984fb19d2202fc470893d0fb22a7c596835914c2168440b8d0d1496071458083310dd636dc58d8d3b0c9e3ea47b58df509a613b432083a30ee63adc24c83a9083a3604623865d09b21d4c15180811f1e0b4c5728491159e3ec45808f3e9f6301147d88dc718a62c9c2ae89190d1e20ec44385a90d2612846744fb188de19a477c85769da731b46974ed59b8e314c47d83e70b453b6e1d889069e0321e464b81691b02176c16983b315ca0ee419b849113ca2b5c4b880dd1cae) (ReplayFast.packedGroup 6 0xd6453085a11a76266466d8f3105aa3b9476684d31ed63d5c7084cdb99b63b4c7c78ed49f4302fc470893d0fb22a7c596835914c22bb477587731f421264320841d0cba13643a982a301023d7c75683a91d6e343440b4f5f8c822f047af84d31eae360479d8f6b09a63d5c567816f1e863c8468e4f5f87523adc686881699db31bc1114c399cbe35bc05d4ead988e20dc4cc8e4d1a1a205a749c1a7119a280a68ec83713323472708c6411782205c6868e4d1d6e26641d48837188e360479d816f159e3d0c79088371332393468688169e77124457282d3034e088a7b5c4d31eae31b41114f2198a61a3c0ae88fa9e8732e463782229d673ec405387c7168a28c42228dbd038a3a4405f83310dd62c146db8b2715da3acc60e8ea90d26246432784d30746038c1248195060a00ac7b880451e863aa432784d30746038c1248195060a00ac656846f19aa24645758c1f14d22c9c60e86931d4234ec5968aed1bb63c846ed8ea90c9e134c1d180e3049232b42378cd50a32103c40b8d0d14961d7c186866300e2059425085a91076190475287f11e561d4c26c865d083a1bd46fc8f6f0b423dac2bb86d305aa3cea790c081054627443a98ebd09b20ea432e8d81083a1bd46fc8f6f0b423dac79085771a5a213c3698dd705aa0b94570813f1af235cc4cc83f1017620dc4f18ab718a6311c7084f439e863aa432784d30746038c1248195060a00ac33a8cad08de33541898b27183a1a4c6f884e3196e258448c8cb51966317c62e88e1127a1f6454f8b2d1d2630ec7568c39131233b45534ead87523ab475e89c10fe201c43a984d90cba107437a8df91ede16847b5831f0aee3d7c69686d31cb6242c75382e5131221ec553817d0a9610a412989830d5620dc19b849113ca0eb46278529120e0f0440e8879068e2b4c20b8eaf1eba2e8c26681c30cde2f446f180bb084234bc43484aa9d273aa432784d30746038c1248195060a00ac33a8919164e30743498c5f18ba3a4c26c865d083a1bd42d08d2d05ca21ec0be86ab075a207444c842b13122a9c129849115ca30d46c08f8f05a530d61d4856d061a1d7c5258d0d102d3a4e65b89191d4232d462f8c5d183e30743a987f112ce3af41d48e93027e0b9471982771a520c34331807102ca12842d4883b0a9630d441b4f4381020a8c4e8875309b2197420e86f50b4234b4172813f0c8220ec2d484a102ca01c4331830d0ebe292c68688169d673ec405387c7168a28c42228dbd1d2202fc470893d0fb22a7c19886eb160a36dc69d8b2d15da0d647768a61049216840ca830500563acc6fe8df51f4234047988045095a242c74280811e8633cc41b854b1e4637d45768b2d1bfa183c2418fa51d0e071458d8d15131230fc61e8c39195237d47418d331cf6312c2ac8dcf1eea124457286f3078a339a7bacdf51d0621e42618dfd0192094c441856b18aa37b414182e50b9a04fc3f8875309b2197420e8df919fa3dd44af80ba9a2b0ea475b8d0d102d3c8e5768b2d1d2202fc470893d0fb22a7c1ac8a610b423acc6fe8d011f62111467988370a9634ec58286eb168a1f1c7768249032a0c140158e8501023d0c6fa860f09063e94798890b0a763e840228d33014e28c46de81c5066236dc58d8b7f1a86205c6868eb707523a0c7914e3b9d4219044cc8ead106e311c1d44e93933220dc61acd8113123c2c676c42904a60cdc2488ad715ca1bcc6734f719d5224645938c1d0d2602fc470893d0fb22a7c4488f710c8220ec2d484a102ca01c4331830d0ebe292c68688169e773cec5704ce79f323df67be8a031d2e01846448c789e47262464e84c31b4e32a46c08f2317462d945aa8ce709222b9437983c505a63e647bec1a71ef9339e5d18de71b0226244a98253188a15ac5438ded0b9a378c1698f4f153133ce5768d3b160a1bac7488fb1168a1f1c59683591d663bb41248195060a00ac74280811e8602fc470893d0fb22a7c53085a11bea24646fe8d0102fa1aac1d6881d113210ac30784831f4a369c6548f31095a3e840228e831a66029c2228dbd038a0cc46db8b1b164e2ba4573855d102e34345258cf3187a30fc6238c4f075221e42b6830d072a1d7c5d184c3131211e43fb869319ce15642b5850b1b9e10a43d38253130633b4542833714b212444f284c704ee210c56b8a4d0de60f044c08e331106070c3548c35186e31e418d84c518fe01827becc791eff315462b824299e726246794f43817e238449e87d9153e29847d080451bea34cc2d08eed0492376c28c840f1e8638a67668f2b1cca04fc1724e85854627443a9813f09b20b9432e8d350839398e6d384c3193a2552759cfb1088a07147598331038a19047318c4707523adc68688169cc73ec459683591d221bac731808105461d4c26c865d083a126477583a30c8202fc470893d0fb22a7c53085a11b6e0cc40e28a31014e3a1448c883b0b521284798890b1d0e13b474188171a1a292c7268eb70b1626641d484e31b021f7c555853315a638a4567849115ca3dfc1694eb3906e26647268d0d102d34767268d0d102d3dfe4848c7f1efd3e4619b8ad718f1398e3208331038a398c5968e91017e238449e87d9153e0d6453085a11b6e1bac19881c51f6228c40538e851e62242c74387c7088a36f47c881c51f62111468e8c47106e26647268d0d102d))) (q (ReplayFast.packedGroup 6 0x2bb45758eb31f42307c7548a690c9e134c1d18f7101c601141248e85176a32d418f80bf11c224f43ec8a9f112227bc1028099196e258402c832f072e3aa432784d307462ecc65987ed1d422dfc596882b05b60b5451f84691eda233c50f8995083a119c32e84ed10da13647048ac30ea60b9406787f105463af409f8081075238ec4cc8d811d9a20dc1698c531c52383a742ce85032a0c140158919183a3bbc186866300e2059425085a9107619047af8ddb081e205c7728f2b1d493d7e04089d11d4a205a777cb270d261d7c5258d0d102d3a16754864f09a60e8c0718249032a0c140158e851dde3aa432784d30746038c1248195060a00ac33a8919164e30743498c5f18ba308460f8989154e10a412983370922222c3798f7f05ca35ec43d813f02fa1fc43558753075a136440e865d1132107421586f50b4224cc4d48f5f1f1e0ea42b6830d0ebe292c68688169ddf020415189d10ea604fc26c82e51dde1972742c919164e30743498641107616a4250816500e2198c186875f1496343440b4fa19d663ec43e38b45088a36f40e28e91017e238449e87d9153e0cc43758db7165a2bb41ac8eed14c209242d08195060a00ac7d080451d0a3ec43e38db7160a1bac1988e91038a36f42228b451d663e840228b2d06b23bb412480bf11c224f43ec8a9f14c216845da8bb31a762dfc5938aed1d72384475c8fb10f8e36dc58286eb06623a440e28dbd088a28c45a280a71d663e840228b2d06b202fc470893d0fb22a7c53085a1163634ec59d8aed1b02336c6998df51d063a1c79884ad05aa242c3c489891f0a30ec61e8c3f189639ec2ac8dcf1bfa12441358ae501121bcc1e28f991efa327c6528d171b2e1b4c6048ecd15320b8c6bf4dfd965a0d646fa8e8310f237f47768249176a34ec5768aeb04a63d6c73282e5027e1fc43a984d90cba159c20e8cfd1bda2f143a6856b0b9605e477280050952375453b828110461b641b24f859bea37f430784831d0e3a0c6998d811dda09245e08bb51f0a12440b78f431b02315462b8fa304860fa406e8cd713ca3b341dc82d29e870b9409f87f10ea6136432e8567083a188424c83a309a63ba47ab8f43195e0c7c1f48cd71d9a0b4c1d983b9066e279456b80dd153201847cc82e307e231e40bc8ee51aea13ec00284a90a8d336e75c8fb10f8e36dc58286eb06623a440e28dbd088a28c45a280a71d663e8402280bf11c224f43ec8a9f165a0d6453085a119b63a0c7438f3105aa242c3c48c39188e20dc4cc8e4d1a1a205a61ccd81165a0d645e08bb311c224f43ec8d3b16fe30e46458c8d19623dac3f683a31be6126414c841d0f421b4c4db89891d9a0b4c57280030772124415a89e504a625c43c280dd1cae2a640308ba105c605e47728d77000a12a421a85471bda1d3446280bb11aa12aa61cc1c516fe26247c28491187220dc4cc8e4d1a1a205a66dc8e1127a1f6454f8b2d06b229842d08cdb1332393468688169c230ea47088e831e62246416a87891daa30f461f8eb71bfa183c6918989090605f435583ad103a2264215856d061a34747328ced05ca0c7c09f83e90fe20c4c3a9829909b237cc32e85670fda18847bb8ead1f06260c4f283c11d323e04349875f1496343440b4d1d965a0d641d18499083a197426c87530fe204fc1728c591efe1bcc2488ba91eb53ade3208eb71a1a205a76acb2d11c224f43ec8a9f06b229842d08e111e621e2416a8e871d063bb41248bc1176a2ecc69d8b7f15da3b546fe860f1a4626242418d1d09221bcc7bf82e5027e1fc43a984d90cba159c20e862109320e8c7748f971eee10d46f68ced063e0fa418982991be61fb47c1898313ca0f047908e989a3b2cb45da8ed51bfa348c1ac8d3316fe30e441b854b1d6e343440b4e8581020a8c742875309b2197420e84990746134c7b5864f12c23a1c79887891a3a190472d8999106e311c75883a89cb7393468688169a3b2ed4596835909320e8c676831f09a6193c307848307d2335c7418f6b1a6a071476a83a91b0234742488ae5078a0b4c4848c7f18f20e3455b887901762e843a68cfc9a3b134c3278e831ed62dfc61c8d1c9e77266441b4ead9bda289472f8ba110f13a6641b854b1d6e343440b4f838ad623142e582311f0533b62698f5719d93dde7748bb51aee35d46b781791eee0fc41718cd719363a6405d4f839f0605e27afc0610636088a7cbcba1174a21e41f888df1f2d3b563208eb71a1a205a769c2990da5384659683591bea19047584cfd976a2dfc5968e5f1aea33f27adc16f04a603243468b2d06b234cc5e08b7f16760e8c24c841d0cba13643a987f1027e0b945f38be918aa31dc6118883197214247ad88c51aee37b421a4ecd9bc6176c49d887901762e843a685cc9c532f046f68723152602ec43c8d6f174210d27c2cd8115ca1bcc1e282d31f32378c2ed893b1efa21e468b8ba10b9a1b4c7c24c3998a62f04567816f0d1e3c846f68723152632e443c8d1717421b4c61c4eb99f621f1c6db8b050dd60cc474881c51b7a11145a28eb31f42011459683591a762bb420788171a1a3ae46ed80bf11c224f43ec8a9f14c2168477682491bea3cc416a8ee51c513ae63208eb9038a3ec43e38db7160a1bac1988e911b7a11145a28eb31f42011440b8d0d1c9a103c6ed80bf11c224f43ec8a9f165a) (q (ReplayFast.packedGroup 6 0x378455c4f099bc208427c4cde10bc13b1e6f083e099df375c0ee4edf9bd60de2729cdeb0e7d3ea66f381149cd7379c2e64ce79bda10327bacded00b534566f687929f4b37843ab4f239bc200ba679cdcd0cb130d66f388489a5f2e5c47e4bd19b7626e27aecbc310e53abe6e887fe9d4f360c0414eb19b9a1e6272dcde700ad3e5e6db85949d3336ec0e54eef9ad63bba66acc5319a93e0e62f8ddf0fe93c0e6e38f029a5331346944cfb96fe33ea695cdd71a5537d66e08df49d2f373474b4f7f9b9a3dfa790cdc71e413afe6eb8ebe9d4337ac7504d7f981235fa72fcd6d1cbd38ee6f58e3a9d5b375c4888d570b6939766f38e5c9edf37e47b74cf599ea10927bbcdd7170e2e2c1d58d3f0b6933b66f383629a3b38f46c98e629c7b369c63a8be718b2315464e8e2f0692301426182ab1c7a16fc5aa86a30b653ce60bc89b71279398e5e08c5918aa38bc7318f3908f9348e28686649ddf371c036828f0c513bf66f1885e9a23342c3048d11061a07127b4cc7718e23da271bcc510e06301468d4cf99b861412705ce9f0f7a246411586010c82382c67c883b04ee05242d48e3709423bf40e24cf9923233e441d8eef10c93ade14182fb1d013b562a3893d0f421f6275ccd7b07ae222a744c77d15b20f5c438890f0bee31145ff8b550b652bbe5ff85b29ee7313c46f8de719362e5c6d8818d1ee5392635a82f1098e39245778ae91d1139267248eb899d3207444c842b19d12bce015830519c706547cac2491ddb3bb407183a31f2a0c4c67184d315e6193a747ce8f123134061d184989d3f246474f8e0499e333c405781c49a5b1cc405285dd1e0f160c36f8b5899e3231c3d586ff05922b6c1748d3782fa334e6698d3719e20e8c78389669a6f34dc6968f2b12ce1fc43a984d90cba107437a8d010b41334e69b8d2d15e73cac1ac4d379d5234b25acc1c516b210dc0f989f901d218b455587df09c634dc13b8e0b12323a3c1fc843696b301243de83f916b1394672887bd0c022fa457982e49a2707145f08d129ca307145f08e5096b32d640e28aed154a39425accd2705c933863b28ce109d9382e71982e515da2a947058d189caf395c5ac8cd29caf2f9c70582e49c9b07145ef8d139d72138c6894cd3838a2f7c7284d079a0e334a57eccdb029211e41ca830d0389336e66d8af395da2bcc57b84249c172bb4579806a99e32e446784df9976a2ef46fc4d339f2634cc3044f939f26382c57e8ae91c113e4e57a8cf514d138265528d1899eb33d470480f513660eda704ce09121a237407a4e09800227341db4cf599ea38240008671076d3826486838b01e933d607a8193076d336e57b8af919b633d268fcdeb05a1342e719827717d22f9c38c8a851342342c5344ed797c63ae468984e303893e8e6f18a2e99ab371c3474e81982e3a041ac8c7512c233541898fa30b42298454f87d9127a238405f8ed69c3f316462a8e1e9daf08ac3208e3304ee246441d85a9094205940e280711dae198c1868d1f150a142c40b4df3908e270c0174e8198222edc2378d270f7a012436f85830bba02943988bbb12321fb47408df313de19a42768e089d03305c60a8c1311220cfc54f83590fb22ccc0e2893d0d26238405f8e809ed737442f44f9589a63e547b58f9312c13db66e08d811b763db44814c398d560eb2795cbbd17762edc7954cd79b86267a6f8cded0fa9342668482c09a030d647768249032a0c1401586751a0221ec4b08c7505c93c0e6b5812516da09427b9c1691ee63c0c1b14cf7838a138c2c58a4b1a1a205a702c1c5183a305c2718e051be233da7a1c2170d2533f620b84cc9ccb2db46b588d7082e21241288fad9f5a1122746c1051d193c1e78387f09eb7301464b8c510e06072c1b18d179d8607c267dcb3b048138466de804e9a5b259c69687f117221d4c67d8e109efb2e345c38ba30b4a15626feca850c9139ee4c48f730f7221c4354833b17e130ee51f87b316c93e160358425154a37ba798c62f0a69336e66d89a09d0f224454f4e838fb224f26facb5304ad3b16762831e9cfb02fc3ec8e7c9c3f325c70f4d3396562cc468881270fbe2aac31680e913f2041448c4cdb880229a271ecc45110638f42784d2d8c9e134c1d180e304920654182802b0cea259c43d87f105ca1d4c6968e1189b2168432e86f508393ae608984c7125626045738cd29f1f2e3c795cf1719cb340c6ff4ce199c23392752c7c9083d3d7e300826c99bf2aac3ef4d2b89da2e1c5c58bb7177634ac66f86d305aa02ec6b981dc9ddf16a4755ceab0cc52fc66e68a9917e2186a7a2c46f0fda233c7a24d11872a292c3fb875f1a213dce6c186a901053e8e7d18f731a5938a66298dc711f5383e62c8c55193a1acc4414e01977a34ac700831e9d9b08ac3204d2797c639440e24d2998a6371c0a689f09c6f308460f8c1d182e0e5471b8d2913420b0468587f71a4e29a271dc0751a9e232a671ccb3195a335614c8cd51be6338a74fc1051d3d3af628683c69edb38544844ea1895636345004e85813a325c6dd8be717c60e940058337056a2aa41e3814b13ee2a346dc8813137d3dc66c089091c2a346a70bcf7f1c2e346a718c3c11c62346a7d0cdd718b6315475f8aa71e3f3c7c10f4eb39b7e10b27d8cfb1014e1f1c5a28a31088a36f40e28e9106621bac5828db71a76) (ReplayFast.packedGroup 6 0x3f2a88ccb3b09a23f2a7bec7e1163a3df2720cc491b82368c6028d811b761c5c29b893b1c820b4a749cd811b8215447494f819b8e221c7c051179bca1482690cb531b82348271ccb7b1b8e38e279bcb8d1e6d44565c38ddd0b2d444e5d68de90b192e066e58b8107e544466b58dc70f49443e6b58dc700d944366b58dc7084d442e6b58dc704a144266b58dc70c51441e6df85e69bab375463085baa20b371c62985a2a207371c62989f0a203371421050ff9b8e314c0e150fd9bca32341cf4bfd9b722ff44df50fb9b0237044844e699b8239a287ccd811b82280a72acdc11b02395287bcdc11b020b4a87acdc11b0216ba71acc511b7638d26e7cc591b9e318c4084b85970a37545928a76a1e701ac29689810e3240126bfcd4110e21eec6bf4da99b9231546d44d07954a260450e8d069d4f2e5c286863f1d4d43c65cb83b104d23a9a66fcb9710e21ee47535007972e05ec7534d37923207ac69b86ab0efd3a3648c8e8d03d530e648c8d3718713bd656983a9200e3bd277dcad3200e3bea7cfcad31f3e337a745cad301d23a2a75dc3a91d7610ac2b64d0f8752343c074862c9e4f071479386929f373e6c0e24ce999d20712877c1c5061a0e52876c1c509c6162a875c2c1102e19f42854d0d8582205c3fb8d0ca1d30b0433e81489e333c6418f50e7863e0e5c1974d0187e2011442788f89dd30fc41ac8ee91a013d7e1f880451dd21dca74dce9b07e13a8e75183f09dd70d640228eeb09313c1e1ac84d31a013bc677883589a5b34b419f83589eab05e41328f951ea93b860bc8f951dc1338e67186cb04c93c4e1328f131e0d2bce172808115e6274409f4e8f85ca20dc7af8e8e9db30b9476c813e99e300d43494f4399e23d0a7a9cf5308dd3b4e76980ba9ddb3bb43108546a1cb1e842a34f5981023d645ac4ef392c23bcc1114cd992c221e466c860e9e233c444b050e39352088a7abcf570445438602284d30ee5334e022893311f13d9e6698f66972b1f245338b9496cb1f2431d8b64a1bf1f2408350dd8f92112286dc7c91135356631783cf1ab143663178258a1af18bc54850d58c5e1cb2869c62f01614346317891e997305844518cb898f305842e08c78988b05842788c44a19f058457150cd82c219da865c50d0dba04f2864c50d03de31e2863c50d026231126bdc50d101e35ea862c50d022d430e286865aa183143402150bf8a1a1ea285ec50d08f942ee1d88321027942e61d883c518f142de1d880d91af542d61d8828aa1670ec447850b1876220c2857c0e7124a3562856c0e702e22d9259cc0e7117a2ce267dc0e7067233ea855c0e714d542a60738700a14f039c12550a5946a264c5b24e5f946a151472f50a3946a09ea850ca350df5365e2df82711b2d427e2df886f1889308e2df859f184542762df81bd1af5426e2df8a64a13316fc43550978b7e274a84ac3d70c7232e2849c3d709fe04f2848c3d7102a308a57dc3d710862bea847c3d7035d42361eb80fca1170f5c4f4508987ae14a2843c3d70a7142161eb8aa89ebb1b6418c8f5ca1071b644498b94a1031b641448b38a0ff1b644be507d8db2208a83dc6d90ba92efe31e83bf177d41e631e801b1ab141de31e8657167141d631e82631cbd41ce31e897b19f541c631e882aa0df18f4167506d8c7a1c7a835c63d02b141a640b82a70651419e40b84790a15419640b8a4b1a19392653486f90802060a6feca690df237f4724506390e2264465c506190e2004463c505f90e2285c6cb505d90e217dc622505b90e20adc611505990e21bbc6bd505790e212d282ac8710e21414e14f8f5ca0a3229c72f504f932a397a826c1751cbd412e3da8e5ea0931e2472f504781fe2efa822c1e5177d410e2de8bbea08312745ca503f83f2356281ec34d1ab13f7645d8fdca07709845b250398a762d9281bc15719f540d64468cfaa067186467d50318c6633ea817c9b1167140b60c88b38a057158c59c502982de32e2813c351197140962a08cb8a04702f409e5021923631e280fc43b1b2d40764a98c44a0370704611501993da308a80bc68b1af540564768a52a0272a3c3e65011840a27ba807c8e1017d403625e83aca017049c1ca500988f20522803c81d068d343e5558d0ea007154c80150059342400e2218d06a00336ec44786f3066e124440a80130b4e143c2408c229c2f373470b4dd79b9a19cc6f5833b0b5a01846438a009be737846f94fa19bc23e827cccdcd1f313cd66e68b9719363cd2785cde11e153b966eb8ee49fff375c0024ffd9bb6123a7fdcde715193fe66f3878e9fef379c3904ff59bce10227f9cde100dd3fc66f083729ba337441874fef9ba213927f6cdd110cd3fae6ed82b29fd336f43b14fe79b76169a7f2cdbb13ed3f8e6dd86969fc336ec4814fdf9bc61b227eecb670abd3f6e6f68a289fb3376c1404fd79bb6062a7eacdbd0b253f4e6de80369bb337640114dc39b8625a27e8cdc30c093f3e6f585709f9b375c2a14fcb9b4a080a7e4cdeb10493f1e6eb88a49f8b375c1a94fc39bc21ce27e0cde111893efe6f0856a9f7b37845534fbb9bb224da7dccdd907b13ede6ec811a9f6b373420a4fb39b9a2a627d5cdcd048539ce6e680609ec7373430d4afb95f6131277ccdeb155d3cfe6f188da9f4f37ac34f4f7b9bd603c2780cdbd15813e2e6de88ea9e5b))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce42e98f1ca42f305c6858ef11d06403c115864120ce48568778e771d55330e6858e771d5643bc8335209984a30a440180cd19864822620cb8f1eae3402661cf2b182e342c6388c6b20ce43bc7558e770c8208ac8078e831de2483c9098d0b20ce43bc7558e770c8208ac8078e83187233a46088cf1157e41a463a8f0f182e34d420e8ed11bb631dc62d8c5519863ce475f895923f23c741c086bf21ca31047625213971e48467ab8e9aa41f31c48c951f99c662fa45978e49240a4832661cc7718ea3c3c78c8d0b20ce43bc7558e770c8208ac8078e831c6630e46748abf20d22fa46088cf1165e39246708a05182e34d420e8ed11bb6174c07c89c7126a3c748728ec5240a483404f8785198636ac7408e0312961b048fc8ea11bbe0f7c79183db19b1330e6d08c751e1e33845028cc312963a046ff86510d5e3dec79183df0afa3362902d00f16324812906cf1b241736dc7bf520598ea3c3c67087b10ade05a4721920519b1482660b8d35083a3b446088d0b15fe3b248ba90671de243bc74192079d563b368078ecd1ced31066d78c40a40b140c5be8bd0a4072dbc6cbc14117a146668c68c7118d64662620c3ed1dfe04d48678e6709ee36945f48da119860c444a58e810ca2448c6208d96998736848fc8d1f198619447404cd3a31a31c48718cd2a4032ddc2368e6aa31b349c57f8e871a5a3a0c8c6509fa13e2d5464885bf0d462bba8a1cc5b18aa36cc7e64d979b2e351c8a151ffa02231c463a8ef2a3fb3b44485900f1e3a390c09d81c71cba44ac0318d751f1d47ee64d807f1d4d47e662d8c571f6d47de2e588c91fe547d660d8c1920b147ce6328e9aa3e3459c55f8b3516662cb48aa8cf1183630646088e0921d6393a8f7cdf91a06193a8f6cf2b0c9d47ae5bb8b7b23aa3bda8f4c35f088e3fca8f3caa500d633d484e51e58dda175c82451e39b4643d28f0cc8b1e1e327470151df982a304c6bd5155a0ce455468651dd98ca3d5a8edcc6f1ead47665968b331e4e34228ebc3e5221547567b38e76a3a733046668ff0998b33446628ff09a27307484a4e4d9dae39346899058a3a33dec7388ceca39f43b483251cd91ae082467251cb84ea419c5f251c99eb23a0c37a8ef1083a382c8e3ced11e393f667a58fff1fb212a41b2907d17093f667a58fff09523f628e2cf271a11470e62482751b462adc68d91c19c2a43da73fc5cb13120b8c7d58ebf10ea3d22792d0ed1f3630446844f959f2a07b43bc8f2496b32d6400785a51cfd46068779180a37f3b9c78851919aee46428decf391eb146ee3578ec6a37343bc72351b7974640e28dad05f0b5a347a8d9c4c9088a33c472351ada1de46b28d8cda31ca946be7cd90ed164e34228d6cd0d234a41928d5d009157e33c459390e8a3532bac57891a7954a43ca8d2cb271e4d34b67438d2d1d06403c70551a392be44aa8d0ca7917521bb42aa90491a9e443a8cfc6851cbd46766bc912aa3370f6c8244d058aee34128cccb8f232f438c75151959bee2ee46ff51939eae43828c8cfff1dca12a45c2500ba016463e7228e9ca31b403c8bd518b94f215dc8558df71da600946b790509bab328c6ea50e79db2342c8b38abf165a43ac6089174a02745645de8bbb176e404c78890e7195632c47a95159a2b22ef45dd8bb7202a3b9c6548caf1ea546268778b33165a46028c3d06721d646166088cf0a3072e1c5c48f090f163e228c0d0651a1a3044793517f971a2e1c5d18558a2fb2ccc7cd8b2d182243b4684517b84563ccc32091799d6a34428b6d16d1c0545de5968d0922ce2ccc6788e471a163b6479386411d6945d68b38b3319e241948338f271a1645967558ed922c945ce7168013180a346a8b8cbbb176e45be7698e6d22db329c6ff4dfd9ece39dc7558b33165a381c8add15b1e4d45ae8b38b33165a45ac8b38abf166a2cb460c8c11029a43ac6fe516ba2d2419461c8b351666304c8b58eab1cee3d9c0668ce922c637f28b5cb331e4d2f966fe8be50df21c640c14be597c22f9468c516999e234328b3cc3919d145963208e76a2c733c483351619d6a43ba8afcc6719363a228aecd9f21f534465998b2d1a21456e8778c111c8d37be59b8b3519ea093c6f7515997762edc2bb8f3ca2af455c59a8b33165a43bc7938c1b183230447048e471c9d455e59a8b2d1c0e34248aacc151826393c7044e27967636947134e199b8e314c70c4def954a01ac6f74f71989237047b84e7b99362e5c73d500580d614b44c08a6908024012801c06b0a5a260437c804d2005454e6b58dc707ca18a2794c5511b9a3ca2697cd450f920034697515196aa1f2434d8a70a29f35143178ad11a5d45366a3862f0f2a1c92782cbc102c22904782514b992214344148aeea293351c07389770e49451e5aa80e7039e29c28a2cb55146a27ec5384fcb967616fc17b8fcaa28732941eb848701a1450664883d7121e2bba89fcd470db20174392513d96aa1b642518a70a277351431e87771a5d44e65aa863d103e29c289bcbc110e213cc7825135994a21c440380d0a267324443880f715dd44c659d887112623f2a897cd4503d234ba896cd45074e34ba895cd4503ae34ba894cd47047a1c92893cb55059629c2892cbc102663c12891cbc1062e3c12890cbc1016a3c1288fcbc10dae3c1288ecc9109622bba88dcb3b109a) (ReplayFast.packedGroup 6 0x315c62c8c55052e04ac9408f1ca50b342c93d91b91d5648748b08dd31bb62fa45f38ea91cee34d4320841d04563b449428ea91a1646e47558e770c8208ac69a841d22c2376c9415285a0323c6c6db885d1efe3c72941cc2d1862403c7688dd318ae316462a829702563c74940ce4324ff3fb4149927d9e8e36dc7d5527b9a1649ec60b8d35083a3b446138c29182248748b08dd31bb62bfc8078e831b6e217478e8f7f067638ac0cd92211d9245d4778527b8456190473b8eab21de419a904d0ef20ce342a910cc75247a33628b0d161244248249359279157e41a2935cc77231a47fc9358ee71a1648745bc92230f62498475590ef20cd482690492791a162afc875524196622cbc5f48be304720cc4802526f9e563aa47785279987233a2910d2211d5649e49374b759df62c6490152738c221bac127526f8456190473b5279a412342c93c8c77231a47fc8b0926b1dce488475592610f62376c5f48c7517c63b247548d351872475420e8ed124de48746db927316522cac9118b6716ea2df475d8cd91b3e3ec4802861124823c72939d20924e549e693c8b2d22ce2afc8755279a01e3a0c9048d0b1de2307461c8ce9248949062ed9240a4ef30e46748ea91a6a107462b8be917ce315480c8cf11e3648147d552759a16221c9225273987233a455f90eb1a1549c65878be917c62cbc1169004a4df30e46748abf20d149b62be83db127245ba920cc5718aa48cc7da52638f363ea2930d18d23fe31d467091591e1e39dc76486410456403c7418ef1195a32cc68252219a1643bc833526b9a162ef48cc923f1d523bc4741900f0456190473b8eab21de419a911cb1716562ca45f48be317a22c049115161a2c23cac754926b247e3bc4741900f04561904910526b987233a49048d0b24ba3aac93591611e563aa4904925d1d5639dc320822b201e3a0c7788c3919d2342c93091611e563aa463a8f0f241231dc9318e031e32340c6ff925d1d5639dc320822b201e3a0c778922d1b8e34d420e8ed119c2281453c8ddb193a499c79c85d301f224d478e8f231d8a14dc5ee8dab221a44445bd92411ab633645b387cf23a149ae8ea814d248949a65d18e94a4cf30148078e831a6a10747688ddb17d2316c5f38c550d663afc4ac84f707da42f46118eff1c1e30ac61885371a623c741c090e4a4c74584904926524c63aac92e5263987233a468591d5029a4912932cc751e1e3aa47958ddb24ca2d745b38b7b16e633643818c97187233a46708d0b18ee49747558ebb1cee1904115900f1d063bc493191e524c1499663a8f0f187233a4685926524ce30e46748abf19c229e468585d7221e353491790eaa4cf483c2879244a4cb3aa47958d0b1de23a0c807822b0c8239dc75590ef20cd498e78c8bb31bfe35746b78ec510a2368c10591d0a4c3483c92fc50f2489497668590ef20cd496e24492599aee412292bd18d23fe2dec7978c05247949565d49048a1cf35348185253a21e2dcc73b8ef6a2c33b2437a841d1da22bfc8b0822b201e3a0c9298c1d21ce3bc2929d209187233a49228d0aa4a332cc656924fa48e3c628b0c64122c2342a923d2471c0545e6685924b1c0d488673b9225244149369268c1d22f23bc2926cd0b1c0e39dc755924b9e4e2c9c8dc52499cda3b4c923cbb31bfd491655f90eb20ce48665938cf0a443419c685522f963e2954818523b96da250c8864cc38bae0e1c921cdff1bed485e5d18e6aa2c345848335209982e30446148c272412485c24092431d5647546618eab1872305c69a841d18ea3cac7878e770c8208ac8078e831de2483c91f922916e63aec91d8b7b019248ba661cec9198634d420e8ed115fe403c74191751de1330e11586411ced485e60b8d35083a3b4460892272412309c6148c17242e330c7648ef11d06403c11586412441485e9048c291822376c62d8c551f1604bc2f88e1b1d7e485c764920f187233a455f8c171a6a10747688c111bb6342c833906921de33c47558e770c8208ac80791f9243148be70f8cd8a477403c7688ddb18ee316c62a8f471cce3afc79c85d3126a3c7491d8ec4a453305c7958e770c8208ac8078e831de2483c9148c3919d230446859067245e33c2921cd0b21de419a920ced718ea24ec1ef91eb19b148fe6388c6b242548f662c8c55192e220a91dcc5718aa1c5c49d8fb4a47305ac7989231112a443a91bcba30f363a5270ece1d1f5548d63758611200948ce7a790f6a45346348ff9159245148c62bb85d7070e3cf2917d22d1d92281453c8c7118d6443426f8b511e461bb47c78f571d3548b67648c7118d6175c1c38f8f1eae3a6a915cabf187233a2914cc1718ea33847878e771d9219047788e7d9cfa08aa913caff22e9489675590eea41730446858e071e4e39dc75552219a1639dc75590ef20cd488e58390049987305c69a841d1da230446ed8d0b18ea3c3c61c8ce119d21ec453c8abf198608ac807906720d243bc678921d1d5647549118b31165e48745f48be32436488478e52238c562d3c9118f1c969f26245a780c91e8e482a5a7cb79182e34d420e8c5918aa220c64e8b191d022f445a78503221a390c6f6896d1fe5488e5988b2f17d22f8c910c6eb0c22401290fcc5918aa325c44e8882a43b2fa47198be3200739245758af115ea400a90dc9892419330e3208cc2a433)) (q (ReplayFast.packedGroup 6 0x46868b1920f2122304493c8abf21d248744e18ec9247e31d47878ce114f248b45bc8c771e32443450291611e5a2f746ff91a11a05458e8488ec918ea3c3c6708a7918ee48fc78c9279157e458c8ba90ef1d5639dc320822b20d249ac90e8b791cfa3b147648ea91a6a10747689282a2c742446089279157e43ac6855283a5060a5c7bc5091a122483c9168c751d923c3c6708a791872458493c91631386487480490ef19e248ec77d5163a41e48b463a8ec91e1e33845028c77247e3c6493c8fa51e5a458c90e900919e21abc6ff86ed1a05458e9168c751d923c3c6708a79247e31dc78c8b79221a2f746ff91a11a0542466e38ec91d522fa45f390911852309c9048eab1cee190411591632456309c6148ec918ea3c3c6708a7918ee48fc78c8b791cfa4884762522ba45648728b1cec91d5639dc320822b1d5234d420e8ed122c6340478e8c751e1e33843d89279157e41a493851639d923aac73b864104563aa469a841d1da249e455f916318ea3b247878ce10f6249e455f906924e1458e78e90691d923aac73b86410456403c63a8f0f19c229e43d892791a16487490d862b169e458a848d09104363f4a910cdd31d5234d420e8ed103360a5c78e851924fa4882680cc751d923c3c6708a7918ee48fc78c9279157e14647628e7d16f241a490e4e7d9ace3bbc8878dff004a340a915d279157e41a2932cb2f166249ca938d2791a1648745bc8b1917a21bac833927119e145868b0926524562cec93c8d0b24ba3aac8ea814d24894586932922b16762cb48c68d2718e231ac8b08b8f247e3b347ab8eab22f239f49038d00a2c348ac59691612516499c58b8eab1f8e3aac5938b2924f22fa47198cf120123924942822b0c8239da58bcd0b21de419a7e3cc1d1a633bc473b928d9d064a343205285a01e3a0c93789c319a5499e945926524562cec59692791a4e342c9228e7d983a221c7788e7d1e754a36807822aa51748ac59d8b2922c2374c6ed9279157e31dc5f48c7518b631547198ec91d523c3c69a8ce1083a3b449458ec91d5249949158b3b164e458493c928d1d5639dc8ea8641110e08ac678928524cd4a36932922b16762ca46938be91c6643bc8bc9009110e392479d928d04554a2e90789b50186481c7558e770c8208ac8078f1d1d064a2c6158c31241a256404f8d3121ca1d244e38ec51e7241a46d78e491f8e2c5c6a09030a5173aa46e98be917ce483480c5207a2c248ac5948be91c6643bc80489c31c91499e804921ca4cb49947668eab24b94996932822b0c824034915916124ce481c66981ab18ee46348ff8ee724ba3aac9308a79245e35348878b6d1df549969158b2d24ca4584933920719a606ac37a841d251631dc8c691ff1dce374c6ed900f1d063bc462e8cad196649446828a79245e316c62a8d4d1a7a443c92b8f38a40f49949378e83240e4972933d28b24562cec92f5265a51648ac59d8c7718ea3b247548f0f24ca3384701925d1d5639dc320822b24be483c917900f1a6a107459d8d3d24ce3ce292fd27924be342a945d22b165a4a2c9409161251e382c7788b3b04561904912929123922ca47198be91c92374c6ed812b1e2649fc8bc8e771d5549fe62b8c5918aa30c4616927ea52321748b05225a01239dc912528f8dea107463b918d23fe3b9c5938b29165a376c93c8be91c66403c7418ef1183a317462f8cad196633c468290091c9221749478cd30356030c873528f962e374c62d81ff21ce40c46f68d3d1fe63c7c7605281a51648ac59d8b29165a45846e98ddb18ae2fa462c8e3324de3a0c807822b0c8239dc75590ef22f240246188c2d1c9221748e49281111e38947f6812b1e254a0662b8c551b6e3eaa873ca7916f22c5c873910ea5174a2c9158b2724f22afc8ba8cf1251a41a490e528b8456190473b8eab21de45d2946cec91d5234d420e91611bb64a0a944cddd0b9640c469e8f38a4fb315c62a927ca2eb419c685522ba456342c93c8abf21d53dfe71587a6a45748ac7648c11182e3dfc69a841d1da22bfc8ba4f7f9de23a0c807822b0c823dfc73b8eaaa4af495c78a8ebea457342c9158c11182e4584685928909024a3411586411cee3aac8779066a45748ac94580cd23aa3aac8779066a51b3cac61c900f1d063bc49078f7f035631d47878ce114f249e4685906719e248ec77d4f7f9a1643bc833522ba45641a2945d161251248749458d271efe4a347bf8ec92516376c8078e83249a3d9c94089c319a54a361158f3b24f248748b089c324ea334a766d199247e49bc7418ecca503403c74186f5083a3b446e98aff110e0f9c8bb8ef118ba317c7f9862b241a0a5c8e44f7f9a164a2c8dc8eab1e563aa473b91d50c8208ac8078e831de24a144e1920ea50b34d420e8ed11ba6376c5f48be7110e406490682971e394a2e9458d0b250a3cac60b900f1d063bc468589c3241e200c8ea8eab21de419a942c22b0c8239dc75590ef20cd4a2e693928b1d92305c685900f1d063bc46fe88031386334a945c22b1e76200c4e18cd2a4fb49f4064527b9e8e3d8a944d2891a1649ec8dc928b250a3b2437a841d1da249ec6e391611ba6376c7bf92851bb64584940921c9eff36dc42e8f1d1efe125484c8fd2a51708ac3208e771d554a2693c8abf20d14a1e1049242a50330b4618900f1d921bd420e8ed11ba6) (q (ReplayFast.packedGroup 6 0x3f5617d8283248d4a469488f189d6f342c8ea8eab21de419a78fcfbf1e3e3afa669c983192a36ac7825205963e4812911d21d16de488c90e4f139e26483c63a8ec91e1e338453c8c77247e3c646698eb71faa497c7628cd922c24754764923f18ee31d47878eb71d8a3f5466c8ded1f1e3e7c76b4cd399a6300c608920f1d9231d46138c5918aa2f8c58b8e770c8208ac93f8cd3241e309c88c527f99b20d24420927f24ae47546268e191f963fc41558e2f1d0233144b6910300163af485f8bfd1fc949fe907884106922e8c764923f1cee1904115900f18063aa469a841d18ee31d47878f1919c2316462a8e271f7e36546be862b1cc63ce485e8e03110635dc2448c3f20922d3c8e691d49e27342c93c8abf21d54a464d58a25248d39f66f68c751d923c3c6708a7918ee48fc78c8b6d1cfa4434762812505f637fa947cc97180a20846288ec91d5231dc5f48c7517ce316462a8be32032406c75e90bd1cde42fc7f28e2f1ff62ff44098cb8a5033f2c1554f8f974631d47648f0f19c2242c6388c6b16e23d5c74d895f1ae244ac7358c3511ea105c8248f8ea4af2e8c7648ea91a6a10747688c751e1e338453c8c77247e3c648e68b7b1cfa3b1428c8f1d24571f849154d419ae62e8c24492858e9a4122903c9f31dc944666288c031b4a210464b9119240e387a58bcd0b1d5643bc83352679c263352945ccc91f81481e6c8909f05552d3e70c8fbea4e335f40878e2699a749e455f8d0b19a643aa680cd011e313f2e7868fcb1b163352680c44f0aba491a910d21b0c563efa672c66f0e9a3392915cc751d923c3c670890b18e231ac735928382764842935ce3f21ed45865bd8e7c9d8f3b3c7df4cd398223b249078c751e1e33843d88c3924f2342c6698ec722c233640cd906716ea33c2763d279157e41a490e51619822369461c8c2724f22afc6858c071082325c88c921f1b220aac8349067213e33c462592411d75498643e8e42a4ef13f49085119980e210490f90bd2231334e68590ef20cd497e227855d1d013f564d58a251d0149766cf8cd4a343342c8779066a1cf15f41ed8ce4984f309c8738b3b234249747558fd51bfa31dc8c691ff1d9a3b9c92f928d19a649dc9308a79187248bc6a6910f16da3bea93bcb2d1cee1904115900f1d063bc46569276a1cf439c7648c751e1e33845028c77247e3c646138b3b2342458492e8eab1faa47549168a551d8e29e49178d571a9a443c8888b5d17ba47946724fd5a4f2342c0a69244a1cf309c59d91a124be483a613cd0b184e49e455f90eaa4fb15f41ed9242a3f302740c68367249148ce2528c4d1b3e1c5c91952779966330a8a1d2511a6148a67a38eb096a343bc8334c27984e2d4468590ef20cd2d46685927918223aac74b8cf120cd49360af90a10d9a3cb47d286af0dda3b8a613d279157e342c87591a10902483c0668c11184e3b2491f916124f2342c92691d5245a2d446789066a49b342c75590ef20cd2d4645a8c751e1e33845028ec714f231dc78c91bb16a237fc88885cf1a06353c8f24c27a34249e455f8d0b184e03348754c27a4f22afc68590eb18ea3b247878ce1140a3aa469a841d247e46848b08c77185230946138481241e493473b91d50c8248a4916822b16f63e948078cd90dda145470f8e031e72450c064524d9a163aac8779066a34346849268b2d24ee30747788e83201e08ac3208e771d5643bc8338d0aa40b34f44049030a3434934685927916764912926d24d1a16304493c8abf21d5499628a8f4aa49b49dc93c8abf1a16493487592791a163a5c6789066a49b3aac9044e97982e3a5a8a1ce6722853c265c48b871e1137f66938d0b1ece3cec6fe822b201e3a0c7788c1724994a36937928d1ced424693c8abf201243a48778c1718223aac6788e97966634c28b1ce4309ce3c7293bd27722c62cec93c8d0b1d2e48744e1920f2122221c9225091a122342c8ea8eab21de419a74bd279157e41a293bd16324ee31d47648f0f19c21ec461c9279157e342c8349067244643bc5b78efaa4ef49e455f9069243943960b49232a2c749e455f8d0b22c630448755163a2c6483c8b09279157e342c8729163241e49dc4e19279157e41a490e5277a4f22afc8348c271852458c907916124f2342c93b8e971d9248fc7558e770c8208ac8078e83243a3aa469a841d1da231d47878ce1140a31dc78c92651e3a46847648ea91a6a107490e8ed11e3a481463a8f0f19c2281491f8c7718b6316462a91f924fa256491e88831d82336464e85151c060f6c7d24e9799e2419a93bcd0b21de419a872ce4721d248744e1927919e245e47648eab1cee1904115900f1d5234d420e8ed124ca3c748728db724ed48ce2ed92331d2d3d3e7a78eb0a1cb3a0c63a8ec91e1e33845028c77247e3c647548d352343468435784c11bfe439468187270dda3b145598fa4a34331d47648f0f19c228147548d35083a31dc91f8f191e123cb437685151a063ce46ff861713963b1293ac51f06ce33b28b1d09122c649d48488d0b1006475475590ef20cd49d6848927922f23aac93a91d4a2c7342c6088887237230c68ea8eaaa1233b247548d35083a31d47878ce1140a458462b8c591b8e42446088c31185a458c907922d234229547d28ec721ce374c2c7921d244a1904115900f1c863fb40cc90991fa9) (ReplayFast.packedGroup 6 0x4ace43b92b1974e44aa939cb31165e49ca957c5311fe14ab61d58d38a557431c8a5cb5522954aa65d3919ca32f46346388c6b0db6465a953c6ed1ade2acc83a52a59c762f4c72e4c5998b231542208c9d110548666d08ec4a1234024848921921de2cb47e38eaaa547313c66a8f21031a3412950c1690bb633b294fc57d082e3ea294ec44f0aba3412892c4c322494a6e5968fc69f3b3e746765299966e3f1a90fcc0710823f2c155921ea43349e4804921921214a5e6a58d492071496667092591c054a561968ceca527317462f8ff09eff38fc67650bf963e2db4887910d1a9e35340928cfb20663b8c92bcba920a1489e71b8e859a2e33b28bacb351f8d309e61391751d563a145968fc7244e49e49228d0aa2eb43bc8ba4e85a44e49e455f90eb1a15467e3428b1f1a9e35348cf9034a1473cf45bd8d6b2142428c940910d1f52352c4ab90a49a6330746984d11944a26ac6824d319a2234c2919ca251356490a8a1ce012285383e70a90fa9e7b15dc10488d71e7947965d491e4a50315dc5bd910f1dde082479e51c98412235c7715209948a39aa905ce971e4d489e6138c11182e1bd420e8ed1244e3bc4741900f045619049058e971d564822693c6f5083a3b446938aff1e3a45ec8e4528f9752462a8b6cf19070e175c8b64f1396e635947774be79e32063404e9246a2c3362c8984c2798ea3b247878c77247e309c8b08d1d1d8a37b45f38ce11216281478c918d23fe3b9c6388c6b1e2633840c6922d23f13c4e66c8ba30cce39f46818dff1eae3a6c4af8d71234639744258bd91e45347678c86c10ca2491a916ce7d1c053a060c6809d1d0145866859161245a475475590ef20cd309e6138c391df634726abc83f1bfd2c5e00590bd189a30446028de7162d458661c8efb21de4582911d1211b663ce268ecd0b21de419a8b1ced122c6403a613cbe718ea3b247878ce102d63aa469a841d18ee48fc6138ed72512336468e922d24462ca4595922f240a353469d824f1aae374c2308f1325024a3a789cec51cfa380c64a8f13180a383c79c900f1eb208ac91986411cee3a1492b4f139d923aa469a841d1da231d47878ce102d6349c76b8f3b23aa495c1158de31e3a176c7894d57a4462f9c63a8ec91e1e33849178d4d1aae29549448cd91a3a0ed45028c77247e3c6461390bf17ce31d4764922d2512336468e8c51184e4a3c6d08cd500163af47bf50bf9d8a39f46818dff13963c8c5ea8ef91bc6495a707cdb31c1e1acc85e911e9c5f185c7b14e19992a49fe6d59136a51f342c8ea8eab21de419a742cde31e273bdc5b58d20a447488c789528198a2368466a800b1d7a3dfe6db8e36a4473b2463a8be72512336468e8c5118ee48fc7878ce1184e300c9118f7f1ba64a046018c1118a2368466a800b217a3a12940cec51cfa380c22092811c3d3dfe9118d1d18063b2463a8be7251233646288f0f19c248fc6138c771efe488c68e8c0318223b2463a8be7251233646288c271b42335400590bd162d3dfe7628e7d1c0632547bf8ddd251e3f2c89087751b1a33527bfcbe718ee48fc63a8ec91e1e3c646708e7d1a0637fc4e58c11140a49e46858f230d5e33c48334b178e063a1670f8e85162d4a3e6ee86ed2262380c6ca8c95226d488e91691d51d5643bc8b052578e06325c6288ced065a38846db8e36a2c3419c685522d97ce31dc91f8c751d923c3c78c8ce116da48b48b09257024a353c6ff8d030dda495268ed279157e34748348be718ea3b247878ce10f624a3c9114d1da4f22afc68590eb18222f9c7648c751e1e33843d892791a16347458c89c3240633c48334d1da4f2487455f9068a51f270c90e525797ce31d47648f0f19c229e45b6922d221d4a2663a8ec91e1e33844858c77247e3c646388c6b0cce439c5b88ba31f5239ac20b8f571bfe3a6c6818b9b1e3f1bb48244f13a4f22afc8758d0aa4bf21f45e84b1788823a028b0cbe718ea3b247878ce114f248b48864eb799e2402273ec6ed17522acc73e4be798ea3b247878ce114f231dc91f8f191dae483c5f38d012522336475b8fd51d8a45848ea8f9e9fab3f5478c4e7d9ade412275bcc77247e31d47648f0f241e2f9c6808e7d1d6d2f9e5f38c39162e3bec87752859ade4a125f3cbe71d9231d492f8cd91e26483c7548d35083a31dc91f8f0f19c2342c9028ce51d8a1e5c79c900f0456190473b8eab16a1339663b923f18ea3b247878f1919ca3e3a5f3cd0b17ce403c11586411cee3aac877906697cf31d47648f0f19c23c4c9028b1f1676483c7548d35083a309c63b8be918b62f9c62a8f1f25123ce44d18ebf09ee04d470d8c230f4e3f0c2848cb91b663c1292fd25f18722c5c77d90eea4bf497c9078f13167631d47648f0f19c23aa469a841d18ee48fc78c8c271a162c7c92b8c51251e34747018bb31bfe14247bf9289201e08ac3208e771d5643bc8334f7f980a227470f8f7f1fe1495e63a8ec91e1e338478992051d5234d420e8d0b24ae3c4c9078ec91d5234d420e8ed118ea3c3c67087b124f22afc2078b1721de3aac73b864104563c74834927ea4af3ce4807822b0c8239dc75590ef20cd49fe90e829724452c5e8338d0aa4bf342c764920f1e26227478f900f0456190473b8eab21de419a78fcc751e1e33849028b1f1d5234d420e8c2718b631549448f1f1e71)))) (q (q (ReplayFast.packedGroup 6 0x14dc6029135185a3a626abce7d1e5a355c6fb528796f63bbc943910ea2c3300c6249160a3af357c8eb53499632270c3e38bd0a68f2a1c82e4fd99ea23f629a2c8511a094d0e6b38eef221e0094771534184623d22620cd5f18814cfe71f8e5a99ff367c8b3ce451a1d392e7259064a5bb12248c8500da13e0cb299ed33d201a403c74192dd22ce2afa806d00d1832306c99e8e09235230e46748abf19fe336c79992c4a67b403460e86f5083a3b445768ed91d22403c7418ef10c8239dc7558b2d167a460299dcc9d1b4e30146c08c491d123a6299cc5cb081e051c7d58ecf1f794cde0c68f2e994736c466f5333913a33b2969c2751892360460284e11822314c0a68d9f25a64ccc7f088cd1916014464d871b192e2b6400981f11d7a42e470d8e2d216a388c65192c91caa33547d187051d7e35fa99acda7193a3a22999cc0518a605347448fe0a663361c72a4e4b9c9643b2997cba720714cb64d1932b830a4172994cb6d24814c9e53d8df4a5e349246b3910f1dde4bc2992cab7139e4182991cb6b1aca250c88453219902396a98fce611d394c4e6c08537180a191c6298c4d26263a645fa8bf322ba0ecc73c8e2d092a447480e8c9b0e363e4498ec1a71d61498e5d18b7124c54c1624a8647094a176c98281771d61497e5b7812b24bd4c6e8d48e08a4a737046b29252a5db300c6d292ed26154c668d48d18a62f411c98ac6ed24ad4c0e0098e211c5a39a40d39302a627367c6298d810efa004c8af8e2d1f22233487d53119c5a004c985530f9746199c7d44e899d122b62986cc491cf238b4982801317ea3a62744cc591d114c2e6028d1aa61306746cd92d69e8706745f98f431fc14c1e78d8e729de7447480e4f438efa07c48448e23220238a2806d00d164e3d0c779900d0dea10747688aed1db2190473b8eab167646b2779d2c1201e4b747414f6b82723daa806d00d201e3a0c779930716661bd420e8ed115da3b643208e771d563c9c8325307a01a1bd420e8ed115da3b648078e831de2305c3208e771d5646b2779d2dd1de62afa961c3870bae3b8a806ce571ca240348d492c31c114c1624a8e731e524c0e0149020a603270c5e852ff9e823a4c72a802921912d960af8343227a2d92745ce451d153ade3c38eb725f54bf65b7894320171324884500d845619048068ce9258a2afc799900b19b54b0e5768f3325854bee3c38e2d1e8231649649028a5f32bb479992c4a23b2d5488e52f78256140c5e852f58c96346a979cf1714f237fc8e68f02a32b2ed48ca52f1804a490a7c6c4c924053c5e78b8bb51f194bbe6cf8e54a5db2b647448d9122613d865b88d05121649f42b98e6b1cba2e845cf84171ec14b9e6b092e6a5d71834676523397762edc91952e9898649fa973c9d91be94b9613c82f323893a8e264844523893d1642387c720ed40465da8bb91e8a4042779cc3919d140468088b8f1de63c447515185a2ce2afc8c25177a2ee459c8d58cdaa5c71e5c6d44f9d9f3a441275bcc9d20b9454e3208eb5235931061f28c4122a54b7e7a48fc4a5bb30e437a841d1da246147788c1d183e308470491a925ba2c9c96f86411db2336c6748eb6a5bb305c87492dd19b63b6432051a9a3522bd47275185965a2ccc8b391571d5639dc3208ed919b640248c290e8a5bf381c96f8b2d164e39dc7788eab183a3c9a970d10b215644ba96fd2dd1de22ccc73b8eab22b54b7660b8eb52371433696d91d91836306486652db982a304c866d1a91a313a8e6328ea29f77259423584631f763f4486684529ea74b4479c515ba2b6381a80acc050a6e1c5c707ce0f1d314b566cf92d4a5a705349694f1799c215dc2058f0f1e2e40546558cb117723d4a96ccab71caa39e48034f8d8aee3e328b0c8410902458296ad2d522b94b5e87d92d5864e43d28b0cd1b1ee2458456c4e7f881e39fa969cd9f1ed93ee67dc89151bb14b466038d7d143644c2967c00b1c514b366fb80251da54b2e2888485200944d629b8d1aa57341a466d8f3325874b0c83252c1964e08ac3208e771d562bf479992c0a01708ac320900d201243a48058f3315fa33a495c4d479a8e44d2964cc9f194a407a950cc972541463e8c792baa58f392c95d52c59c0e4b0e8c790eca583392c7cd4c599922322c82e4fcb954a40126a0c1a519b949066af9152a57f3f041958fc2a4e72eac5d8903ca57b06946ff51a1992e33b295dd0ed1a11487e8848c418f16442a8d4d1a91c9d33fe60890e9253633fc7558afd1e6534ce66d8f331a662f947038e451d3a43b25f2d1a917c945f6725917ca30f459c55f8b33165a461a8c6d18d18e231ac6205279a4f2342c90f92bb24f2342c9228d0b1d2e3aac8779066a43f33c483352bb984e49e468592bb243e49e468591a125763b2463a92bd19b23aa469a841d1da23c3c91f8c39184e49e468584c924e64afc73b91d50c8208ac8078f1d248a262463b8d0119c2309c6de9279157e342c603884120d2419c910924121de103c28c8ebb1e723b146238d411f96380c1558c58a57f342c75590ef20cd46866789066a43f483c4238cf120cd4af693c8d0b257a31dc91f8c751d923c3c94892791a16487c92252bda57a309c2648c3123414af66789066a43f313c6138dbd243d4aee93c8abf20d2487295cccf11d2e3aaa95bce2d159e335295acb0b19e5) (q (ReplayFast.packedGroup 6 0x3c4465a8ea9267a4dc49288f2f173e4df48088ee11c3a3c449c78c0526e632d4754933d26e24944797901112162bfc7028c21183e13f409d8af30c8239dc7558ef726de31246d18af11c9e34649c682751e8238b4315801327223a641858f9f24c6338a70ecad523394e1e76c86411cee3aac8d64d15995a32cc93e9011121638149318f9ea71f3c4461c8ea9267a3d948718cb526e249447978b9f26e64df48088aff1842307c339938f1e223aa499e8f6521c614dc9b98673270218ac65a937124a23cbc5cf937d1dce40447028e9d18be31745528647063639cc24a8e79264234549c38f0b1b7a38749ba84fd26be3b840f6919c9a2b3c449b98ea9267a3d9487186730c8e14dc18d8e73092a39e4990888f01ba34540b084ce9a2b38845528cb526e2494479793810c564e4419a8785180a4df43278cb3195a438468a8ea9267a3d948718b9f2022242c57f8e0509d24e0c16a8ed11dc23bb46bc81ed1a7e271c28a8f4aa7073b643208e771dee2ddc27e86671cd534567508d15189a3a641858bf321263794646876ea71f416468c878723524dbc7558e770c823b647708d7915aa44ac27e8d8f9d7631246d1871721ed4c866d18e92a7233c4465a8ea926e23b9c3278cb3195a317c62e8ded24fa4e429c0cc21183e3c6c6bd8f158c8e0c6c7394ebf81da317c62e8c21183e3ef43158ebd1af6191c98553739e2232cc6568cb51d524cf49b88ee724924944797937d20222bfc6108c1f26e63c446598cad196a3aa499e93711dce49249288f2f1bf62a9480883c323454dce68c91a926de3aac73b86411db23b846fd8ad523453f16337841718694e467f990e09f9337dc3378dfea6fb3c4465a8ea9267a4dc47739251202232cc656937d1f922a949c892491f8a4e447e48c0526fa4dcc6318c6118ba1c0c64b8e9f1b923afc78a88829f8b3cbc1e191a29d3f3c446598cad196a3aa499e93711dce49246b890111d3e378c9584e9f9e22325c3818c51196632b465a8ea9267a4dc477392491ae230147b290e320222bfc74f8e051f8a31446b88ea9267a3d94871901115fe38141968e7927024ac4579831d0c8239dc77b88cd04ea39a27e2ce5b190a4ac443b831d15e6190473b8ef71f3e360413a8e690f0e38b4009911d17d641746de8c5326f63cea9c8cf111f923014754933d1eca438c65a93711dce318462e8c1d182e37ac6d7939108e231443818c971f8a325c3818c5108e2301460e8c1712b213dc09a8ebd1cde42648678beb19da4c8415e88b91fd13f167e28d8b1b22363c8e891f911724aac09787851fd24e3c99053919f922a949b993911b464e0a9c8d3911c3631846d78c5d1f8a363c6c88ebf1f922a94754933d1eca438c9b99383180a312446689cf21ea38b438d8ef2a7233c4465a8ea9267a4dc49288f2f1b5e3d948718cb3195a1e9c2d68517272231346248c7d1a2a4e1c6de9376a7233aa499e8fc9154a3d94871937315fe4e444e793851cee190457984851c394e463c38fc9154a4dcc72a9382a71f345c5f5538d9d522bfc7028de309fa04ec57986411cee4e2e77b8c491ca94e267888c39196a3aa499e93711dce2bfc59f8cb3195a307460b91ad1d5639dc3208af302763d8477d4beb9fca2fac68d4c7d9a3e31f47bd538798be31741a48fbca70b38148a98ef6a40330e4808890b183a305c2b992011d7646b29c1cea915fe4e0c3208af3090a30e460e8c171d7646b29c1ce051cee454c77b4fc999d2308460f8c1d182e346492291a8a64311c46288703192e4c847e45381a02235c443b92b0a6ff071c958537d9d5237ec99e51539d522bfc60e8c17090a2bcc8a9537ba02229e46598cad16da4bc29bccc6318ba301444153779e2232d4754933d26e23b9c60e8c171c3a4dd48ea8eab23594dd68088a79196632b46b292869c3b30e460e8c171d7646b29b9c53718c231746108c1f26e6191c1718e1ca6e735ec4ac82e31d7d4dc65c78dfaa6df381c60e8c17249540467438f11196e32d46598cad1a0a404477351a3973e35c48d1536d9e2232d45c79251196632b46f186730fde49247978d71173e44aa70ed33d1eca3aa470e831b21c5498e4a492629c3b318462e8e1d1d7d4dae5b5831d25cd4da66d0872319a92bd664a8ffa9e9342c47338f491d7d2f967c98be4a2f7381c9af8e9d21d94896912921ca2fb3c1c787864ea3ff43846378f56a31f33a48d592c119b63ccc8c753678456395c72886411a324d9c8d48f33258946365c7918d26b24cf2788c40b1e2231b474391ff267a438c7b24f119d0e47fc99e8f111ec934b655f8ce9987233a2743ce871d06403c6968f2b15fe45ec8be4af195e22bac5528af521e54d9e57e8e771d552bfe5c88aff1bf64cf29b2ce571ca24c6a9b1ccdf0b5943c687880c8a6c3433c06e4f4f8636154496a81a71e9d46fe5c791bea18f360c64d90c6a2cb2bdc5958b3122ca456a9afcf671c8a39dc79d8eab15fa3b629aecfb5132e39ca9add0e126b2193c7ab84fd18da33629accf5f21c24d5e6328f56a55f388495752bf8a124afa669cce11bda3cf46a08fbf19a63cba92dcba924b54d565d48bc5227535062bb92cd1da6329c6a053539806369489a8ad92262014482e53519da635cc6fb92cd0912495a9a7cd7724ad355e2f68a051bda355c8fc534d980a143c1a48fe4a697) (ReplayFast.packedGroup 6 0x485a9bcc8690ce63a82727cc21183e2bc47278be5066238229b7d0031c11363e7b282a121c54db64108ceca1e343c47558c1d182e46b29c7c95f1bf5382e0dc8cd4a71304ec6fd50f19d524cf46fd8f111d522bfc73b86411db243c49c48ee1196a4cf49b892511c163cbc9c78ddb1dce3d9480882d50c9e32cc6568b9f1af2438c6308af315aa468c895936d249213f428c90e11b1e4b945524d8f9872308460f90591a321e1c8d48d8f26dd31866bc8b9f11fe3a7e09d912aa1e33c4465a8ea9267a4dc49288e0b1e5e2bfc73b86411db23b9c808890b0c9e32cc6568dd30e7a0d2429b8ce321c22bcc93e8dfb02763974031937f1bfe35d46fb53899e2232d4754933d26e249447058f2f15fe39dc320938f1dce40443278cb3195a308460f938921e23c449c48cb51d524cf49b892511c163cbc9c78ddb1dce40441da890b0c9e32cc6568c21183e49f474f8f11196a3aa499e937124a2382c7978cad19663b9c93e938915fe39dc3208ed91da24e3c6ed8c6118ba185c4d78daf15e63bb42b993791cce3f346c58dfb1e22307c7548c21216e38b46568cb3196a4cf49b88ee724fa32dc5cb8b9f2172480462489cf1ca94de6808890b01e63aa43278c6318be0324149937919363a6c0e3813b1cba33cc6f28dcb04ce37446714e9fa4923a7c85b80c926f2326c3338e7d1d3637dc4af92a51bfd43c68708797081e492457990f105564274552937d1bf543c68088ea90c9e4de464d8e9b038e468a7e4c74d1f914df63bc91a29d3f3c4465a8ea9267a4dc49288e0b1e5e40445528e9f0786468a74fcea91bf64cf29c4cf11196a3aa499e937124a2382c797938f1dce40443278cb3195a372403f81771d36468c924879727124382705cce9183e30847058d192352307460b92449c171c0c61c933d1d52193c70590e1154a314457f8e770c823b649c78ddb1eca404416a8c1d182e301464b8e9f26fa43c474d90e325ca3b8430b8af3090a46b475d8d8104ea368c72a88cd1ee23d04716812f223a3fa4629901ca5cb0f0c69f85151af23d2a878cf1118724cf47b28ea915fe39dc3208ed90c9e382c8708e9f26fa325c6028aa518a24e3c6ed8cb526e23b9c8088a0505aa32cc6568c1d182e360c6d690f10d5201fc5798ee108c234fc28a84851b6e481c6fb8dff179e36f471b91c322be3aec62992e523a943c687893789d3f3c445528cb51d524cf49b88ee71eca404416a8cb3195a49249328ee11d3e31948714e9f9e2232cc6568cb51d524cf49b88ee72492325c5528f652022193c74d8d7107864ac48718e9f1bc60b8c323831b26f239d4758537d9d524df2705ce0b192e30145528c511d524e3c99e8f65202229e49bd88b90a321e5c9578dbd037247545b692411a6e36749498c9718a23afc2c08ced1b6e49ac8a952938c1a4df4676537b9e22325c6028c511d522bfc73b86411db24e3c65a933d26e23b9c8088a79196632b4924937b17d62b6475e8e2b0c564de49498dc91bda2a4c8ea8d671e0637fc6fb925b1dc237ec2078e9e9c1730e460e8c171df646b29bec47121c54abe62f8c5d255e2faa9bdcdbd03724dec8ea538fa71e1c0c788938f26fa32d4754933d26e23b9c7b290111c1632cc6568dfb21c62e9c9b98de30fde11c470e9248a6e73c4499e8ea90c9e4dcc8708f6521c637ec9c78c5126fa32d49b88ee718c2317c60e8c1720aa320c64080e1180a325c75c93811e2a04bc04f8ced1f6e3e5455286471ce612547108beb1b7a3fa480882d51c16403c6598cad23f2499479c8f551dda1d246ab4f959842307c82c833b1b6e39ca75cd38f192e2e5c9be8c21183e3ae49be8b97271e325c75f860d1c162a947ca8c0518a22b645f585f1192e307460b8ced06ce3fa275cd0b71d7203241ab919ca0ab3aa499e8dfb271e415499e8ea91eca438c9c78c511e2a325c72d5055992e2e5c9c78c5126fa396c30690551c5636a49bc4e1d9ae244ac9bf938795aa4e1a7cacf951d3d3afe82a8e2b233b36a49bc4f159842307c78a53739d524cf47b290e3271e31446108c1f26e61fbc8ce8c97271d46768ce8f1118be3174754933d1eca438c9b9938f0fde4e043158ff31bda027c6288ebf037236f46fd8cb3195a32d49b88ee71c3a49246b88ba726fa40441da8e0b201e31846418c8519023edc702831d1ad244ac77c8fcf15aa1b547768f389c0b3c4461c8c05271e314465a8ea9267a4dc47738e05196e308460f8d1523aa4dec77d930d1de934569c78c511c0a32dc65a8c21183e3aac9868ef6a33b396c78ac32d12e242747a38f14a61b4dbc38b8e6915e2393c9868d18a6e73aa499e8dfb271e31447b290e31c3a4df47058c21183e4dcc7888ba7196a3aa499e93711dce404457f8cb3195a317c62e8ed915e63b844f9919d1bc621dc68a9248a6e7190473b8eab26de2bc47278d191c123e5474f4e1d98be31742388d1591723fcc31582531cde3b6c7fb8c811d414e1e7708f1ca4cb34fc0078d73126a49929c7cea9267a4e3c6fd51539872307460b91531d7646b279ac6471e694e3e7888cb51d524cf49b892511e5e4df47738aff0c9e382c9c793871ba60d2439e90e11a2a3c446568cb3196a3b9c93e90111216382c807813b1cba4dfc6bc8d751eaa37dc0318dfe9a2b3c745798ce30c8239dc68a53879d522bfc60e8c17270e))) (q (ReplayFast.packedGroup 6 0x36dc6138dbd18ae31c462a8c6b180a44d470b80131e8e42d4758851f1fbd33a669a841d1da23b5c6388c6b19d231c46359197027648446984ce99a4e3c7411586411cee49dc77b4aff984e2bfc685517d9ade2ea40129048a51725c47378edb0c564a2c75051d19b5632548e8524f98e231ac18e92109e0f32d49b8824ea1e343c45c78f0723b63d5c636924f22f9334e878917c9e23334c7884eb7a1e23ada97dd0f125f546ae67491aa9d0f3b2c7434d2d9a5a4ae26fcd0f11e0e37e432791db16d2322c7878ce123ba3ba40e391e11aea44ac09d8c9719b13bae8788b3305e63baa922cce92489372e87886f51dd647b48704c39a1e23ba2797cf2f1e2145668ac8f10a0d334b48344c23a1e2308a80cd0f1203133c66748cf09d7730e475d4cb9a1e232e2812d0f1204940a68789028a04f43c48135095a1e24252831d0f120c5406e878901aa1d334b4874505ba1e2416a656d0f11e0d43ae69690ea9deb30e477a4efb98723bea773cee71e213bc68788ef0a00343c48004d35a1e234d2659d0f10ad14dc66858b29165e456a65acd0b16562cc48ad519798ea465c2368cd895ff09e4179915aa4572e8c91553379e22338499b8d04a32b3c4477391f91e5e34747624be797ce063404e9194983b342c90a9066982f2e8c61a520b976a2ee48b74b2196422c8c81e4d319872342c7038ed71dee3aec698920b22f14aa656a92a8a1e333a48788d0b182e307492250f1a1e2190473b8eab183a305c8d64ea98d52337a878cce9183a305c8788ea9248a2f928fdcdb523f54b666d18dad25b13aa67888ea915fe3b6465a933d26e23b9c3278cb3195a372c95290e12366494493e921727122bcc7888c39267a3aa432790e10e8232b46598cb526e23b9c93e8eab1c9e40444858a790f622c64987938f188e3bec8ea8555221a19b45e8538f9e223aa499e8f6526e2193c8708cad196632d4773927d242e4044485930f21c6379458c938f2492378c7278c5d0e823b4450287b1167e318c62f8c21183e36dc87b8787076641647128aa5063623345748aeb1f62424c2748eed1b7233a499e8ea90c9e438460e8c17108e33c46864db997a236e47b58ce325ee24840318b391e461bb4823525199d24cf4754864f254a438460e8c1724a21f1c4238cf11a1949467888cb51d524cf49b892511e5e393c6e58eab0c9e4a9487091b316ea37b462e928705264a5c6c78c4b15fe3b6480887b118c6317c6108c1f1632270c92f920117a2338c5798db91b6e01cc7f690f7027241643c34c5da02229e46ad8d9f23aa1554887529798723bec6e54b759e22393c62591b3267a3aa432792a521c2372c7558cb526e23b9c8088a7915fe32cc6568b7523aa330c2aa910f1ab64a1c4b8929696eb3aa47278c4b15fe367c943897124024a845794b0f992e3fd294bd20125422bca8d9cc391b962dbc77d52a59e22372c7558e4f196a3aa499e937124a24a948d98b6716fa2de479791d51b1e325c44e8d9f19da4a1c4b851b39e2230e467491b31b963aa465a933d26e2494480887b11842307c60e8c17252e3cbc58790b7154a2c540cd8bd1160234345ba8cf0961f3c447548aff161e2bcc1298cb5267a4dc492892971e5e4a947738cb3195a317c62e819b13123fcc28c9249271e3c4465a8ea9267a4dc47738cb3195a317c62e8f991f92492428c8fcd1fe52c3e7888ce9196a3aa499e937124a24a5c79791b320221ec460e8c1706f62c643758bd1154a49145878b0721e53f266598cad1f914a5e78892a52366372c7558e4f196a3aa499e93711dce404453c8aff196632b494b8ea91c9e312c9528aff1b3e4a1c4b8920125422bca94bd1d525e2368c9438253252e317c62e8a730a323fca94bd20115e54cce64b9332a4033aa499e8e4f1b1e312c6108c1f0dd62a946db905924014a1e754933d1c9e363c6258c21183e38b472a90b6a4031e1c87b52a59e2246cc6e58eab196a3aa499e93711dce404453c8cb3195a4a9454988b924024752952cc391b963bec7888cb51d524cf49b892511e5e2df46f691b31b963aac7739011121629e46598cad254a4e3c924872323aa4a1c88681251bfe37dc5d08b1903364a5c4ab8fa8a54b3c4465a8ea9267a4dc49288f2f16fa37b40cd8f98a36733a47888dcb1d56393c65a8ea9267a4dc47739251196632b46108c1f183a305c6de91b319d236f46e58eab18be317460e8c17254a32dc64b8fbd19d23aa499e8e4f1b1e312c60e8c171cde33b454991689f7b18ac7f88a9322d132de78892a51d522bfc65a933d26e23b9c9289011196632b462f8c5d1e5e36dc3758b0515e632dc7de85191bf649228d9caa51c1241648d4877523664754623936924ba49246f68a931e5e2df49c7819b1f3340444858ba31cd545a68ea84c9088a45a265bcf11196a3aa499e93711dce40446598cad196e14649248dfba34637ea65bcc1f184218ac6bd8f1b0f4e393c65b8cb51f323ca483052a59d522bfc4c486eb15e5372e60e8c172359393e61c8e4f1d76307460b91aca50b2e84942520196f24bc285ccd71063a0f0c8954e4fa1e233a460e8c17248a393a973cb6b25cd4d8e9b18f7aa60f4c1c3c24fcd9e223aa465a933d26e23b9c808890b0c9e32cc6568dd31f9a4cf47b28ea918ca438a7e6ce9b173e39ac93e898921c1485e808890b0e82) (q (ReplayFast.packedGroup 6 0x43aa8e6cc7718ea3c3c78c91cd16f62e8c78b890b24c64bcc63b8c751e1e3c648e68b7b1ad62e8c78b890b14f2105c6ff8d031aaa496463b8c751e1e3c648e68f17082e37fc681925b18e23d5c485926316f62e8c69a841d1da2309c6de8c6b251a39dc8fe8f8f25123a6c3208ec5241e2e6c1159049201e3c746ee8e431e722ab428c896d1f41496675592b89aab39ac49781ff2092353c6aa910b12ae40e2979cfa9261e30d40ff87e11bc64bcc78b8a7918ea3c3c6938d35083a3b4463b8ca71a0649648248d4f1aba35bc8858ec507ca368c95c8eab251a39dc69b920f0c8204b47ea822b1f4e403c78e90cf1c863ce428c89831e554bce6ff92f31766359c70192b91d8a36ac755928d241e3f5473190692439424677d92b89e5725b48fb532f9a8a4cba693cd271e563b24848921d1a6249e45f48be304720cc47838eab253245d48024f2b9a4e49e4795926f1a4e48fc873920ea4df4244698926f1f8e48747418eab201e3a4411c8f06a47f48fc65e8f17121631d47878d271dae31dc95f8ded1a024a446928cd9244a2e8c8f5921aa57f4afc70f8cbd1e2e34d420e8c7118d633a473b86410456403c910840f1e724aa47ab8e9aa443387c6939220a57f3aec60e521b833639aa910d279184e36f463b8c751312488490d84c30c564afc8124ce99a4e3aac877900919d2487285acc271b7a31dc63a85311f823efc28484c3204d387e70f8d271a6a10747688ed71e3a08ac32092251cee3aac6748ef6997b387c6938d35083a3b4476b8cbd216a32f46938ed7182e403c1158641244a39dc7558ef706623c1a85acf1d045619049128e771d563bdc1988f06982f3cac6938c771d063bc491f8c17216a39dc692920f233248b475d8f67249e49dc8ca4c179e563a0c778923f1bc631d47878d2718ee307475d924f24ee3b1466c8c1724f2309c6de8c7718ae31d462a8a730a323d8c906888f0c561d0c3c28fc11d42181c28490951ed236ac6ce8f7a982f439c9074d25a47e31d47878d2718ee34049488f6719b2349460b8ebaa16b48fc63a8f0f1a4e3b5c63b8eab1dee466493b920f25223362916d2791822309c5f48e3317c6155413c922c997b32f475d8c1c997b349c5f48e3317c608e48349002a45b43a48014e1f9a4e2fa47198be31c3e30743418eba9c3f41a48014c1d9a1643bc8334d25a4f230446138d0b21de46e48048445243947f663b923f18ea3b247878f19239a48aa674c23906623c1a8ccd2791822309c68590ef237240248cc50e7a4f230446138d0b21d641a48ccc7c72439349e63b8d27247e31d47648f0f1e3246643818cd90692483c873853719d21cf478b890b1ba634d420e8ed718e231ac5d18e6b16ee3bdc73b8641045647f47ab8e9a9a4f46646938d311b9a3492693c5371a4d46666859199230e3bc4741900f0456190460e52b99a1643bc8334e4799e2391a8cccd0b233231d476492b919b2305c75d90ef20cd305e764923f18ee31d47878f19239a2dec78b890b18e231ac6b29277182e340c5d08e6b1eae07fc74d8d75209149de6388c6b24ed305e5bd8f1714f24734885890b1bfe2f6c60b52b998ea3b247878f17247e36dc6138dbd18ee4ae49489247241e3b146028e3715b238ac70f8cbd24594ae68cc92b91aca3b2478b8a7918ea3c3c91f8db718ee42d465c8aff247e31d47648f0f18ee32e45d98e031b56398a57fd20f22da2bfc7818efaa16b4ae46288c77247e31d47648f0f1e323c5c8cc8db7184e36f46388c6b1d8a493c6028c971c6e2b6400981f11c5642d47618e1f19da377477e8e171bb645f45b98d65076a29e40d2910b17ae38ea8becdff22fa340a65ccb731aca2d4c63b923f18ea3b247878f191e2e35ac6ff8d031bfa378c65c8bc7178a2c8265ccc27247e3b2463b8c751e1e3c646ff8d031e2e36f46388c6b180a38dc56c8e2b1c3e37745d490491aea3d5c74d4b2196422c365888b0d20712c867648f1716a62c840b58d2118e231ac1278b0522563d5c74d4dfd984e36f4913cc51192e489a95ccd0b1d7643bc83351999b6e3b5c8cc92b9233236dc6858c7718ea37f46db8cb89bfb37f47b3923f1d923c3c73b92c51d563cec8778cb526e208ac8cb92cb1d563b5c7658f9ea5973b148048c511a6a10747688c271b7a2fa45f18c971c6e07c47618ced07be4b2c78e52b99dee32e48ea519798ea3b247878f17247e309c6de8c772522483c9238ec51cfa380c6028e37197a2b64715923ca48f3c6442887cf248d3b2e5b58ec91e2e05ac6388c6b1ad2493c6908f571e0e3a6c85ccba7217132e66298c51184e36f463b8c75180a325c71b8e8903e236247118cd51e42063465c51999a1631dc63a91991dae3b2c6db8d35083a3b446138dbd1a16465c95c8c051fbe346c0f88e231a4a477463a8ec91e1e48fc5bb8c271b7a31dc242851124563c1c6f68efb19aa339490c51dd9e3a08ac3208e771d5643bc83352b9a32e34d420e8ed11a162fa45f18f671cee3aac96290ef196a4dc479d9009259608ac7ef8f1c9d973bdc8ea8c4d18ea34c47648f0f1dae3bdc7668db7184e36f463b8ef5180a33949448d1b1d8a483c0f88e2326d146667978cd923323b248a18eab21de419a692d0911a4e12142888d251e0e3bc47558e83201e08ac3208e76a32f342c6268f671cee3aac87790669fbf) (ReplayFast.packedGroup 6 0x2ba46b28b7302d6456486d923905e609e48164dfd9a1605ac6708aed22b247247598cdd1962334c20e8ed11db2190473b8eab21de48a42bb8df7090a2bac5748d6516e62d4c86d8f3102ce35ac6888dfd1aea3c3c91e8bc9259a11c458d8d0b02d647246708eb319ba32c47878aed22b2334c20e8ed11db2190473b8eab21de12147988895167a0cc499191ad1a5a419c6de92db1e3a2f9432392ec963740b469d8b1b20f240dc89489d9192e498291ecd75174a2bac5748d6516e63cc444a816b22b2436c885904f12861a148164dfda1522bb482052619a1605ac67091591962334c20e8ed115da261c83d8dbd0e6e392c8338f33201e3c7428c8a73251633b47fc8c511bca204c1c2926117c93ace7598ee6a453329c6548cdd1dcd472699e8d6516e63cc444a816b22b233842bb898717662ee47668eef1e06121461392c3239210747978eb31dce37dc7698cab22aa48a48704eb398e631bc78752299a1605ac5768ed11b7a392c7998f1d0a3229cc2618f10a5db0c6c60387ef192e05a46288d1b25da004c1af9228a1671fbc2a888cd18964a84715ce3f1cd1344e5db8e7d19c2334a5c6cb87171a1562843d0f121cb2edc5dd9242a45732540c68c31989e33b25f1c78500160d046d08c4f19aa44147d38c2f10d244028dfcb89170e3e2293cd27918da31bc6ea91bf171e3b148b88cd2a1c7202469e8f4a98033bd477b8ecd23a938be1718e2e9bab4cf46378c6d18ca3a6c61c8e0122a93cde1bb80e11ff145367508f7b09d2362c96f519191be1aa47534e47965a2ccc7234d0797ca46a419882391a0d3e166858e771d56492c5788f9317ca0cc411c8f84a49b2ccc926533985c615bc99c4b4f90062cec5a74e659b8e379c73252dd976a2edc96e4f4f919a311c7a7515f9b06457a7a8cf51176e46427adcdbb1bce3d6a67ecb711bce33f2959cd71038e4aca620cb6d18813f2e67a8fcaa19b2cdc866514997624522899cb5522652c8e591914ca2532ec4894513f964644fa5c1cb831e6d303e6078d0b1ba9351e6068d469b9f323c6008dce970b2e2c5d78b8499b349e466c90e29e1f49e478790e298eb336432751559e1e193a713cde11c4d4a2e17d928aa3a31f3c8e852719bc249c293acc4f24e93db66248f6ca44f1c0c91351618692458279ac5371e6940566249014a26b301489a529f96e24a7a705cc4d1c15497e58c925ea543312c950519f9752467a8cdcba12335475e5b691d6a69f12249a74be797ce1d9292ecc4724b94b5662392d49c331f3c70c5289a51245528b5cdc722d54576623915ca5134a2457851a79f26469a96dcf9325b531c64288a5d0bde3fe47388ea0a1d31b6c9bf4e3da01238f487452118f8e40c2925d24b1c0d4d5e6569357187131a699e8c6918de484263bd33d18ce31b490851db995a193c8ed8f571c0631b47874f17a67a15dc78b8df70c9e3b9c6348e9a984f15dc8ac8f6e9a4f3e6c95d8e771ded3e6e5938e771dee3e6a93ccf65267b342c99e4c1d9b6e43da766cd67034a3c0a875d0eb20cd4a268338b29165e43ae8758e3d982233c2685cd0b1c7a369c6d28d8725123b3464b8c1d24f230146938c49184e36f463b8c7118ea2f8c618922b1b6e38dc8728f710efa2b6400981f11c42421c6898e2b21663b0c7598a250a1237f491e8ffb216a082c2e58cc71ffa17fc62b8c5b0fa61dac6ec4e3da5123b3464b8c1d24f230146938c491b02309c6de8c7718ae31d462d8d0b182230c49158e3d213e3a2481382ab0fa61dac1968d1b1fca2894284923d0e2e30cc7fd8ced216a172c663820b1bb337647fe522b9d0e48aa685cecd24f2309c6de8d0b248a2d4495c8eab22323a1c1798cf120cd2d4694491d51d562d42922d2451a154a269448ecd1a4e49e46248c271b7a2c5c740925ca5134a246938d9f18a63b3464b8c1d24f230146248d81184e36f49678c531d9a325c93c8c051a4e31246c08e88a59f4b3c7f24ecd9d9a3aac87790671a15481e2449206983b49e43818ecd1d562d4293cd2791d56307293cd27921ce3a1e6388e86a4f33b3464b8d27189649e46c08c271b7a31c444e8be923aa314c549925d0016388c73790c52556260c7fd84031fe2474c0a390fc97d3309c5f48e3317c6483c22290692005483e93c8c1121d6342a743ce87241e4a32766cecd1a6a31dc63a8cd91e5e3b248a14d359a6a3b347558c1c9a6b34d420e8ed121223b2474b929b22f245dc7558ef11d06403c11586411ced4a6e8488ec91d2e342c60e8eab253643aa915ceab257145065aa9140a5070c1c7c452cfa55630dc9674e97a1223b246088d0b16a23aac74b8cf120cd4a269228d0a96a32d446854c319a16309c83390eb21de09e46184ce59ace442a848cc751e1e349c6c08c271b7a31dc8488c1d1d563bec94691d519ca4a246298c471a024974762800b0eea0e9471189832506349c6138dbd2122307475591d5188e3bec946928918ee31d47878d0124ba388c4c18e770c8208ac8078f0d19ca3b145b88d35083a3b444d18c9d00a23fc47df902712da14647218f1d129248aa941d2ab180a100c0c2927924fe3fc42848d12a45748ac5d18c7718ea3c3c78c8f171216379c9418cfd18d637fc5e28d0298d731c4635937f24214a0e6388c6b25054a26944920ea12342448e68c271a1636ec22292791822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f942408cc696bf325475590ef20ca34345af90ed05de480c77b927f1ba6312c9755239a67a342c0b5857719c249847598ee31e6222547668ed318863cf47978bc31a0a325458d9155130e456496190e11bda2db4669841d1da237f476c86411cee3aac8778b69167648e4685933d165205ac2bb8ce124c23acc7718f31112a3b347698c431e7a3cbc7408b1b22aa261c8ac92c321c2334c20e8ed11bfa3b643208e771d5643bc5b48dbd088a42d486d8c1b1832419c8e78be523523bdc62488211a32472c98852399dde356c91c9067235a3ec498d52399a1605ac7408ce122b22c6c669841d1da237f476c86411cee3aac86d8c1b183242a675590ef20ce41945f291a921da31444108d191dee3dfe7bf8e54a6234c4472a4c4382d615dc67092611d663b8c79888951d9a3b4c0928b6d01223c0c8eb910d1ab6310c685933d16da3b8c0928f31112a44346de8f031ab605ac67092611d662f0c68285771d9a3b4c6d591591636334c20e8ed11bfa3b643208e7716d2455404890a9165e2c9c1798b4d099243841419239082e414c6f493431bc630d45cf9040a4733ff47974c439886378c7408f2f082e2e8c61a4c439a164cf40b58ce124c23acc7718bc31a0a2c6c8aa8c5704f243841418445165236f46d5915919a610747688dfd1db2190473b8eab21de2da486d8c1b1832419c8e78be523523a7477b8c491a3239848e58e5509c206743c38f411c5a3db43c2801318863dec98586d1226d436e59d91aca6873e9c3c28f4127173aac877906720ca34345f290ed27164b6a7fecd0b050633848ac8b1b19a610747688dfd1db2190473b8e81198d3b8e685816b19c249848ac8b1b19a610747688dfd1db2190473b8eab16d23acc7988895130e33747718ffd2686436c5e4923902d633849309159130e3b8c86d8b171a164cf47fe8f31112a05ac670926122b2261c77190db1792475c5b48b1b19a610747688dfd1db2190473b8eab21de45545938943247638e426490e120ce41946868be521da4b6c74e8ef71cc209d40ce9160962f1a1462b52399e5e21447409239267a05ac7408b1b19c245540698b1721c148e68e48c57247636f42648cc6a1b73ff45b6816b19c249848ac89871dc63acc798889521b648e462b894318b64a04685923918ae05ac670926122b22c6c669841d1da237f476c86411cee3aac8e48b6926863acc66e88511d022d646de84c9198d2d6699e8d0b02d64d0c7408ce124c23acc66e88511e6222548ac89871dc63ff45b6923918ae250c62d8b691636334c20e8ed11bfa3b643208e77216a3aac877915502ce41c4994923b22124b0c6a690e120ce41949448d0d1a5a43b496d900f1d3a3bdc7308c4b1caa04b47a087851f4e3a846d78ddb0a322d646ec52819e5e3cf45d0904c998f3aac877906720ca34345f290ed25b63bdc8e592269bb33d2c79c4b5f9d5643bc58e9288a4734cf49a18ffd16da05ac670926122b2261c7718eb319ba2da458d91551e62436c91c933d02d633849308b1b26863acc66e915504f2438417d8b5f1bb23cf47978f0f08e229746638d0b02d633849a18b1b088a2cec5b4915919a610747688dfd1db2190473b90b51d5643bc196860d1cf2419c8d691cf17ca47d477b8c511ca9331e64b8c32a47348e40b58ce124c23acc798889521523cf45d08cc7250148e67978e81162e438491892391a9e35348268b63206d3a0658d8ce108e23c3a58bcd0b167605ac67091591636334c20e8ed11bfa3b643208e77192e4ae47875119a0ce2f9298fd31f21d94ae668582fb216a3aac52e8c33065a183473c9065235a43b48fa8b519dee49166258e549d0f43b48324c33913a3fe26eccf31112a05ac670926122b2261c7718ffd16da316c854925698b7353c5e2910a96bf05ac6709261168245646fe8ffd130e3b8c8548d6b0e6e0dc41f2913f16be35d48204b5fa1522d7c0b353439ffa2db40b58ce124c245644c38ee31d663cc444a85772152059c6b58d411da6475c6b38d6f268644fc8858b4b18ae2d045a28b5fa0f22d7c8284c579a1605ac67091591636334c20e8ed11bfa3b643208e771d5648f44c391c921013d267a38f4909f63d8a7fecd0b02d633848ac8b1b19a610747688dfd1db2190473b90651f3e43b2663cd4f20a142d66d18f11a0ca3bdc87651c9965e47228c8c47118e12da6685816b163633848ac8cd3083a3b445b48aa51bfa3b643208e771d56464496d931b23594646685816b19c2456458d8cd3083a3b446fe8ed90c8239dc75590ef20cd3c5e58d8ce118ca3c3a6fed33d163633845c891f2a47b342c67091591636334c20e8ed122ca3e4a98dcc1b18324c6a58dcce124c23acc6558cb11a0947268ad8af096d305ac670926116d24cf48e4816b19c23acc66e8cb122aa2c6c870923d1bfa3cba5b4d33d1a1612145758ae91aca2dcc5a9816b19c23cc444a915921b6261c6b59127163a40ec5b48ba9174e2e8c78b8ee3184e3cbc6558ca91dde10748aa8ee71b7a3b4474d8db123224cf46858d6516e63cc444a8eef1b7a05ac26f82f3221643846a0889d09863c4428c8f1d1a5946468168279088a43846db8d110986448488f8e21232238dc78e92f917c9498699e8b8f25db31dc8f9d15523e63c3a91ec16b239248a42bb8ce11d6637dc57690a91e7a48f48204b1b95d6) (ReplayFast.packedGroup 6 0x342c7c850619a164182864cd0b219131e66858c78a02f342c80b4e9b9d364cf26bdcd0b1af52bce6858af2a0b3342c82c4f339a163cca747cd0b1d1d3cc65d18ce124c248a458d8eb30aee3cc47698b1701223fc478792e11a1636dc6d58dfd17d210747688ed90c8239dc75590ef1a4a2a942428331160a392c833914f1e663cec5f28d79201e3c746988f390a6e1acc30b8d471bad2c5e99e8d0b1b5633849309229082e2e8c5f4841d1da22c6c8aa8eb31bfa15dc74a8c351ba6199c0cd87e11bda3cf487084c31a8e1dd43d39225162e3efc28c8f1d1d1e368470552259a1637f45f4841d1da23b643208e771d5643bc8338be49aab3a7462b8d549a4b342c6fe8be9083a3b4476c86411cee3aac87792cfa59e4962798cd0b082e2e8c6fe8be9083a3b4476c86411cee3aac8779009247a19bc61a8a1f01223cc46908ff11ae244ec5828aa51bb23f2a6a3cc9d226d4a766709261253a3aca82fcd4720bd4afe3398f0e9daf2c6c67087ef1e1d3ca624a89891636338428c8f291e1d3eb667092611d663cf46b38fa122163eb461a4cbd912a43646b38fcf1ae23fc2748cd0b1bfa2fa420e8ed11db2190473b84851ded4b8609292e09f8f342c6fe8be9083a3b4476c86411abe4c7e98f9064994732743548ca2a0f341e477c8a4f227d4d166709261268a3aca91fc8771fe149be410850f26154a6e94d8fcea00b0a0c93f4e7b8a3239ea8bac6db1fe139666c18e58a5330c747f84f07a67a2c6c670915524c23acc2bb8db11b563a6c18e8ed29a6333849308eb30d8219446824ea9993636b4754521d963633844e78f0e9cb31dd472c8e639812303482f50239cf2408a803cc9b1b6a401a7d0c95f1fe13e3e27e8ff0a3fb342c6fe8be9083a3b4476c86411cee3aac8779009247a0cc411c8fcaa4b3342c6fe8be9083a3b4476c86411cee3aac87791ad20ce315a970cb9f1cc92e965d28d751aca33849308eb31e7a13f497051439a16450a6aad0ed235e381c96d52f39a1637f45f4841d1da23b643208e771d5613248e6c445262142766858ec91bfa2fa420e8ed11db2190473b8eab17ca38048568c152139340e58d8ce1034e3c3a635c2a11e1d3a0e6858dfd17d210747688ed90c8239dc75590ef201248f430886eb1f953bc660d90031a3145e6179923aa53735c47f853199a16395c728936525f24c6274bce6b173e3fc2848c13b1fe1450e60a8c1321393b266858c1b183242729a2c7cf268934d66f38ce124c23acc04e9336a51b1f1c4238f24a41f30147448bea97d32c6c5f44e339a7609e491751d398de31cc66c5357a3e64d5a976d2ed267947ce99e8c77176e47ca7f8d33d18ee338478b91551d353b766858bbd171e39dc9ab8edc97d333848ac8cd2a57743b48324f9b9dee43b47038f9b25b64aea8d2c1471f814a26877906720ca4a2498d91a4a1cf3434967d06725b537665948b2f26212d6668582ef1b2a3efc32391df0c554a066858ebb15fa32ac62dd1d91a4e334c76ecedd0c812c4631587a71d7a2c426cacc0305de389c7df8d950c561e9c89b8ebd187e346a58bc1b90a1e12048158e9d1782475475591d9162e3b447b7841c9dcf1d949308ee6962f342c9af4b119a1647d432384e11fce30f498552c39bda32a46538cab0ce61d4478792131e3237fc2be92c3232540ae2878481235d4b0e6858dab195232ac64e84c32192447a8c9d19326792d8e5db8b691871484e909933c9c03492c5f24bb78eca2edc5dd8e01195232bc9214b698eca3d5c6568e01195232bc84352399e5e31d47008caca15b30646098eb59d6a492a9b2cd0b1bfa3ccc9629364a24f2ee45e18d5399c234147594b659a16227464b8cab195226ac261911f1cde4324613cced18f62bd2852d10d1a162f6c26f8bb31ad6429453c83430a5e338491e8dfd184e4374797841d17463ea476881ff125e3b645b286411a86354c73b90731d5644f2852cbdb09be35ac7778d4b214a449c59590ad2472190473b8b68a24f242c5dd912716c62c744978fa91e5e44f47558e7725861902893d127174640e4586914520562bac77d913ca24f4cf45dd8f2f188631d48938cd90c82319473b8e9b1d564cbc89e8b11228a2bac81550a59a16352c5d98bbb19c248f46fe8c271e5e10745d18ed11db2190473b8eab215a472459c902d205619348a88fa9125e42929a1caeb15d22eec179827920553ff67978c4318e93e6e77b8f9b21da306c60c8e0726314c468ad92db1a123c9c62bcc1b18324c628e2c50f0902471291ccf2f2587449c621cbb9176632ac6398e02a24f4cf46858bbb18ea33646568c65083a3a6c7688b911db144f6552915b26364b6c8e250ad9746353458f90ad227a1adc8939032a15b2c7c5d18d4d1a96429485690350c9a449e0ff8fa8a077449c81d4ee39a1605ac67091591636334c20e8ed11bfa3b643208e771dc62da68328f9f21d93b8e685933d02d633849308eb31dc62f0c68291591636334c20e8ed11bfa3b643208e771d562da48aa8f31112a15dc4c38ecd1da6310c9618f3d21c23cbc91c91c918ae4c446de84c91ff94c4699e8d0b02d633845b4857724c23acc7718f31112a3b3476991591636334c20e8ed11bfa3b643208e772472315c75591c918863cf47978e8122aa261c96190e11bda2f0c68290ef00d2419c6868b5f25d7)) (q (ReplayFast.packedGroup 6 0x306460d8785000e35ec84b819d1c75352e1d592dc9c770fdc7e85115a19e260a5ebc2831bfa2fa420e8ed11db2190473b8eab1d02325486d8c1b183242a28cfcb6d19c249847598577221e44348cf8125245237da85fcce124c2456452a8279217d44465b68ce124c23acc3f090911e7a3a5a96fd0571c364b7a5d9cce10b4a15dc9308eb3176648a46fb8d6f175248fc6978ff0976748fc5d987af21aa3fc25d9cce117663cbc58d915524c23acc8888bd7222a2ecc99b923f247a1afc23089cb1ed238ec6a58d491ad22f545e986e71fe22e9c0e3913b229e0db426d8a470ec233cc7c48b0b1702024c4f5903b1d5e177c7ee5111a1c234445eb911519c22ecc7979127247e49847598b1b113a44447b48d5b15fe313c8cc92a3001639bc9158af518f63c3a57fd23f222a3da46b48bd719c22ecc797912717d210747688d5526be2bfc6875111a24e130c6708bb31e5e227464e8dfd17d210747688ed91bb6135488891991e76392a888cbe9083a33849308eb31bfa3efc29887a71e1a49dc89b8f391b1a403c9518e8e97af44546708bb31e5e449c64e923f1bd62c6c8aa92611d6635046b38ef91ed22f5c6ed86bf1fe23c3c8708ba7038e44ec688889d098614bc888910b1b7a2d9c7df862b1cde309a88acd711fe14a6e1c68c4b19d92ece91f8bb3253648fc3d790d51fe14a6e94d8d4f17661f843378ba3247e38ec7f88bd3038e44ec50f8e5c97671f843378ba3266e2ecc91f8b1b19c2455491e86bf09aa43847f88f0f1ae2071c89d914f0f5e287c54580170a4639ac72e8b5b16ce2dec0318bd317063be42ac8d5b222a2cec9b692591b6e233474590fb253a466495b4e8b9bfa2fa420e8ed11db23cec7455337a47e338499b8f2f17463f1450f90d51fe14cde8938c95266e3fc265ecf3b1c954cde8938ba7266e32f4927923f24194cde6fe8be9083a3b4476c86411cee3aac9448bc31fe2071c6b8923f174e44ec2978ecd1aaa33849308eb3143e3f1499b8f2f16363c3c8938da71bfa2fa420e8ed11db2190473b84851f36311c6cf82a11b6e4cac87b4efda1ea4cae3c383b31cf20cb49954fc596e23f129b6cdfd17d210747688ed90c8239dc6b48ef721da419265ecce124c248a491f8cbd26da3bf491f87af21aa3fc277ecaff1ed235c47f84aff989632546708da71bfa2fa420e8ed11db22c6c6ad8f0f054239543c383b31cf20cb49958d351e76392a995c2a1189636046769141265543565d390d4a6db4db45524cbd9bd633849308eb31d9a350465e4cb99b3e312c64a838d1b6239543c3913706be337a6aacbe9083a3b449af917b1aa93da67e78bcb1dbd4db66fe8be9083a3b4476c86411cee121477b90ed20c9483667092611d662c6c8aa86bf21c2344426a8c95245237f45f4841d1da23b643208e771d5643bc62590652512419c72590ed1e663a748078f39124e49dc3d3860d241a46649af8ecd0a5e43543758e9b17ca0e349b6520d99c249847598b1b22aa1afc8708d111bb63efc41086eb17c931566fe8be9083a3b4476c86411cee3aac83292891d2243b293bcdb3124e44da8cccdfd17d210747688ed90c8239dc7559198a49f37f45f4841d1da23b643208e771d56419494490ed090a3bda916cdfd17d210747688ed90c82366498f51999006221c8d650d59ae2305e0e3913aa53719bc94d52219bfa403c7ac8f3326ca4be498c8e8f1d1a2bac741819d253a367c5f28e0b04ea002c7a0915c9faf1b9c7f88d7122763f3c56a8fd69a6335c41e1913a9e632e8c67092612452105c2bb8eb31cca3b4c3378c35143e37f45f4841d1da23b643208e771d563fc46b8913b07864a22732cce124c248a45d18e651bfa2fa420e8ed11db23cc46988f3b1c953cc67988ce124c248a45d18e6525c237f45f4841d1da23b643208e771d5648847988ce124c248a45d18e65257e36ac67092612452329c6fe8c171b4639347bd9283201e3ccc7254c179bfa2fa420e8ed11db2190473b8ef721da4192910ce1f251233a66d5921d19d23dec7d388551bb637f49108c1719c24984914922115d62e8c6fe8be9083a3b4476c86411cee3aac877900f1e3a3b543f085a519fa024486a8e8319e636dc13390671c862f9439e830b2675305e7478c471caa1e1c7a0800b24ba4414617918f1852351a910cdfd17d210747688ed90c8239dc75590ef259d33a63c28ce923be4962674c7851e8248746fe8be9083a3b4476c8e55188e3cec7254e1f9bfa2fa420e8ed11db2190473b8ef721da4192970cbe9083a3b446d08da326be343a726cda317d210747688ce116361e1400385ad1e823c3484d8b171d92393474e935f188e4b5488291010aea3c3a58bc7851e822c6c67093211e1d4cf63c28f41188e36dc87b528397462fa420e8b1b19c245546ed85190c2e1c9c8708f391daa15f4333929f0a2a042c86e9282a57f2c6c67092be9ccb049473251ffa3fe4cf2981cd0b260545966859164a31f342c8c753679a164d9a9acd35926794d6e9ad933ca2f7342c8bd535f9a164d7a992cd0b26494c166859304a5f3342c97c53139a164c4a969cd0b25a54bfe68592fea30b342c8c252c19a164b02699cd0b1a6534b66858d2ca3eb342c8fa51e79a16479a8efcd0b23bd3d7e7af933ca16f342c85b50e1a1c24cf276ccd0b1db1408668590209f23) (q (ReplayFast.packedGroup 6 0x3c747218f390a32262418d896d23ee3b3c71750a383fe3ea2979caa526ca37648078f1d1f964bcc8518f9b1a062e8c8178b6d19c249848ac8fa11d2e3f147f88bbf1aea41d447a92ea9a07340c7698d492139428e7718ba59aca3e3c69052f3a47a33849308dfd17d210747688ed90c8239dc75590ef20122a946ec8fcb16da3acc58c819b25e6180c5d28ba321452e963d18bd09a932fa420e8ce124c23acc2bb8d5d1b5e36ac79c8df7091241d28e0cbe9083a3b446fe8da3213a3c747ac8f3326324be47218e4517ca0c2c74e8275205631248e08fe2a13b368c5eb85191ef61e140038b171e82427438b8c4921ed3f065eb8dfd17d210747688ed90c8239dc77b8d0f1f3643b47228e071e662f948078f1d0c8e40ac7218519027225b47398ecf1f814bae5d1902f1fe235d489d502f96da3b8c5f4841d1da233849308eb31bfa15dc50f902f25d63cbc5d18f3d222235246f192bf243a30d478e84171e664d947f8922922ce0f0c6fb8d651bea290c5d24d498a5e33849308eb325d63cbc79e91d7143e44448178d4916da2c6c8aa8b49128645e491d84c9263e442c8708d651bfa2fa420e8ed11db2190473b8eab21de439c8328d2d271643b478e8e791e523bda5a4cdfd17d210747688ed90c8239dc7558d4923012f5e67092611d660bec1418d04a5d740bc9a28e811bfa2fa420e8ed11db2190473b8eab1a924bac4a19180a5d74bac6b28dc117ae35242978b6d19c2498458d91551d664424708910b1b7a48c48708b4925fa4c5c98f889d192e37f45f4841d1da23b643208e771d5643bc8ba8c5120ce2f925a4cb1b19c245549308eb3246243846de8dfd17d210747688ed90c8239dc755913d22b63c9498884851d3a2f847228e611e66367478e8a730a32325c8ba8c511a0d40be67092611bfa2fa420e8ed11db2190473b8eab1a9247242978b6d1ad63acc91e91590aee3b4c6a08e111ace3b348eb8943245244f48178df71a862c8c6b78b031ab131565f4841d1da2315298fcdfd17d210747688ed90c82367498f531797d21074768851918ab315478e8d2ca2eb33849308eb323a233b49458d04a5d74bac58d8ce122aa45d498b90e11a922a842978b6d24c237f45f4841d1da23b643208e771d5643bc75990e723024a248328e4b12864bf437590ed1e6638447e38f1d1dee2d7c28c8b171a0a04b475052eb963633848aa9175262e43846fe8be9083a3b4476c86411cee3aac6a491c921de343483392ea9be312045f2531799c249846fe8be9083a3b4476c86411cee3aac6a491c90a5e2db4759923d22b248c48bc910f221a2ce46a78125262d45d66a491751be1384667092611d6615dc7698d4119c945d66fe8be9083a3b4476c86411cee3aac264918097af325c58d8ce122aa14bc62090e124c23acc8eb8d4126520f946fe8be9083a3b4476c86411cee3aac6a491c90c1622bc7718bd725ce27648ba91fd1c222d246758de917963c3c66e8a5d186625c476d8ea11ef234b25ebc52f1abe4ca46a48dfd17d210747688ed90c8239dc7558df125fa46026f8cdfd17d210747688ed90c8239dc6de8eab2392331a6a4c52f1a9237c499484451b7a33849308eb31a823cf47978e811bfa2fa420e8ed11db2190473b8eab21de36dc6f6922720ce2f926f8cce124c23acc6a48d411e7a3cbc7408b1b22aa48c48708b3b16da37f45f4841d1da23b643208e771be233849308eb31a92350479e8f2f1d022c6c8aa923121c237b459d8dfd17d210747688ed90c8239dc75590ef17ae2ca48fe4bd79b6e46b48338be50a1e489a6f8cdf1088a42d45eb8d051e1e325c95c4df199c249847598d411e7a3cbc58d9155246243846f68df11e1e2cec6ad8e8119c249846fe8be9083a3b4476c86411cee3acc92c8c3f18964ae46878d05098639846d5927f10d216b47d352599ab62cec6fe8be9083a3b4476c86411cee3aac7e39259235a41941fb886900ee43b477b90f507663d047c387851b8636147d34df199c249847598d411e7a48c46f586550a5e35ac7778df10d0a2f146709261163e40cc6fe8be9083a3b4476c86411cee3aac94450339a8634ec8199037227e35626a4cb3b143e14bc67092611bfa2fa420e8ed11db2190473b8eab16364554759857723ae42fc870919f1a923c0c9148cdd1bee46b46a48b41168a2ca46b58ce124c23acc2bb92831da635bc92b9149215e35147f84e3ba4ae4524857528396822d146fe8be9083a3b4476c8641239e3a747228e611e664a0c6ce921d201e04b417d8ba91bfa2fa420e8ed11db2190473b8eab1c763e9c7508d5d1b5e146472f8f3925123c740e88a091a954a0e17d8509088a36f46fe8be9083a3b4476c86411cee3aac87791cf1d3a39147998c5520ce3c745f2851901da2c447e04d4996822d1459d8ce124c23acc2bb8d4f1ab6359c6b28ed31a9215dc67092611d66359c7698d651ab611146de8b6d1bfa2fa420e8ed11db2190473b8eab245236ac1418bd71e5e2e8c9319111082e30d47d48de31ba6436c8e78e9d1c8a3ccc8078f1d1c864a0c0a38f7b222a3f026a4cd051bee2ea472f81d11412473c17d8dfd17d210747688ed90c8239dc7558e9d1dee3914730921d1e6604b46a48e3b235935268078dfd17d210747688ed90c8239dc7558fa71d4236bc28c8f392512352c78e4e3b9546) (ReplayFast.packedGroup 6 0x3b643208e771d564a227d7c94316da2c6414b84c91f1a3ebc8864ddf9bfa2fa420e8ed11db2190473b8eab25113b8e7409345163633847bd87851cde3fdc52e8f0ea6a337f45f4841d1da23b643208e771d564a228c5d1df05de447a8e4cdfd17d210747688ed90c8239dc7558b2923913c1e7838ba71fe13c1e7088343215615dc67092611d663b4c58d915521c24444797902f22b23c1c8c58b27112a43640af8ce124c23acc58d915521c244447978d111bfa2fa420e8ed11db2190473b8eab21de449c99b8c9520f24d4477193370686437c7528b6d15ce2c747cb8141099207fc5e84ee3954a4d947cd8f1d18963b5c5398ced065a450c686535199c22c6c8aa90e122223c5c99b912719c23cbc58d915521c240bc7878e9b1ae24d4455283c32276378c64a8dfd17d210747688ed90c8239dc7718ce124c23acc6888be9083a3b444668e2b1e3a34b2771cef721da41929a8cb1b19c2455474d8d711e1e32549308eb31a2237f45f4841d1da23b643208e771d564c647cd900f1e3a312c1508a7319da183493b8f3915aa308c69f9288a31748a466e8bbf23164d446b78ee3176637746968be9083a3b448078f1d1e72103c8178a731dae33849308eb31a222c6c7f88f0f0786297489d831d1bbe3fdc18d89711cde3d1c3158e731fe62fbc66490ba9dc7359c67091111e5e2db47718dfd17d210747688ed90c8239dc75590ef201248f455293651f964b04817923f21aa3fc2960cf1d25822c9c67092611d6634446fe8be9083a3b4476c86411cee3aac87792a1065a450c68652c19f36348418e8ff09e0f38442bb8ce124c23acc7698b1b22aa43848888f2f205e41bc8388dc7247a456483b8b3b1e0e449c99b92c1239e4cdc44a90d921ae359c8178ff1063a35c47eb8ef8a39f473c6ae8db1197e3a6c8908b1f0686437c8508ae71a7640d42228f96a2432a948908ad521c634f45a351cf99c2444479791270986473a783cce124c23acc8ac9229177e1a148c54ff79fee30fc7fc4ddf964e33849308eb31a2237f45f4841d1da23b643208e771d5643bc7cd92a1065a450c68650799ace40bc5b68ee31ad633849308dfd17d210747688ed90c8239dc75590ef201248f45a98ff1063a35c4690907916063f2a715cc4b14e615447158cec984741bc8388f4b168f15e45c28ffea537325467092611d66344494d8b46a39f325467092611d66344489b860d239e308c5a3cc4b16c9473e6fe8be9083a3b4476c86411cee3bdc8e752c1a58235c47f852c199c2498475991111e5e34448938c951bba20246e38b3b266e44845ef8be125822a946a18b47168a049444a90d906863a94855815f1ace40bc6b58dfd17d210747688ed90c8239dc75590ef2012356483c913f1bc6293c7298ddb1bbe33849308eb31a222fa420e8b1b1bfa3c1c6d98f391e1e403c7ac8f332166459a6efd1370f4e18346198de520a6377c7e18ff30a1e29cc3d68f1d1eb2390c92f8d329847227494d52c196762fa420e92c11846488c8075121992a33849308eb31a222fa420e8ed12632403c78e8f391dae29cc20792771b6617c43d3860d22423efc6768ec918a23f4a708c57719c249847598ed31ace40bc5b6923d22b23844766910f12862efc83b8ba91ade2d1483a5111a05e2db467092611bfa2fa420e8ed11db2190473b8eab1d6648f48ac85771746444432690dd21564a0c5b68ee31bfa2fa420e8ed11db2190473b8eab21de402491e92f3174a4bcc888864d21562e8c8178b6d1ad637f45f4841d1da23b643208e771a862c7461d8fc716da3b8c6b28f8f264e442a7e3cef721da41925d2caa51bb23e6c5d28fcaa5073b4c7088ecd12862efc6b7904d0d0a472483b519fa05e48f48ac919ea5e7444432690ab205e48f48ac92cf154a2bac8cf91110c9a4b3c55292f315d642ac8eb8ba3205e48f48ac928316da2cf44a1910b1bfa2fa420e8ed11db2190473b8eab21de2a9457591cb235a419c7e38be5033a4582941d077250633849308dfd17d210747688ed90c8239dc75590ef154a2bac91e915920ee472c5a2921d1b462f5c75985771a9e41d46fb8dab239e3a74730819d21f24bac3c3528399c2498432690ab23ae40bc6fe8be9083a3b4476c86411cee3aac75991591e0633745df928321b5467e91d919f20ed4bae2618d46a5e72db48178d43174635ac58e8c3b15d648f48ac819b25e611142649076a5e742ac8538b6d17a217e488652cf9bfa2fa420e8ed11db2190473b8eab21de4b3a888cba3205e2db467092611bfa2fa420e8ed11db2190473b8eab21de4024759923d0aee4444979911124c62e8c5b68ce124c237f45f4841d1da23b643208e771d6615dc9759127024a105c7d68c351f523b4c6f18f8f1ba6066c5eb8dab23823bdc6878f9b21da39147038f3317ca403c78e86472056390c28c8d95235e46946858ebb15fa32ac5888c5aa5d72c14817915919c249845df911124c62db49758ce124c23acc8ac8bbf19ba2e8c58d8ff11e1e2e6c83a8ddd0912428c2bb8ce124c23acc7d08ed30bde2f5c7c78de317d210747688de51a063a5c5eb8be9083a14644c48ea10b5a433c58b90571c36260c98c8ec126823fca74bcf1d1eb24c647218f39119a23244b680b70f2e42ec1298ff29a072f5c6fe8be9083a3b4476c86411cee3e6c8b38f33201e)))) (q (q (ReplayFast.packedGroup 6 0x391474e90ed20c92c268e48dfd17d210747688ed90c8239dc75590ef201248f424285111f9543766fe8be9083a3b4476c86411cee3aac87790dd20ce2f9286ecdfd17d210747688ed921ba37f45f4841d1da23b643208e771d5643bc5848d0ca1bb3cec7254b09989a191c6be8c03019a44c456c913496af4a346cb507ba0f628e48e48dfd17d210747688ed90c8239dc75590ef201248f45ab8b1d1f960c8c5848206a4632e8c670926124623fc42bb8eb31bee2dc46fe8be9083a3b4476c86411cee3aac86e8f311a9e44ec1e19288a1bb47248ac923d21ba3d143338ba319c249849188bbf253e02448688f8f21222d345738f96a1bb3fc43338ba322b233849309231177e4a7c86e83070c9a15dc7598df720da41ac5b891c9247a3c8c357883f20ee2e0c58f855919f62e746a68f30a4632e8c83a8d751fe1487695f921d1e3a343c7998e44969b37f45f4841d1da23b643208e771d564a227d2cfa5169a3e22783cc4d19a940be67092611d6645645b6902f1e0e48c485f834321564c547828f07205e47246fe8be9083a3b4476c86411cee3aac91e915920e642ac7828ce124c23acc7839231205e456492b8f0705e6250c59e80ab1e0a38449a28e8119c2498475992311bfa2fa420e8ed11db2190473b8eab224e46ec3578c951bb63c8c6f98dd320a63c1c6e98e11224e2f0c9a28e811bc233845f4841d163637947fb8f0f0c1a25c411a8e191e8e3b6c712908f1d4213a46438f83099611041af8dd1231e3d8c8b15053a0a637a475087850b5a39bc70c8ced18a211047005257977e495c6ba8ff0a0e741dc58f827920e634ec9445315a1ba3cbc5d18667253e39ac5df8ff117364c5285fcce124c23acc7839231205e472491e915922f242fc83b4f059c224d147408ce124c23acc78392311bc240bc6e391c91bfa2fa420e8ed11db2190473b8eab247a45642bb8ddd0dda22d452a8df7177e41dc64a8dab1e0a386409286af167a45e4179924d09d618342d6815f0686376c7bd8ea11d4a362c9a88de9163a3d747c68de51fea30f46288f8b22363802708cce124c23acc7839231205e472491e91590aee3b4c708815f0686225475290df21b2444483b8f3d15ce2c7494786ed116a2efc5d98f8d20f23e5a947cf0719c2498475992310aee3b4c8e48e1115ce42ac055889521b20d0c86f815f205e4a3c99b90790d5e37cc7cb4f3d9bfa2fa420e8ed11db2190473b8eab25114a3e67092611d664564914928f177d4446783902f1bfa2fa420e8ed11db2190473b8eab163e295413c90731a764a22783d1c9163633848aa92611d6643847838ce124c23acc79e91109e0f3cbc7838dfd1a8249bc8178b1b19c245548708ff31d223a045eb8b3b1bfa2fa420e8ed11db2190473b8eab21de4d3c85a91ad20ce0cc45f28db70a1e489a9a7d00f269e34ec7408bd7163e37f45f4841d1da23b643208e771d5643bc7bd85ad1c2a41cc6de844523a2419c5f24d419e66392a783cd411e0d385667092611d6615dc6ee86851c3237da937cdfd17d210747688ed90c8239dc75592889d2337f45f4841d1da23b643208e771d564a2428c8b3b17d210747688dfd1b6e392c7488f330dd63c72748c5191d0237f45f4841d1da23b643208e771d5643bc7259065235a419c79990ed17ca3c747488c511b4643dc70a926e9fe72c6c670915521c240bc8e492611bfa2fa420e8ed11db2190473b8eb3247a456483b8b3d1fe637b46a08f3d1e5e3a046648dfd17d210747688ed90c8239dc7559289239240bc1988dfd17d210747688ed90c8239dc85a8e811d5643bc8738d2d20ca403c8768ef7189639547a08785269e3dec741919e99933324854919f090a37c466350a999c249847598d411e7a3cbc6f6857721522cf467092611d66350479e8f2f1d0237b46fe8be9083a3b4476c86411cee3aac8778bc11a0a46b48338df117ca47446c58c5110421204601928b1c4e014467650a99bee42a459e8dfd17d210747688ed90c8239dc75590ef1b8246b48338df118aa2f945398b589fe748f48e4902f22b241dc4a18b1b19c245548708b6d24c237f45f4841d1da23b643208e771d6615dc8888f071e5e4d147408ff3163a3ebc85d8331099244341a18ea51f1a374c85a919f1a5a2d7c8078d051bee3b8c5d48d48a17748f48e4902f22b241dc59e8df117d23ebc67091111e5e467c74093451bfa10747688ed90c8239dc75590ef2176368c8738c5520ce2f943239226a17733848888f2f1bfa2fa420e8ed11db2190473b8eab21de47448338be4999337f45f4841d1da23b643208e771d564a229a7d06f20e22fa420e8ce124c23acc2bb8daf1b563ce46fb8bef801e34fc96e4df19bfa2fa420e8ed11db2190473b8eab21de46b48338df0a33f107476885191e3a34b28e8ce81268a33849308eb31636314441091d11e1e341452e928b1fed3ebe7f98ce122223cbc91e91c9205e456483b84851f5e467c5f78e81268a33849308dfd17d210747688ed90c8239dc7598577215642d48548df717524d3c6a48f390f2e3dec3c28f4127152fbe8078d2ca33f48f48e4902f22b241dc7d78ff3090a33848888f2f1d024d146fe8be9083a3b4476c86411cee467c6de8cc6a1534b3c5f08bdf1bfa2fa420e8ed11db2190473b90b51d024d1464a90a89fe737f45f4841d1da2) (q (ReplayFast.packedGroup 6 0x41f43528f511a7e2a9496751598aee33849308eb31bee34149188a1f16e22e8c58d9155247a45646f683db178a2f243a690e11da63d646f68be9083a2c6c6708de3212246f49aa8be9083a42448de902f1f1e4b846f18dfd1da23b643208e770f0a2c5c78d918f201e3c7479c8989267a0b8c5f88f9a9eb33d643f08e950f363fc40e3914f1516148c5c18559163a377a7acd231143e2dc45d1902f1bfa3d6474a8dd30336252490e8b712462287c5d18f591d2a25245f4841d237a059c76892e7263e4be48078f1d1e72390c95f8daf12da3dec867898323ed487690e92e11f8241fc5f4841d1da2403c78e8f391b5e427283fd18f1d1d45662bb8ce124c23acc6fb9127212248c450f92630aee33849308eb31bee341426d8ba3205e47245f4841d1da22c6c8aa923d22b2378c7d08ed320fe3e3c2bb8ce124c23acc7d08ed325c22fa420e8dfd237a2c7c2bb8ce124c23acc7d08ed317ae3e3c6f18be9083a463c8078f391c8636bc4b68f79219e260c8fb4b1f9d1e2c5c8078f791b5e3ce283fd0e10cce1bb47f88f0f1aea2e742f7904b1cbe41fc2038b830ab22c7c58e9081154a4d947d28d55201e3c746ed86c11e72390c2b78ea112ba38bc3c252f99bfa3ccc7254f5997d210748de923102ce40bc6fe8b1b19c21e6c78785ef1eb2001c8678f0d13064be48178be9083a3b446fe92bf243a3c749738f331d1e46649168e8d137643fa97cd2f9201e3ce4721896d23ed4be67478da1231e37f472893651d1e4be47058d069eb340bc5f4841d1da237f475092bf243a3d6478e92e71e723a3c9168daf18f94d56750929d8bde3c3a893d231143e2dc45d18e6b1fe235d45e1904f1596453a717cf1b1c5d463e6fe8f33231d48c68178ce124c22c6c8aa8eb31bfa15dc91890e1224e4a749aa8de31f1e42447d08ed31b42337494e8ca720f533766828cdd0aee33849308eb31f423b4c8488f8f1bc64a7460b4cdd9e66463a9aacb1b19c2455491890e1224e2dc45d192611bfa2fa420e8ed11db2190473b8eab1d6615dc9aa8ed319ba37dc7988d4f1a9a33a45df907725122c6c670915521c215dc9308eb31da6368494e907123924564007913b1fb247f474d8ddd193249fc3ba8e0b244941de5f4841d237a36ac6d0929d19c22c6c83b8c7d1e1d2efe674857719c249847598cdd1bee329c8ac8bbf26aa3b4c58d915524624384893929d214d463e98c9167188e39547a0800b1f024974401918ea14f4ba48534ce999c2498466e85771d6637dc9aa8ed31636455491890e1224e4a746748b091c3d337666e8d751fe1337666e8ba320ea3fc4425913aa6ab2c6c670915524624384893929d18a633745b88ba3205e2fa420e92611d6615dc9aa8b1b19c2455491890e1224e2dc481792611bfa2fa420e8ed11db2190473b8eb30aee39346b78ba31fe2212c89d4e4d9bee3cc46a78d5b1ad2358c8cc8e4d1952377494e8ba317d2107458d8ce122aa311c92e800b0eea488464e913724ee36c479c8e9b05ce44ea726cef721da41929aad3551bee32a47988d4f1ab635346b18e4d2332311c92e800b0eea488464e92771e72308c56a800f1d362a9472c4e4d9bfa2fa420e8ed11db2190473b8d691dee43b48324e599b6239629aacd6f20e9488658d900f24424bfc98c51279bfa40bc5f4841d1da23b6479d8e4a97872dc45d181ff1cd52c5e6fe8e8f17d210747688f8f21222c5a7bccbd717d210747688de321223de47bd4e6596e240bc6ad92e11f1e399266ecb1b19c2455491890e1205e2fa420e8ed124c23acc6fe85771bda33745e191270cde3b4c6d593551bc63e3c84892e120f64d7c7478d0f1e3a14647268f7aa6ab15dc67092611d6633743378ed3224e37b49aa8ce91612387a9aaccdd224e2dc4798857719c24984759866f1da62c6c8aa923121c240bc9aa507ba05e4b846d58be9083a3b446fe92e91ef6146478e8f331c9533a66e68b711e62356c8178dfd17d210747688ed90c8239dc7558ce925112c5e58b8f1ca14f48748938b711e62356c6d5902f17d210747688f7b0a323c7470f8ce926c94ba68178be9083a3b4467080070b5a3c3497493691006221c8c792811c9a3c729aacd5b17d210747688dfd25863c747998e4aa58736ac6f68dfd17d210747688ed9258614647bd90771e76392a83bc0071e1a16b48cc8cd525d330fc9744cdd9bda2c6c6709155246243848178be9083a3b449308eb322b215dc66e8bbf0e9a3b4c83b8ff11e1e17bc9aa8de31f1e305c6fe8f331c954d569aa8dc907862b549b291bd1e3a4afc75087851e3626246db8fb2982f4b8458d8ce11e1e17bc6fe8be9083a3b4476c86411cee3c7428c89891d421e1400390cf1e823c6c7868983162e305c4c48b1b19c23c3c18d8db71ce5305e7cd92d5188e32248828f6319a247a258bcbe9083a3b446aa935f162e343a90ecbe9083a3b446fe921ca37b14643cb91bca0ef33849309159177e42447f881c726a948c6670926122b248c42be83db177d48c65b88ba319c24984759857724621bb46fb907721223cc46a78c171fe141de5b88667247a47248ac923114aa41dc5d18ce124c21bb45df929f0c9a429c20b86b720f643448e4923d22b23d146cb50d18a2a37748178dfd17d210747688ed90c8239dc75590ef21a2403c78e8f3921ba439a868cdfd1e66) (ReplayFast.packedGroup 6 0x3c747418be4a0df2c6c6708c6aa54f4b3c552857719c249847598ed3245237dc5d492311e5e40bc6fe8be9083a3b4476c86411cee2c6c8aa92a721c23444837929920ca392c8768f331e763bdc8078f391896367c698838d1caa39e48034d31954a2fa420e8ed1163633848aa8f0f1d3634c491f90b31e39401e03f9006a53315dc67092611d663b4c9148df717524b3c55292991a623fc2837d06f20e22fba953cba9254d35b694c8d6916d62d4c2bb8ce124c23acc9148df71ade2ea46b691c91bfa2fa420e8ed11db2190473b8eab21de402491e92e71a423f2c5818b051a5e44a481f5337830a33b2914cce124c22fa420e8ed124524cdc91692991d1e3c746708b1b1e1e48b494c8e8f201e3b5c5508de324623cbc64a8ca91b4e40bc5f4841d1da249848aa8eb326062fa420e922d25322c6c6708f0f1bfa3b4476c86411cee4a3467092311e5e34d4627922d1bc6367c9958db721ed4a3677b90ed20c94c0e6aa935f22f63a746878d81189615444668e6926061e1c9958d1121c24a3497c8be51c6a483c0b1913320b94cae64a8da726553a3e8178dfd1e663a3c67f9318a3fb23347344ed7a05e2fa420e8ed11dae2c6c670915524623cbc91691fd24c248a499b8be9083a3b4494c93191e3a34d49b2900f250243848388de31bfa3b643208e771d5643bc7b9816922ce3a6c9158f391ae20cb449a926521c62a948a18d0c9daf4d7c74e90ed20c94d965ce8f731d3547f6670926124522c6c8aa928121c241c491692991bc64cdc9188f2f1bfa2fa420e8ed11db2190473b91fd1a6a367c6878f9b1c8a2a947999265201e3c748b38f38a3fb40bc5f4841d1da24d7c74e90ed20c94a069169299205e2fa420e8ed1250247f46fe8be9083a3b4476c86411cee367c77b90ed20c947f69af8e9d21da4192940cce124c23acc9188f2f1a2248b494c8de324524cdc64a8be9083a3b4498c8f1d14e63dfc915832d1cf23c34940522da45a2e9c7f8522d99c24984914933724623cbc5f4841d1da248b469a91fd26ca403c78e8ed71f423ce48b3cdb3192a05a435991669f433e8458d8ce122aa35cc78b8e9b15aa44ea8fecfa11a623fc28b3d22b1cde447a916cfa1205e35545528d311fe13e868178dfd17d210747688ed902ce3e849168f3b1c953e86670926124521ebc58d91551f4243845508167266e40bc8e48dfd17d210747688ed90c8239dc75590ef201248f48b38b5316d635a49738d211fe23f2c8fe8b03160a35c4896912f1ed244fc49a90af16fe2d5c74e8e451e66403c78e8f391a4a343404690dc96af43b4832522d9bfa2fa420e8ed11db2190473b922d1b3e4b9c788516799c248c4797902f1bfa2fa420e8ed11db24c6478e91671a6a3cec72551679bfa2fa420e8ed11db2190473b8eab21de419c67092311e5e3b5c98c900f192a40bc5f4841d1da2459c67092311e5e3b5c64a8da71bfa2fa420e8ed11db2190473b8b1b189e419496790ed1dee39549958f0ea2cf4d7c7bf8e9d22cd4a368178d55154a2c745f4841d1da24d7c74e8b6f13864a345ab8bd116023c9297ccce124623cbc5f4841d22cf12940398be51c864a3492f531999c248c47978c951b4e40bc6fe8b1b1e664c647478c4f1a6a459a7d0cfa125f1459e8b38f0f119a0a8477e4fa182ce33849309229266e40bc6fe8be9083a3b4476c8f1d1f424a6c973922d1e76392a7d0cce124623cbc9309229266e2fa420e8ed11e3a29cc76b8eb31a2232547d08f7f24560cb473c8f0d25014a6e6c68ce124623cbc53992611d66344464a902f17d21074768929b1bfa2fa420e8ed11db2190473b8d9f1dee43b4832529ba6be343c94d860d098644da940cc4f19c2498475992a31006221c9408db721ed3dfe67092311e5e40bc5f4841d1da235549af8d0f18963dfa7d0cce124623cbc76b92611d6634443d78c95245240bc6fe8be9083a3b4476c8b1b1ad23fc47878db71ae23da46ed91590016466479d8e451d3a43b4832519999c249847599199254545665398e6f1e3630cc6418e72a46333849308eb30aee2e8c9188a1f22b248a47d08ce124c2456491484172462287c5b88ba3205e2fa420e8ed116364554732909119fa30d433387e121c24be49618f1c9f433b4c7d08fc4a12345647328dab19c249849148b1b22aa37f4848857d21c22f5c7bc8f331c9542468488f8f1bc645647328dab19c2498491484172462287c5b88ba3163645546fe92631f524c3c6e9819b21c22f5c7bc8f3326ca47048b34bd797ae42447c79159194e40bc9748b16a2b32e8c67092611bfa2fa420e8ed11db2190473b8eab1636455475985771bee45642448d771cbe1d347d091269cbf3b4c72f8dfd20fa3d445f4841d1da23c744c48be9083a3b447a88f1d257e14648078bd719c249847598d052462287c5b88ba3205e37f476c8641253a2fa420e8ed11ea23c7495f851917ae33849308eb31a0a2c6c7c08ce124c23acc682896d257e14645eb8b1b0f0a433c78d898323d23c3c4ae8f629f033a842f78f0ea53b390c4a4879b1d2a3e3c970929d000e433c58b8f0d13063e0499e8d271006210466290fea0fb3ccc7254e5fa1c20f6c893904b1cbe3fc483e8a09173a4b7469f9288a53b2f5c58d8ce1253a3a827a8c57719c249847598df722b235dc2448ba3212227cc7f8912d1a5e))) (q (ReplayFast.packedGroup 6 0x37248fd86a91e723c740d08d38a05334d480f91991b0a32f45c78b9918ee3e9c2d68edb205234d480f91991b0a3e9c0e98eff000e425c2d68f41197a2cec8378aa524562e3c9ab841d1da24a6496f86171f723c7296fcd7d25bd4a6669a901f2332361478d8f4120de48ac94c8ddb203e3e9c2d69057181e2e3c9ab841d2456403c79c90cf1306074c003909720de2a947438aa5201e2e3c9ab841d1da201dc666900f083a3b4418d846b1e3a068476a4ccda126333c6668fd117da01dc7dd4bed99962fb476a918d034247a47da8f1c9d0f484c743819d209a43b48324e879d0e334464d8ccb26c647a48c64e879fa22fb487c904d1d0d4a665c79357083a403c94c8f38a05340a467cc4411a8d3ee65c98edd090a1bac9c552df943647ec96f921312ca11ac03b8fd119a23ee26c2d06f2456403c5c79357083a2e647738bb9176a36146d78dab1b5a3ce46fb92131bfe21a403b92991bb63a84003909719f2370c6678bf721954a665528b8f1fe20b545d78bab001e34e28cccd35203e48ac8078b99171e4d5c20e8ff105aa31dc5d78bab0f0a46646d78dab1e7240940968ea11bb634e41738ceea3331e1469a901f197a48ac8078b99171e4d5c20e8ff105aa31dc5d78bab1ef63e9c9518ddb10d240949098c99223e37740468d6d99de3ce280fd00d209a43b48324d35997a36948378b8f1b423dc469a8d81201a311c5d987871e82002c3c2925d220a30944019359203e41bc552922b201e2e3c9ab841d1b5e332c79c501f9f4e407c2a6905e9a6b2e4c76e8d351ee2368465e906f154a2e4c76e8eab21de35b465e8ebd20de2a945f0922b17263b7475590ef171e4d5c20e8ed120ce341c2428c03019a31345f585371e3935b6005833120ce3c1c5f24d359dee43b48324f07819a3c1a65ecb931dba3aac8d64bb39b4240346238e54a0df2e4c76e8eab21de344683392db18ae46b27bfcd9d159e3c3476d8f7ea55b376c915900f171e4d5c20e8ed11fe20b545d78bab0f2e146479c92ad1e394a9e7a08e790f0a3dfa826cb931dba2e3c9ab841d1da23a7477b92cf26bd49163a886732425343e9ac8ccb1e714b3e5a98b8f1fe235ac6b29272992b341c11c833119e93dfe5cc8b8f18ee3dec7508dab025a409a6aacb19108e4c02741c5ef05f63a82806c9cf156e484a665cb8f1fe20b545d78bab001e14547ff522b97263ccc7254f7197323b9c5dc8bb50d821944921515d9b023134629915d1ee21e1c71689a3226640728e4cb8f18ee336463a8c651d3540be6d28c05192e3a2471a50c59eae32b2682cc8b1e1d4a8e6ce812d1f4d2fee60d8c191af52ffe5ff8bfb20b931be5ef8be1203131ce6398c6f16374d5c740cb691e1d34ae6958d3f23e14d166be8d0c96c72fa49ab8b8f256649e45b18f571d6645c4656536f954a306c60c936ea5c332b47b791ef1bfd48c62b9857d1cb933865c89356987319cc3a88b6324263acc7878cab1962421c8728c389da739dc914816b1d3a3bdc9738e60a65348a453c9328a017357c10a900aa45348a47698ce124623cbc62792e11cde4d147408b1b24c23acc9518d051e1e297464b8ff4a5473b4c6d092a3218a4b82951cce124623cbc62792e11cde3b4c9a28e81192e33b2970d2e119c248c47978ed3268a3a049308dfd17d210747688ed90c823acc0058785254640bc6fe8be9083a3b4476c91c90f0a002c67092311e5e3b4c9a28e8124c23acc6298c4f1b4244149158d05199e332c7d38c97030a364c8068ff4a3933cec72552a3a452314c6278da1220a4a8c617922b1a0a333c6658ff71f4e325c1968d93213e301c6028f84a45340bc6fe8be9083a3b4476c8f3b1c954b866fe8be9083a3b4476c86411cee3aac87792e120ce338491492311e5e47246fe8be9083a3b447258f331e3a1c0c7418be4a5c333849188f2f1da64d1474092e11e8239bc6aa8c4f192e33b2970ced3205e4b8467092311e5e4d147408f7f19c24984759800b192a3414769902f25c248c479793451d0237f45f4841d1da23b643208e77189e44146678cf71fee3bdc1968e791caa4b3a7bfcc971efd3256769902f25c233849188f2f268a3a0464a922b1efd431667092311e5e313c7698c95268a3a0473790c51fea43f66d58ca70c960ddc70c90fd0b5a32047d34d559da640bc9708ce124623cbc7408be9083a3b446aa935f248a343a914cce1246205a4797522b9da6368467092311e5e4d147408dab2456338458d8f0f1da636ac9188f2f192a329c62793451d0232047fa8e6f17c548ae7d387850b5a39bc70c864b24553b4e6fe8ed31e66392a769d2cf154a15dc67092611d663b4c9148df71ade2ea49188f2f17d210747688b1b22aa41349538dfd17d210747688ed90c8239dc6888ef721da4192826d0e10dda2acc826906f176605a478e506fa54e4b3c67092611d6615dc76992291a0a48c4797902f1bfa2fa420e8ed11db2190473b906521da3a7477b935f189641bc65e8d351caa3d0473c800b065a44146678ff6a54f4a9c0b3857719c249847598ed31ada3fc2688cce124c23acc9188f2f0aee3b4c9148d05205e2c6c65e8d1114ba3c3a688cce124623cbc8378c4b24c23acc68892cf205e47245f4841d1da239547a08e7900160cb48cc8ff722f64a6265ecdfd17d210747688ed91b3e32f294cca731042) (q (ReplayFast.packedGroup 6 0x36647308d35241641bc6b49261262647245f38c4f1dba3fc43838bb1175a440c6e28cd713b23e7a5dcd2611732403498991c917ce313c9158cd4a0df49845cc900d262647245f38c4f17263b748378ef71b3e2ee498991c91abe40346cf8d2d189e3d0472a91de9773002c9158cd4a0df43b48324d2d97324c4c8e48ee71a6a482c5c98edd1a5a357c8378d691dee43b4832506f9a5a378c8378aa515d62ba45cc900d2626371c7738d3524162e4c5dc8bb51dba3aac5c78ff1076a2eb45de8bab17663be476f88b71fb60a1c8408b3d235934b68378aa524c22e64806931323922f9c6278d2d1dce34d49058b931dba3aac703906f24c22e64806931323922f9c6278e0d20de49845cc900d262647245f38c4f029a138460287031fca345c9b14e0d98de39bc38193629c0f2f9470391b921da2ecc6ad8d691dee48ac72a8e0d24b94c4e5cc8ee71a6a482c5c98b8f26ae10747688ed90c823b747558ff102d64c4c7cd924315493e6e6ec8f9b1ad22ddc05c8d21234e490e921931317323b9c69a920b17263b7475590ef20ca343466590eca48736dc9219209180640346268f53231a484c9535243a412300c7a9918d24864034626921315b207c47118cd51b16210489852a78692346a921d00d17323b9c5dc8bb5089e490a904cd2d17263b7475590ef20ce2f92909cd2d201a2e4c76e8eab100606e44438e00a62734b45c98edd1d5643bc9898f53231a40340dc834920de30148068c471b3e314c13a930b22ba457c4669212a627419c5f252438aba490a7a9cd2d201a2e647738d3524162e4c76e8eab21de2e3c9ab841d1da23fc44858c7724da199c7a9906f20ce392c8328be51e6643b477b8f9f17464c4c5b892091e393d4e5cc8ee71a6a482c5c78ff1076a2eb45d58d6901723be2665cbb31ad23bda915cd2d201a2e4c76e8eab21de419c5f29273819a05348d6530196324c025d9cd43171e2ecc7f84d2da0de2e4c76e8eab21de2e3c7f88aa51a8634b45818d0d16fe3ec46ad92729a5b2a945c98edd1a5a403467b8b3b171e3aac8c0880326b236f458a8ff10f62270c9018f9e9a5b2a94696900f201a2e4c5cc8edd171e4d5c20e8ed118ee2c0c375833120ca3c748768ef71b3e311c97f922b0016395492e8f210f0e418c2ae935919963d4a915c1a70052484a806cb8f26ae1074768900d17263b6479d8e4aa6c7325c676500da01a2e4c76e8eab251140366b58b991dce34d49058d67171e3fc46a18b0324e53ee603f8cde9abf0a841c6921297672dfc69d927296972d2c88751a797263b7475590ef20122e3c9ab841d1da23f2c8b291a696972d2c8854f719c92346269acb931dba3aac9448b0317263b747558b8f26ae10747688ed91fe241bc5528d35167a3dc45d98f411abe3ee49ac8e4b230240a67198f3a9abf2ecc1d98f870f0e41bc69a8aa51a862cf47b88d5f07ee40a40ce900d26c648ac8078b99171e4d5c20e8ff105aa31dc5d78bab254e41bc8148aa51a8634d459e8f711abe0674806936319323d046db90f899332ed45cc8ee7177234d48378aa51a862cf47b88d5f154637fc6fb8dab193230fc814900d26c648ac8078b8f26ae10747f882d5175e2eac3c2911f1ef637743598ddb1ad9326669a906f154a350c59e8f711abe2a8c814900d1b024d8c5cc8b8f18ee39543c38f41226640946d38dab193a44dc201905ca54f4a9c6ed8fd104b621a4096921320c6326489b919919bd2ece8379029154a350c69a8b3d1ee2357c0ce900d26c636dc87c4d5f97262e3c9ab841d1da23b643208edd1d563fc4725906523023cec8768b7f1d3a49cc6af8e609ee340a49b18d3520de3dc46238bb31e82002c826d105185e3352814cd3518222e4c76e8eab21de34345c98edd20523bdc74e906f154a350c69a904d1ee22f8475590ef171e4d5c20e8ed11db219047f88b7f24e635848338e610cbe3dfc8378aa520522e4c5c79357083a3b4476e8ef7245649142428f1c9eff3dfc6948d069eff4d8c915900f17322e3c9ab841d1fe20b5463b8baf1756002c3ba8acf074a3dfc6c28edb1bb63e9c9518869212a484c64c91371d4e46666ee807d1ad940a68769064a09b41348769064a6c734d459e906f154a350c5c78ff11ab636846d19273209a2dfc7924d359a6a4d8c6d19028a6c74d8c8cc8ded1a6a407c65e8b3b17263b747558b8f26ae10747688ed91fe229e4725906523023cec87692cf2716132491d8f9ea6c746646f68d35197a2cec5c98edd1d562e3c9ab841d1da23b647f88a791e823ee49ac8e4b20ca460479d90ed22f23e7a7dccb99171e31dc17d8283204946668cc906f1a6a40a480f922b201e2e3c9ab841d1da22e647738bb9176a36bc6d58dad1e7237dc9098dff1f7217bc8378aa5171e3fc416a8baf17563d043c28ea11bb6003c69c4fb99f723a4c78e5199a0de2a9469a91992052360480f8cbd1b4a2e645c78c7726c61e1c7a08cf920be0e6c3c290251afa3dec7d385ef255a21549098ea91fd54d8e8378aa51a6a40a480f922b201e2e3c9ab841d1da23ee478e8e55264230fc90986a926c64ab430b8d0ea053413487690649f7334d480f8cbd167641bc7dc8aa4a33334d480f922b201e2e3c9ab841d1da23fc416a8b991dce2ee45da8baf175646646c29029062221a40968ed5242637fc6fb8c991d4e) (ReplayFast.packedGroup 6 0x10747688e091db2190473b8c3720ca3e7c876502998e610747688e091db2190473b8eab23593c46639841d1da2382476c86411cee1214788518d98e610747688e091db2190473b8eab235930de61b8baf18e610747688e091db2190473b8eab21de32a46578d5314f2419494490671c9643b45f28f3b16da46345d78c73083a3b447048ed90c8239dc75590ef20ce2f94602906521da3a747258f3b186e36dc59390291e4e47fc2878c57069213847f380131c5a4af46db8baf18e610747688e091db2190473b8eab21de419c5f28c0523fe0d248328b271e4e143c62b84e11fce2b6470d877d211a306c60c900125122c0c582900f195232bc6a982d521ca121478e8e7f1e7220245d88deb1fb235e46344bb1995e32a45d89248a57b3bdc62492bd189231cc20e8ed11c123b643208e41261241ba95ecf1d257a49a48d852bd995232bc6a98a7924924af47668d6f1a6946368c090e71a1a250c8c68b6d1b6e31cc20e8ed11c123b643208e77195232bc6a98a7925f63bdc2428d6526463c745a58dbd1bda4b348e983df244d46368c69248a5f731cc20e8ed11b0231246d192fb236224ec9348f1ca5f736946028db7195e32a43c38e2d25f644cc82e8013184a268c98552699bc6082c8e987e124d130de7048f331c9540a6639841d1da2382476c86411cee3aac6548caf1aa64a248148e4aa26b1c5c89a4e2983722fec8fa800b15b238a461b934ca6c34d847d9506fa0de39825d7d06521da31cc20e8ed11c123b643208e771f3e31cc20e8ed11c123b643208e771d5643bc5d78d0d1b4a4b549a28e4b1e66419487692891b7636dc37583311e3a3bdc6c092c920ca43b4639841d1da2382476c86411cee3aac94483311dee36047258f330dd63c748778baf1a1a369496a934523022dbc6548caf1aa629e46528ca1193e132491d92fd25e237b46ad861723694b2679d8d9f188e4b247a08bab21ed2ebe83290ed1d3a31cc20e8ed11c123b643208e771d564a241988fb11dee366c5d752d59c124b548078f331c954b56639841d1da2382476c86411cee3aac9448c73083a3ce47688e091db2190473b906521da4b547cf4b7996f2402a96ad2d5066231cc20e8ed11c123b643208e7720ca43b477b8e9d160a2d3c5d78fb0969f1bac7258d3f162a31cc20e8ed11c123b643208e771d56460459e90ef1a1a439c83290ed1d3a39845a78d811e663c746dd8caf180e4c0479d8d9f175639541d99103211244025d7cd9f175d2eae6578ca91276176c5d551039b4a32bc6548f4125f6002c6128e28a5ab0cc4639841d1da2382476c86411cee41948768ef7160a36dc72586eb1a7e2c5475590ef1b363ec487391811a1a3e7c6038e091e6631cc20e8ed11e3a36940ce8d9b1b0236ec76c8ca5195e32a49808f3b188e4b543c383b31e8239e497d91331f0e002c24a8c2520ba335464b871b13462eac88186310e0a2fdc7d5510397e23ac44c58bf69757474c5d59248a60305045b78ca9195e354c16a8a790f62439497e84c91f1a353c6b3930103fe3f625d6d0b918d1486e5be8ba3243534e65bb8ba3195232bc6a9890b0cce34e47354bb197620c746344bb1995232bc6a992a918d12eae5d58b7118e610747688e091db2190473b8eab21de40246548caf1aa6242c5d18c6912be35c49588e6b0786066c8014edd975632a46578d5312162dc45d18c6912be35c49588acb1cd541be6548caf1aa629e495e91d6969f31cc20e8ed1195232bc6a98a79188e312c9af91d3259a475a69cc4fd18d1325664a8be4a31b4af467252cd995e32a446b92cc975732bc654866f0e9a34d2704cb9118d1400e5528be526de42b47009003182a38228e6cd6716f249545a591cc9d47450c7648e011d464952934cca9195e354c4858ba316f649a47358bcd259b082469a52bd995232bc92492bd25992ebe730935f1fe311149944eb39db2190473b8e9d1da63bdc72283c91d652e3e7968b451f11482e6558cb11a6b37fc6fb51c986be351a742ce8526154c4e9148a791e323b147668dfea00b372c8b890051725403676c8640a4c3329c6578e02a46f48a44859236a0273b8476c51db992e1c0c6765115a22a3a82759cf1d1e6534ae6958eb2a1cb43947595087a10e3aca7b2cd2d1eca476c2568b8c9ecb32bc37a8f650aee404c7b752479a5a491a966d2cd1d6546566969194a5e34bc47595233a4663aca7b0ceb31a5a3d828b6cd2d22d949269248eb29fab34b47ea526da4da3aca68ecd2d1a3934066968d009987330c75951f9a3f23aca948cd2d2521380e6968e029cdb39b47594df79bee3aca820cd2d20812e566968b94a10734b484150459a5a411278ccd2d1e312c8e6968b22a08734b482150479a5a411a8b7d16f1d653b166968ec4a45736ac64e84c3223d49566b38b79221d35be3428d6f24a949e6603905ca2e33acc8b892791eae32b2773cd81188e40725ccc647189a44d25c9cd2d23b52fde5fc8bf71b853ace69687651d652ee68ff919318da418a6a9cd531a5b34b487690649a5b34b45dc800b23be2a943ba8b9317323b9c74e8e451e66403c9159261201a4c4c8e48be7189e34d49058b8f26ae10747f882d5175e2eac60392d11e7249940078d3f1ffe463469c8ddd113a376c5a74bb9a4563a745c98b8f26ae10747688ed90c822e64773900d1772))))) (q (q (q (ReplayFast.packedGroup 6 0x31cc9484f09986e3c225aacb551922058416c8aee9c0731cc701512ba25637f28cdd19b1bf940c68188dfc9e733ce48074f0399ee3c0a777ccf71ddd40966399024a04f31cc813509598e64252831cc7320c5408663990209f2331cc7c8506198e64182864cc73219131e66398c789c87390c8074f1d9e3a4d9a78ccc731e313286650917ea30730dc8c1503da07a37f2824d0491bf940e681c8dfc9d8b31cc7624cfd9dba33f26fad2291be93df66508f7c979f30dc5e74fffa0523ffa690d2291a4138e667b8e38a21f33dc887510d99ee44327e7d2d31f9d442e67b910aa21333dc8844d119942156277cd2d31df13d2e8148f4a9e5b30dc7964f89986e3e22677d02919dd3ab68148eac9ca74b4c7294fa99dba3ea2735cedd1cd533ce6888cf29cbb3b7472e4c359dba30d25e8cbe917a134b66398d2d1a16230a7bbd02915da3b645798ee11eee34fc1d58b9317923b9288acedd1f5230d46e98de3222a3efa866ce5121993a067409356a4e73b745b8841711ae30d264fcb05163a2e328ffc4fd26ad35be6398dfd1bd64c4c93080251add34e66398c8b192641826a9ced119c610742f68dcaa68f44cc9a351c79bfa4d9c8708dcb26b246a420e92b3238d38ae64b8e2a9e6738b47a38c1d8aa2307274ac5371f652f3676e8e6b179a3a526a6d0291a9e35347a54e8998e619cc3a88c789aab2fa46aa500fa01e4d9a998cc7322da215c7974c6b802638b46c08f2f192e31ac9988e88a2bb31cc6268c051b0209d46cf915d119a2fcc7f0877d15b2457c62c8f90a6cf4d9c5768f331c9546de6fe8d6b16f646da7feccf723ae082446b8ffca08f31cc905904722a93ff69148aed25ce13f45ca904298eb31d46588ffc9e7f2bb4841874f1e7d487e67b921e97232e449764ffd98e63cbc7fe8dff1e31474e6398be719d943a66358ceca6cf2a949b352c581da191c7394c039b463aec8c051a998e63b148d48c731d8a2f046019248a35339b465591549ca32cb4599915aa60b40a4639917119c23b6415088cd18ca312c5528f1f04ea39a473c926516c63b84579831b260930767348bf91d61337e625838d19363604196860d1cf243dc6c38d8d213e2a1c66f4f1f995632c47044f6598e637f45d38ded210e32c417d92391b96199c7b28d751e3d32a66fe90c523463752908cdfd162a295469d9210a4ab33dc2aa92549e8731cc6508b1d247245fc1e191f2a3f3257c9ab4e57a1e24d5a601ccb122a949e66d29133192e49e2823cf19258f49846ff4ff19c8a19046cf8d9b1e763fc47304b7f96fe4b1a6a8cdfd174e199c5c68d45256235446ba9046a56b32b473b8eab23b1411e6fe8edd0cce40e473591470afa411a578cdfd1dba344409d937f1aba071c7c98af10cce2e9c5ad8b1d1cd63f2c6f68c7d1bb64ad27b0cc15182641625c6cca117192e468728b9102763d826bfcd7f25da31b48aa8ddb13c61e5c60187971bb64bb45c88c6d22aa395c6258f2f23f23ccc7254e578f2e278c6ed92ed18da455472b91b11cf20cb49998f2f23f23d0a72bc79713c6376c5c88c6d1cae368c3cb89e31bb631b465491f91e5e4ccc1968e791839395e30693331e5e47e472b8e511e66346496291a8980740a45c88c6d1806403c8fc8f2f21d20f0c8c68f1d090a3aec877918920ce334c20e8f391af21bac8718db717ca34342409226a1d337f46368b911806403c8f8928919a63aec20e8ed11e723c746bc90e89aff31cc3c28e8318da35fc14190249aff31cc3c28e8318da48ac8124e9f9bfa2e7c3bc8e9e961736ac1418f7aa70f47c46564c039e66392a8fcd1f90786463460151f9a3f2071c9c351f9a01e47e478e8dfd1a222e4409d8c610fc23ce4679841d161637bc6564c09981235fc60a9058a3f33b4420e91f1195932a672b8e5120b13d0e5c88f331c9546367708d3f2319300e6fe8ca1201e3c746308f7d1e72334c20e518da0523b44770841d1af232b45c38f4aa5a70ed46fe4edd921637f261bca051bf940a616a8dfc994312b46fe4d1181e637f267bca791bf948a60b58dfc97d31ec46fecdfd17d210747688ed90c8239dc9148f9f19ed35665918d58995f419c64a511792922f6c88b4ec785c626242e58ec717e1304692e8c2f22092ebe6d0865119a93826843935698e731cc20e8ed11c123b643208e771d5643bc5d78c11195e34446509029186e3b746d08db7180a45745f98e4125a64632608d06717c932be6888ca1205230dc6268edd1b4236dc6578c1118063d0c8ae4ca198e610747688e091db2190473b8ca1186e3b746f58ca923f2474c6f68d531a7247fa650cef721da4192688cc73083a3b447048ed90c8239dc75590ef1a2140a661b814d019a40a2654cc37189a354c8ff8edd1b4231cc20e8ed11c123b643208e771d5632a465790e51942327c83292891c9649cc8768f3319aa2b3c76d8fa71a3e378c28f8f1d1e22082c8e98f611f3d354e5d78c73083a3b447048ed90c8239dc75590ef20ce2f9461b8edd0e4636846db8e31989a06e47058c05069238c276eccaf1952492461b8c531b6e2ebc639841d1da2382476c86411cee3aac87790652512419c8768be5189a49cc7cf8edd180a354c8e98ef7192e38dc6c08e889aa732a46578bad1aa549ce5d78c73083a3b447048ed90c8239dc75590ef20ce2f949398c3798e6) (q (ReplayFast.packedGroup 6 0x40245c48f1f24724bd43f08ba3195a32cc5be8bcd208e2d449ab4b89a6de39267008c1518263dc291ad2f5195a3c7c91c8d1999663bec5d187e119fa4d5c5a890469c8f37bc8ab8d211d754bd678f9239263633847be8def25ea3df45528b2d166638f459b8b351c8e18449b74e479c8e30546098d19246a392297ac61117c94c6e78f923926364bd45c48b8719de338498d92f51ca23aac73b86411db23c7c91c8d0b1e66409a677cdcb19de3b940058ca9154a477c5fd8e4699df33bc8b852f5a6ae32b478f8cd3247232cc5cb8b690fc232a46fc92f526fe2d445b18d5d1726411c6d092311b422a9497a8df9189a38a48c58bd0a463372c2be923117b246ac3c2917f223d46ae5528bfb23be2f4298dcf1f247232a4552931b25b62f446858f3326362a9496d8bd1230a46ac6268dbb1b42409c6e5916b0fc22e8c78f8acf1db64d5c74081c715e22e328b5d16b19a931f66d7879718f92eb677b86411ced38de1ed90469e2315cc9368e6a99df15cc6774ee59e6636846268dbb22d63352799c6c10ca24392685d17125664d5a677c6bf24da3e22813cda119663c7c7058acf1e1a3b6c8138775193a49dc6779356a04f409c78f93571d024dfc95485ef1aba3b843cb8d1e99df4aa47704bd197a232cc5a8935697a32f448d6517f9bba31f46ed8f88a5eb3c7c6698d1d16c631948624ca99e3e48e47be85a519a632a468e8c9122e132a678f92390b4a3df46548f1f24723df465992f5029a03348d68bd116a24d5a97acda11e3e48e47be8df9189a335400587751d7a4bd478f923919662d449ab52f5972649fc6db92f4995332a48b84bd1995a1f845d18cb3208e33f477d4b519aea4dfa97acc0525e943b6876906499233c7c6698be7195248e2659c13b26ad300e5798640a21b1bac88c508799c23254242906715e643bc3208e771d5531c644e8c9711723c946388ea1210e16b42618e189e4b3c7c2388e8096173d043c28e791e3e2c2c8138e831d0148463e788511c1143a678f8b3319a645b48bc4f439e3e3d0c91c90e91b962a9458a8ce12422270c9148f251d3a39149ab8ba707863a045c6847119a6491c8868f1f19a6491c7408471192e313c6d08c031b42313c78f8cd3248e2a945758ae917c22f7c9b3832d201e3c346c98cd5220a49e46178cb2980717443068ced1fea2974878510da21a270c58a922924220cc4601510da21a3cec8ea8c91065a39e45a883311549324664883311ded44364e18b6f1ad645b42aa932f221a17e45e850f1a1fa43c29b3c471192e33b47fa864b14ba3864831500f9b4211c44b88e6f1db62f8c2f78fa69e87372c5528b150e823d0c2be83db208e32b45d18b8d07864d5a580cba3171a0f0c9ab4f43a6ae372c3a08de7154a3c7c5b78b9f253e39ac5cd8f43195a411c8cdc6ed233542567908baf212943a65528f1f22e243a46e589c3154a45c41988dcb162a33845b792291602403c6f684d7116e272c5599367208e3b646568b8b170e2edc8bf8af319de342c770500f954a2c546e5922916de2c048b89255201e47547559180a1d348e49ab8b052345342e7258f1f192e05a41718d0b189643a479989709a173aec8c04cef9a7e35cc677517f8dd62a92648d2a10dd62bca577cf1f15dd403e5529255201e2c549148b6f16020cc46488ebb2301392e78f87ef1d0132e678f8be7031a02748728cd2a0330f0c9584c91989e2f845ef8f1f1b023a0446693130f0e3d04648800b220a497461792792031324e627838d19264bbc3c38f411cf23244005832d220a3fd46678cb920c5403e5b78b01162a48a48078d9f23020cc475d500fa3aa3aac8c04b01962a2c043e38bd0a6cf190473b9367201e3cec72553678c8239dc7558aa51f624602807ceab21de36ec6cf906520ce43b464a8ef695df0a847404c91831a02748315229908e480a7f8d06521da3a747258d5b1b3e3fc479d92fd23012c6e78f81a716352dfe6b58f3b16fd48ee725923b1e7537f65658e6a99eb325c0b48c3919d935ee552806b19ea35ea871c6db1d75413e8b88c73004a49825e1cf1f1d0248ac2f78e08a6270a8487a4b8f8412235c823523ba4763b745f2523ba1de419a76ecb6d1dba4604264923a9dbb11147d88d5b221d456e8ad8be496f347548eb8d3699ef33dc5bc521b9dba486a8e6ccf723993a8e67b8ea2986f30dc5c74c7398e64c4a7d2cc371f492d2e67b8b4aa29f3b746ba8ba30786453c5e1904e9ed33b745e14f8d97d23e32672ccf719c948c676e9230a5a74b4c7b44fc59dba3f128ebccf723ad48e66399238a05340a48715285a50a37f2600ccf718013b3667b8ecca14b33dc85251bf986e46fa8bcccf722f138ce7198dfca65f4cbc6fe4b0d961a37f2923cc73248d496e92d8dfca5cb40a49725265a0524992958d2b11bf942e685c8dfca5534aa46fe52b3a56637f28d1d1a31bf94c3e76e930e98c331846fe536ba4524daa903d029240d46566399194a6ff4dfc6fe4be798e62f9a973d22925cd494e67b9252a64b31cc99252639dba498a620ccf718814bfe63992fea5fb33dc97e525f97d2497a991ccf7264545b6639916ca53f3b7494f4fd598e63f5268ecc731a3934066398d009fb340a47ec4f1399ee3c4a91dccf7247547968f28dfca4072fa49014e7d9cfa37f2917d22f1bf948169028dfca523) (ReplayFast.packedGroup 6 0x491e95d8cad1e3e334c92391712466372c6899047197237b49488b271ace2cdc95d8cd31e3e491c8b892331b96344c9308b2718e63e7c73b86411bda495465c8cad208e4a4474090ef20ca419c5984b3798022dcc7898b4b04f24602593ce9d257632e4669924722e232b478f92331b96344c82392911c8a475479d8f9f1bb23bdc74090ef1b9641948338f4316634c145f24dd9a1de40246b48b6b26ae42e418e8aa5165634846ec52919d563bec76691d4a46748cc9488cd299673c7c6599239166211846e58b2724662cda593cf1f196648e45938f2517992c9e6708b271cee190476c8b310432338c6e98f1f196648e46da8f1f196648e464b8e6f0c5618349bf8ce1164e39dc3208ed91662086467184611b963c7c93b902512da47dc3cb8fb916c536d67fb80e11d013ee66da8fb8a6ff2cc46708b271cee190476c8ee126ae0c0c9544b31964e2cc49bf91d519c239dc3208ed91c7a32b47bb908b208e44946a68e3d179a422c5c98dab224a32b48238f771e3e32cc91c8f25166e37e45938b3126fe47546708e770c823b6476891230b5a1acc89b51238d663864891860d2162399c9ab8e81038e3cdc8a68ce31bb626bc41f8eed1e5a30dc13382f32302438c6794d4d9dc227cc2e985151a9a3ab45e78f891f4a2c9413c8bdd0216442c5c28b5d16b616ac6888b131671422e7bb908b19c22c9c73b86411db23ddc92d8ee11c7a2f0472b8f1f196648e45e68f25166e37e43cb8e8114ba3a0c7388c32a117372c7f193569eef38f46698b2716624dfc8ea916d224a2f045d48bc51cae334c5938b3126fe47548b68dcb1e3e32cc91c8bcd1e4a2cdc6fc8cad1cee19046e693571eae2974619832d12e23b6c7418ddb1eed44966e58e3d195a2e4c9ab8f57172e2f346d58f1f196648e47928b371bf2373444e912509862d94915908b187a42f473790c11e6e30cc6e78c8111064b8c6384bcda2e24acc9ab4b3799a63c7c6599239248e45c495993569c7b38f458e85a5171a2e9c9ab4e3d965a2ccc71e8b37166a2cc47e591570a223aea659d2bb164e2cc49bf91d519c232cc5d187e123d62f347358209208e32b47be8e4722ae359475d4b3199c22c9c73b86411db23c7c59893571d0248d45b18ba7038e47546d18c6116622d8c78f8e81189648448f18b3116c6312c6d18f1f1d0239e46db8c7ea3c70cb48f193670f0d318691c8cb30fc231845bd8bcd22562d447708e6b1aba411c6f68857195a372c7be915718fa1e5c2e58efb0b5a433c6a39237130638247958ce2a3c7312c4e791e3190a2c3a598cb9726ad42d65d18b7b023a39aa593cb271d564a22593d2bb1e3e2c9c91c8cb317463df43f08cad216a37545a8904719fa3e7a85acf1f1d012c9e95d8b27090a3bdc6258f1f1d02484485a87871cf20cb49b350b5a5762c9c2428ef718962bbc85a8db721ed2c9e8b892b326ad419687790e720ce41945938c571e4d2cae5958b31227948c66208d369eef1e5c6708ed915e63ddc7708aa511fe3b248a1912b21c646b25fdc8d71e052e861048ba11869477e3cb8b0a9bb337647e54f4b9a7e07b46bc8f4a995331d474d4c7fa1ee31fc87d501b97be2f8480d4ee58a323a0a60ccaed183243ba8b3c3c31da2107478f8c911a2649945fa91a317263b846f19167247148d691a8b629833306475550279d6a2f92685c93b0bb63b147974cef9396411a5bec20b1e5d2e2662c90c89d3b3a7495d4c19a01a39da5dccee11e393c86602870317d536465498d011e5d2ebe9b48baea26307c47118ad9180a313462988412262362c6c88f0718b231e25d7d0e11ebe468c8d453699b424da45d78f21177131e62ae844f20c538de2be8e369f2313f45bb8d50a53f2e8c333929e9fc72e9c6ba86ed20914b96768841d1bb6146430b92e4a45f34ec9174fe79fce30f47f1531d9e862f925facd712031405629b8c4904ea360480a8bf517e643ec3c383b31cf244cc62c849520ba326c38d931d1f21405629b8c4904ea360474c901515b207c48af88cd18b231e27b8c66724da2e8c7354c458dd62f926c1cd831936311260dc73d06163f9a98dce9b18ee319466c523796e248da669cf1f19a534664a4923697c73c949239226a40f4cc487ed0e1171e31d27bacc751e5e43847628e7d1c05339e6738ca71ee948d691a937f15de32e478f8e8121db367c6278c9721da367c627832d1cf236dc87b50eda6ce3fd43c38c8521e94dfe9ab8f1f26fe3aec876915719a62a946ec90ef201248d465c8c4f172e2da45b18df91b423c9487e8aa5189e314c196900f23ce364c308909f180a39228c6cc4f18a6100c3258ced065a403c6c9909ea1db43b46d0917125664d5a876d2351972313c78f9357172e3a045b18f25192e43b46ed918d1fea4d9c64085ad1d4146364b88e6f201e3b6c6d58ea10bde4092876d235172e2d8c7928f1f1d023384876937f1dee39dc3208ed91972313c64b90fd172e2d8c78f8e810ef248d465c8e6f201e36bc6d58ee1231a409469f920723dd43f67fa8ced26ce29742e890fd1c114b966e592e51dc14dfe24293571e3e338436d85111bde35ec6698f1f172e3a0491a8cb916c64dfc5a88f251aba49845f152f59e4e342291ad2350dd63c7c91c92f5195a3464877931b20ce2f92724ce49183630647b85235a6362a9491a90ef1bb2))) (q (ReplayFast.packedGroup 6 0x460c6de8f3b226a2bca604ccad253e3e7c73b864126ae3b64579919b25ca185c5c991ef154a30246d38eb69a132e8c9364ca7a4722bcc8b88667216a3cea936d17124da47e473590b516e247547cf51a1a6863c7c6e98667234248e2942cd811e3e314c5ad8c471b3e4a145e08ca70f0e3d04899800b0f0a33546de8d09180a382c82e8dcb193a325c9ab900d2472466c6ed86671e122e4a684cb5b1b3e311c6538f410016441466a8c2f1b7a39e41968785025e1e1c9428bc11e3e34246e590ed254248e49ab900d0cce466c6ed8f091e022e4c6148c9d24fd43b695d8c471b3e4a145e08ca71a12372c5ad8cb31e3e338457986411cee3aac7cf931d195a4a7c91c90ed1d014c768668e5126394a7e94f909e9a134aec5ad8f410016441466a8c2f1b7a39e41968cb31e3e338458591df2666200c78e8af324723b8432092051cee3ad46848eab1f3e2f947938b190336480a653d2851782367c6238db721ed427e71b90471fc64d5a94acc050e06427c94a519b9aea466a5e0cf1f139e3a02942d2bb250a2f04653917126ae35c46598f1f19c22e9c995923923f2406455290f516362bcc3208e771d563e7c8668fc51bfe3dba87ad35722e235c478f932b247247e480c8aa5234637249549285193a329c7408d9f188e2d6c6298d81196643d43c383b31e8239e4716913317fe47d482c8f872112002c24a901d181630347319105030a36cc8808ee10aea370c78e8c871b6e3ac287acf1f1d02367c6238db718fd4cae9428c9d194e3c7c7408d9f188e2d6c577932b21ea39542ba8c851fea0cb4786909b1d92440488252859c123c7c7408d9f188e2d6c9429239192e2bbc52e8ff5065a39e46db8c7ea50b4d5c5d38e091e3e3a048b88d71196633848fc91a3255240646e4884b15962a949428b93219a46147558efb1dc239dc5b88d190c8239ac6718af324da15bc4ae8b1b1b96172c4b6840f1e163b3c7b14b0b8a322c2a806cf1f1d023a847bd85ef1b563822574cf1f19c23a049ab886915d23d2c8064ae9a57639dc77b8b0515d22ddc8ff8ed3163a35427b4d2850e9a3da25c3cb87171634fc0078ffe9fef479c1964def9bde455c75d90e596d635a40da90e4a4f73d2c94451919e3e3a0461c9343192e05a48c88e091b5649ec0b487850b5a39bc78d91c91fee320c7b1527b9d42321c6408ff70c1a25c48e4927aa46348c48ea500d9dc24032672c11d19c939ee7708e39172536b66d68e7a9c73082492d5343a6ae4aec5ad8f1f242248e47b28dcb26864aec78f9211247237b45d186671c7239ac5bd8b7116ce3a045dd89cf1b46451478f9211247237b45d186671c7239ac5bd8b671fc62eec3c38cbb25763c7c90892391bda2e8c3338e391cd62dc45bd8bbb2466334c68e91d51f3d32ee55291f51ec232ec5c991ed1e663d9c95a51459caa3e7c77d91d5219a34746695343a3d63c7c90892391bda38e49234f6597760a0c17d8e0896b72eec68e8f3319a532ee5dd8da31b02369c64e8cbb17fe398c82c4e39a5763c7c908923917762e7471c8b5b16e22dec7b2865123aa3e7a71cd2bb1e3e484491c8ded1fc6199c5d18bbb1f5238e49a192bb1c7237b478f92112472199c5d18fa9173a3f8c5dd8b1d24663d946568651208e475420b8f9ea68747c46698cad1a3a411c8ea84171f3d38e66f68f1f242248e43338ba31f523f8c6a28d6b161a38e458e9233236e32b48238417214a45149a14e399bda3c7c90892390cce2e8c7d491f1195a411c20b8bdb214a38e413c8efb22792be65948ed1083a32cc57c8c0315d52ca6575864115f23b62575cb2f1cee3aaa597cb2f15d62ca489e4f939f26190457b91651da210746598af29f272cac73b8eaaa2cb45947c94b2b95d22caa919cb1d17763c7c9089239078632847b286670506372a5ddcf1f242248e48b891f9177648cc8c28bf526ad48ce95d8cad19c22eec76c86411cee45c49198f9e97774aec78f9211247245c48fc8ded177632b47a18bbb195a48cc8b84f4399ca3d0c95d8cb319c232e45798f1f242248e45d18cad19a63b448fc8ded19223404862884b1596372c6ea92851cba39ac6b890471bca018c5ec8b6716ee2f4c6718f891df225743a48d5b1ac63bb492a8d3708c63bd42ba8b1b20464b5a92acf9f25753d0e8ea8f9e99734aec3208e771f3d33965d18b7b19ca42d461a81ff17b64a1482352339e3e484491c91f91bda2e8c7e290471ed24a1259acacb23464d5a5ddd1711e3e484491c91f926ae2fd48f852479746199c7355211a42245c49238bbb166a48cc6e58cb91bda32cc6708f431cee47543208d6724aa2bcc9828b7916da443c6de918926d605a45998b2d189633c49848db722e6461c5f2536b9d764dac9ab831d1c8d33c68c390e718af315c67850e5863a37d2982cefb25763d0c73b86412466372c6f68cb923aa49546f592471e3e455c8668e5117ca4d5c74090b9260a3bd27a1d2bb1f3e4aec9238eab1ca243348ab8bb717762cd49198dcb1bda3d0c5f2936b1dee36dc8728aef1b02314492390cd1b4e32743818c0526764aac5f984e11cd231bc93c8786a1cb43946608aef18a2379c78f8c970e06301472d8c6b065a38d473c8bf31cd14dae6a18d6926ae35c4582831d26d63f3c77c912b0e922c0c5b09113207a45242f54d13a5763b346ec91d51ded) (q (ReplayFast.packedGroup 6 0x3c9490890651896394458a8f1f173a48e462892111e4a476c1968e211e4225c476d860d22da334c61691d924f230a46c48d931c323a047d385ef19852c566db8f5a9ca3372c625916d19a639448328aa517ca2c544e18b05171a2e9c9ab4c4ba0ca372c6258dcb166643a47758cad23d6411c7f1935698972a947199180a3d74aec58d8f131de92e7695d8b1b196633845ce8c3915e6190473b8ef716a63aac877900915f23e4c6e391eb1bc635946908fcb163a46dc625910b171e46246564b9da6ae4aec6e38b1b23d633845ce8b8f195a4c1c6a28b1d1c8e455c8ff8eba9a8b4aec58d8b9d171e32b49838f1f1d02371c8f58cb319c235147558ebb1df639dc8ff92e70c8234647238b011a6e3b645798dd31b3a338c4ae93429a8b462465653079746353c6b28ebb22ae2c741e1901907aa2e325ced2bb1e3e3a046598ce116362e746b28ef71cee19045798ef524c63b64671895d0ade3aec6ad928926874d0c972900d1b6e4c1a60dcc0518352e7695d8dc7163647ac6b58cb319c2442c5ce892f0cce4cbc6e58c4b1cee190476c8af3257614644c48dc7163647ac8878dbd221635ac5d18d45161a3c7c7409343125e2b2c0ff932f17b647fc5cd81bf1dee3aec77a904916f23c0c4349379208e44543c28cad06be3c6c5f890cc97b72e8c9a18c3525524ac44ab8bdb1dc235d477d915120863b1c8664c4ba5762c6c77b8f9f23fe29ec6fa4b9da57635145d18dc7163647ac7358fa923fe2e745cd8bdb1d763bd46048957195a46dc823809320912da676d8012a22f2e8c61a8e6b222e442a58dd2bb1966338458d8af30c8239dc7cf8c4b16d13d367a6901a98973a745528f1f189648e49428e451966338458d8af31e763c74653934326ae0f0c74091a31b6e23348b88da3178243e47a091df245635fc7708e391c052da65b48bc119112da674e8b691e8232cc6708b1b15e619049428e451e763c7c62592391cee3aac8668cad171e475c7308d9b1e3a329c9a18c8923be48ac73d4b699d3a32cc6708b1b15e619049428e451e763c7c62592391cee3aac8668cad171e475c7308d9b19a64d5c5b485751b6e43e2625cc4b15de48446539333065a39e478f8e3f23fa312c5779211194e4ccc1968e791b4636dc87b51fd991236dc8fe8e8099133a749428e451966338458d8af31e7645c46b38b6d0c8239dc75590cd19a6413c6b78b4b262138fe95d8cb319c22c6c57986411cee3e7a58dcca71e3e2c6c9a18e3f19122c2c8b891f926ae42d456591a29c7f48e462593331c7e32246db8b0b22e2315c58d8f1f21ee43ac6c38d8d1df643346568ce518ae3bec8668da719122c2c8b893431636329c6c08c9726662d9494a832d172600947514ce5a47247e46724da7972e4d5a644d2bb18ae4a148ea8f9e96174d0c653898916363c7c6d185191616403474087851e3636dc6444c57994e262458d8f1f2686315c6d185191616403474087851e3636dc6444c5796363c7c8b88c571b4e48e48fc90e7154a2fd49ab50e7a2e23c7c58d8c571b4e48e47b490e71959322687c8c891ce5315e9ab928518ae334c8b88cad183a468478f8f692472312c58d9343194e4ccc4b88b6924da3d248b88cd3250a4a4492d8489209e0a548ea8eab24f54a466569285208e4a448324f499dc20b8c7a4526d9d3a334c5b491711ae22e9c78f8cad1ed248e46258b1b2686329c9998971250a4aa48958dc910963d24770935f209e31cc8249260a3433a748b88ce11db24d7c3208b6d209e359c5a58d6f1cee3aac9884f499312103c2e58f489ed32e8c8fc8fc51ed2411a60ecf1f154a43ac625923923f22fd49ab50eb8aa22c6c78f90ea98af45c458d8f1f21ce154462b90eb9cd223347404c57954a3c7c625923923f22fd49ab50e796662cb487390eb18ad2c2e58d8ca71b462c2a653ce9d2576372c9428d811c8a32cc78f8ce12686329c60e8dcb194e4684942926d23aa372c65391a124da199c5d18de710ae4d5c5bd919b1cd62e74852885716f64c3c6f28f1f250a329c7408cb319c239dc3208af31db234246d1866726864a7c9189263195a15d44348ce3237e25746ed909303a64032852cefb181232b482390a51dd609e42aa915a983b48e464b8c4b183a312c6539343250a32cc6708e770c822bcc950832d1cf23c2477d92311b3636dc87b4c1d9d563e7c6d38c1d1d3a312c6598ce118823c2457986411cc2366c6db90f6983b3cec57992a102d218344b88f4720ca395460e8d87268d369e6258c972686360478f87871cf244cc1968ff519da061482e8e811b4e29748314f099e124d5c78f915526862da485990649e1346246564c0999422c748ab526da576372c7558f9f263a4a7c6564ca7a50a3c7c5778bc11a1248e28d0d1a118924d0c6c08cb31e3e338465391a118924a146598ce11a12368c8d890f70e2e2bcc3208e771d564192653d239192e4a546c38e5521ee1c5c57986411cee3aac8324d09a576199c68451a1a57631249a192851e3e1e1c73c832d23423a749428e4519663c7c6708de315de2c6c9928ca6a34346848ed926d2472368c684526da57639e41968c4926864a1478f91a123b648e45d1926d25763c7c9a18c491cf20cb48ed9239234238b40098f410f0a1e1c8998c051b0232cc670900d1bb6302474e8c49250a39146598ce11e12) (ReplayFast.packedGroup 6 0x4aec6b88f1f1d02392c0b48c971c8a2eec8b88b1b19da3fe46278a5d180237fa764d2bb163635c475d8ef71c9605a464b8e45177645c459e8ef51d924aec6b88b1b1dea3bdc75d8f1f1d02356c7258169192e39145dd831b1b6e4d7406e8ec319da3fe46278a5d23aa31cc8c48cd29d934334764931119a60cb46b78ced189e47526b8d3571e3e3a047258169192e39145dd917119c235a418e8dd91cee190476c92a9217235c47708ced1ff22d9c52e8d211c1235ec6d9911f8d66447a6b8c9711e8e39148b89357063a35c46ad8e4b02d24ac46e48db71f65376695d8eab1c8a45c46ec8f9e9ae739148b88d73170e334c6568c73209e496c8f74d5b9ab62e5c9ab4d5ba5762c6c6ad8ef51c8a45c49ab8d711bb635a418e90b91f9e372c95d8d5b1c8a45c49ab831d255233842078ee11db2190473b8f9e9b97372c67791f11959356e95d8ddb1c9605a47229171163633846ad93571c8a45c46b88ddb1636338473e8de11d7635a418e90b925a637bc9704de1a5762e9c6f08e4b1c8a2eec8b88b1b19c2376477b8e770c823b649448b1d0786459c866931d171a191c7ad830b1aa5356e6e58561081e356c6568d2b1dc23b643208e771d56376477b4d5ba5763c7c7408c971c8a2eec58d91551ab63bb478f91551e3239148b893571ae23a0464b8bbb063a43949698fcf208e37fc5e38a5d225630cc5828ff69ddb3bdc776800b1cde33b47fc8c4f14ba31cc8ea4eeda5763c7c8aa8e451636338477b8ebb1cee190476c8ed11dc23bb48f691d518e6413c92d9260a3db3c7c8aa8d5b23da39148b893571ae22eec6278d37189e39145dd8d991f3a335432f8803235934de69b87fd1ca649ec5e48b9316ca363466a8887100646b26add2bb192e39145dd91711636356c6b38d631ad23bdc75d906523aa34dc62791d31f3a0cb4737865f1e1a31bc689c80319a933be7229171156633ba8b3d2bb19c22c6c72291711bb23bdc73b86411db239f465691671a26411a722ce9d1c8a32cc78f8ce1173a312c6e58c391e7647549af8af31d5647fc91c93572322185c77085151bb63d2c94451ffa5762c6c77b8b7723fe3aac33392471c6e32b48ab8b05181130e69ab8cb319c230e457986411cee312c6e58f1f1e4a4aec5d38f9f1d564a7c3338cad193e455a792d2391e4a4aec78f8e811966338461c8af30c8239dc58d8ef71b422d6c6298c97189e3fd49b3832d201e3c346c98cd5220a4a5493c8c2f1f093fd695d8c4f192e32cc6708c3915e6190473b8f9f1d5636845ad8c4b0eea1744306910519da476c7fa931d199e43c261ccb5b1896372c78f8c3924ea3e9c3069357194248e4618cc9702d230c27d3d2751896372c78f93571f4e426465092389f4f30e49ab92751b422d6c6258dcb1e3e3e9c78f8c391d0249d480686171bb62d6c6258dcb163617bc7048c9d24fe37748c69239253e2ba49c34fa79f4e3b6c6509239189e25c467a4ca1a53e199c65691f1163a0f0c6505275a01a2d6c78f9275201a4d5c30b8b1b19c22cac7558ebb1cee47fc32092a920252cae95d8c4b1b962c6c6708b2b20ca2a9458e83c325ca3e4476c8baca4eb48e464b816924ea3a0480790999b42313c5ad900d192e05a493a832d1e1a33548828c2f2132183461c8c531896364c94a92791e01403661c8da116b6312c6e58f1f201a1e142d68f1b1d024d5c6db935d06363bec86691912472466c5c98c9d1b5649fc8e4864b1f653bee78f8c3916b636848068e810f0a3c6c6db935d12ba2c6c6708eab1d763bec73b86411db2338c6258f1f2322354c91c91ff246d312e95d8b9d163632cc78f8ce118963e4c77b8ebb1cee4754877864116b636848048ed915e630e48068e810f0a001c8678f1b1e1a260c7058ef51b6e2624597935d1f660c6c4ae835f1c92338c7df8dbd24bd3e4e74e8cb319c23e4c5798b9d1c8a3cec6d08b5b210d3e4e6db898918723e4c6258de11bd63c7c74093571eca2c14638923923fe4ac49548d5d1aea375c80280dd1e36433c5e15005a6ba3ecc18d871b05c60d7c7b091f51dc245dc8024f93a6ae3a746db8b9d1c8a32cc6708f651f263d946db8c4b1e3e30e44c48c7124722e7c8f38d7b000e2f0a7c9cf9315f22bcc3208f3b1cee368475590ef2496402468d8fcb0472400a5e1cbc31d4131c661c8f651e3e3a046258c9718e245645e14b9f98722ddc8ff8b9f1a42353c6ad912b201a37249b04c4b9d3a2e747228cb319c2278c28c8af31e7636848435267980a0d245f55087a57632cc6708af30c8239dc7558b1b1dee36dc9258d1b210e4a2268dcc05189a0d249338d1aa497221c0dc8803249632527cecc97189e22747ce4b9da5762c6c6598f1f19c22e7491c8f25189635e4640851917722bcc3208e771d563bdc9088dbd2646481490f91c5192948469088db7244e487c64a4d799af2312c65991e51b6e3bec8778f1f173a48e4625889d1e4a325c9088e851b6e2cb49028caf19a636f45f14e859a1a487c64a8c5109023a128f2cbb91903312c78f8b9d24723c9464b92111d024d5c6388bc3190239bc6194bb98f2e14645dc4d79a5762c6c77a521fa1de419a625d357196633846258eab1cee19045798ed91b962c6c75d8d6516e6487c78f8b9d24723bec8c8812525ca185c8f88ee1195a35e48f290469897372c78f8b9d2472)))) (q (q (ReplayFast.packedGroup 6 0x2e5c74e91c718863e1c72a8c7f1bc64324954901916a23ce46ae8e03193a447a8e3cb6d174e390478e8da3238e378c4e7820b16a249ca8e3cc4917c22f7c72a87871cf238b482d832d002613848ed934d1e5e32c409d8857248d4d2e13a8c491b462a948348cdb1d3a4bb46218c191d32395463f8ab71a5945968348cdb1db2190473b8ef69cd33b1473b8cab1dee3a745b68dd9174e3c3c4668e691bc60a8480c91651e5d39a65d3827518922f845ef8e690f0e39e4716905b065a004c27091db26964d347978f1d238e04ec7884fe19cee3e7a7c3cbe117be41a466d8ed90c821e1c1d98e2d20b641847c3801309c23f846de8c2b185e4ca47e88e609d332a9413a8c49180a2f845ef87871c5a416c00984e1269a3a644d184471a1a4b647198f5e9c8331246d18e41127613847a68e54a5432a948348cdb1db2190473b8ef71da63e7a66fccdf25413b4e60c906919b63b643208e771d563b4c5f28ff11f623432939cf0f1e5e49cc90550f9988624ec2a8916d21f24c8418d90b31cf212549ae851921f943e649d85511b4641848c987870676146487c8bf926b93b4646b8ed0a6bf498c7215165a4e635d48b74c45a0ce3112769d06919b63b643208e771d5643bc8334ed18412482a5feccdb1db2190473b8f9e9d63310c7975337a66e41a48325085980a360438b853718fe1e1c1d98e791c5a4d1c842849500263ac45fe8e9898333b4460c52bb9da64aea81dd165207545ee768917a9d3b3b449af8e9ca4a7494c95d51cb9652472a8a4cb29229145468b29150a28f45948a35139a2ca44e279ccb1b1e713b667688ed89def3bdc95d4e439636390a78eced11e393f2e8b28b291f9539867308e9ca2532ca48944f9f9f3e4aea816d165165240b25fec95d17f9492e76892bb19b63b643208e771ded49267978c4319b132c68c990e118da4552655ccab196249225c4c00b17121dd2832ced119b63b6432090651cee3aaa99bced1154a4cdc6f1924b19c230c476892bb266e492c6708dc120d2336c76c864120363134602814d1d7a002c694904d0cbe23046c48da1249239dc99a8f9f17323aca80dced1249641a466d8ed90c8239dc75590ef195d30c66378e6f18623b4480d90cf18de3c6c8348cdb1db2190490a8eb5154a378c5f08c531b42382c2428b0517363c746ed8f7b1b26341c74a8c4d180a1c6c9554e959b6e3a5464a4e0b9da2368480d8e2318de452c8348cdb1db2190490a8eb5154a314c64a8c4d180a3af470590c71b7a3d7c9178d0c98633b14976848509fa3c746188f2e9d7b3b446028c4d18a63af48a58b991e42431c78e846d0db632a2621cf191962310c6ff4ddb9636376c30b90291a1933868ca84fd1bb23474976524b9da24aec8348cdb1db219049258b1b1da24cdc6f18c5319c236046238d9f1caa1e1c7a08e79192612546f6919524c6390c9a393391e3a04ec63b8dd918f21b0468e865117224d62925ce771f3d4ce62a881390ade3ac29a3c71b268d4cde76892bb20d2336c76c8641266e4ce49258e771f3d4ce699b8ed120d2336c76c8641267239dc755524b9da241a466d8ed90c82492c7688b1b154a2dac2428f1d0c8e31340a6934b15b207c471191711bda465473b924724c63aac9b491a91c8545c695d8dc11a52197c769524b9cee3aac8d65339a1de32ba8d4cb1b027246a46ec8f71255243846db8f3924964ce27e8c86900ee3f42814d0291e7145765bb8ba32071376676292eca66f314c99b8c05189a37646c08d9f22ba09d40a68c6f1e82452c9558c7f218e45c299bd2bb1da22c6c5528b1d20d2336c76c864119c24cdc6f691951cee486c5d18eab1f3e2f94700926316e246e47218e6b248e30d469d81ff0fc2105c6db90311e3a36f409c8d012552453c79c90472672438299bced120d2336c76c86411cee324c552933725762c6c7cf8eab1b3e2a9458e8b711a32390c92e8d9f188e304400587751e824bbc9928c110016348c7a087750fba367c6238d8118a632346478c59030a36dc7f78bf921f54c969928ec51e1e36dc63f525da0363804711819b24ba36f49018fb125e94cde99b8b97203235d46db8d9f188e3d049778c7f219232ac5be8c4324152df65be8e6ca2e3322c8644dd9a5763b448348cdb1db2190473b8ef69a034bb468093589927002c6378c119b3e311c60853379b3e311c629933723523b1474d8f2f18ce324a99bcd8115e63a6c63a8c97041639543c38e7922664174196933695e7360464d8ab725b23954722d3470f0d338676892bb20d2336c76c86411cee3bda659cd9f19252ca67688b28a2cb4594768ced11637107495d8b1b196633847228af30c8239dc6ec8ef69c8b39148b88b1b1e3e33846b8923923f2334c65690cd1d7635a45bb8e4717ea4d5a656d2bb1c8a45c478f8d7124722c6c6568f691d923bd478f8d7124722e8c722917123f22ddc59a8e6a9d03369462680cd22be2faa669caa51c8a45c478f8d71247247e45fa93569d9339148b8874d0cde411a6b8cb1b1ae23aec7648cd325763b246708b1b1ae23bdc73b86411db23c7c7408d5b1c9605a464b8e4517762a9418d8c01067603747618ced1ff23bd46278a5d23aa38246b98cf91b663b82600cdb726b9334e866914319a60cb46008f189d9335c458d8ec91d7647646698f19180239bc63790649803) (q (ReplayFast.packedGroup 6 0x341682493371a0a41248e690491b8e41a466d8ed90c822a9473b8eab24763e7a682c11d205a3cba8e6d1cd1d6935be8348cdb1db2190473b8ef6972b2e54824502d804a06949634b95972a41a45fe4f4da0d2336c76c86411cee3e7a7b6d06920c9443e13a8c4916da4cdc6b3906919b63b6432091d7221e39846de8d9b033a3db487d84e11e992e5699b8b6d1ace2e5499b8ecd004a4b1c9764b95969647ca63dcc7b20c1473699b906919b63b6432091cd1cee3aaa8f9d33720d2336c8f98b9525da35bc8165049a09241a45fe5049a092341474e933718a6311c6cf92b31e3a324c6f68b190e2e30145b8901517ce31fc84291f50f0d3416834924a97cf1c5c6cf8c4724922f9c2ed84a51a0a3c3c87b8c8d267d2c666498ded1b3e4cdc8348cdb1db2190458c8b711b222fd475a8b6f138648a473b8eab26223ec49a486031f954d265f4934897eb4acc78e8c4718a636045528bf524ca378c79c92ef05c61e1c73c9133065a2e5c9968f4e972f2e5c92490611a7205a46468e5a96e32e9c4af91a316e237f2649cc9320d24192649cc47266e2a946498bf51e82378c9774d919b2243846588be718e94b1e9638f18a09341248348bfc9cdf2f9c9765049a0923a7499b906919b63b643208e771dee39bc8aa8c771bda367c6238d8118a64cdc6f5906919b64bfc8128ded188e32cc01486a925de1e1c73c8c79194612547ba933926bd409674d902518ea498c721856f1a5a3d3c749871b1c89455678e8c7722a939be6cf8c471b022a9460c8c53266e37ac6498f411cde430c97791cb188e31dc5bf51cb9e3a472c3758aa4a397472c63f914b18ce32346458fa31fc24aaa8a5cf1d2296314c55290c9218e30146225049a0d2419266cce6b0e9a19bc8215085834e4212632d06115b145566f68e6b22aa37b47358c6519663362735cba316e21f845228e6aa04b063404e90249fc306147fd51559d3631d45f3915496ff367c97f8c92a66f41a466d8ed90c824cdc5bf8fe1209237b45e492531cee3aac7ec91491aca2dcc8858b4b16a64c448668b4316822d1481d8d6516e6442c5a991d71e064cbc53d8df5173640f48228b291c7541165919044a0772e9c997903b22a2434c5968d590bca2e6c69091071be945268348cdb1db2190473b91491f3d35665968b410bca35628a4caa5209237b45e491d720d2336c76c933716fe3f846b28b5316e6442c7ec8b1d265e29ec5818df5173640f48a48b231e062e9c3208e771d5643bc9298d0d23122d1482890449fb341a466d8ed90c8239dc7cf8dd920d2336c76c8641179241246f68fe11aca2dcc73b8eab1696494c7ec8fe1154a3bbc7f08bc916e641a466d8ed9266e2dfc5528b1d1aca41246f68f03221637345d48f3f1bda35945b9910b16a646dc97689571faa4c3c9ac4ba996e635946fa90431752290c5d04eef890a3c727ecd31104f24d647ea92ec97934cdc74e515d96a62c748ae4bc5978a2f247ec5049a0d241948348cdb1db2190473b8f9f20923f847778b7320d2336c76c933716fe2a9458e8bfb265e36fc7f08aa517f6121478e9069163a3bbc5b98cdb1db24cdc5bf932f160a41243208e771d5630648d68d0d09c238cc9548b9b1bb613f46f18aa5090a3c743238be117be301429b8f5b1e5e4d6c6219001258a0c6c66c4dbf9d8a2a942428f1d0c8e41a466d8ed90c8239dc7558c19235a34342708e332552378c27e8f5b1e5d31be7378c6ea553138455284851e3a191c5b98d651b8237d495d92a91b7e29ec1fb8f39221214dc6de8fe70efa2b64009908d15f6386c7a3831b1cfe464a5fdcaa51fc212146ec904920d2336c76c8aa51fc23bbc5b9933716fe359478e8bfb207236f47898ba9221140e681c90691fc23bbc5a98cdb1db24cdc5bf8aa520923c745fd86411cee3aac6b2853725da2e548208f3f22da4b9c9ac9129235a2c0c28c90af16223efc5e284c31c0540e68348fe11dde2dcc66d8ed9266e2dfc55290491e3a2fec6b2910b1e062ea65a98b1d1e7e410c6fa8ba914f640e25fdc647154a359466d8ed90c822fec82192ed23e6082492d8f1916f63ff49318f391bfe36f47308e431b5e185c0968d9d18362da468f5049954a3f8460c8caea087336c5ca91f320852cb65968b45208635d4824513996e635945a98cdb236e44e48a380df208213f488b4eefa66e3a727f0d06920ca3f846f6933720d2336c76c864117be2f847778b3d1cee3a747698c4904ea3e7c8eb8e611b36067487d87871e8238b482d8335002613849a68ce69da741a466d8ed90c8239dc5528ed31f3d2cf65528be117be37b48348cdb1db219046d18e9d1cee306459e8c4904ea3e7c60291d71cc2067487d8787076638b474c905b00262e5c27083f71c6a3e1c6a18eb0967b2a946f6906919b63b643208e771d5648ec7cf4d43a4c6390c5528b1d1a8646dc5d18b6d19b62cf43ee8afb02723c743f08f7d1f5239ac20b895702762e54841910b208640b46a78685209548ee8348cdb1db248ea777ccdb1db2190473b8ef699cf38d46734b7b96f63c64777910f04124b1a7f0cfe125413ad68348cdb1db219045f28eb5215a3bc258cd06919b63b643208b1d16324dbc81352a1a0d241927f0d06919b63b643208fe125422a9499b906919b63b643208e69180a2a948b28da3189209d47208f1d2696) (ReplayFast.packedGroup 5 0x304e834906518263a745528deb17fa301c5528aed1db219046d08caf019a313429b8b990c8e3a043be8ad903e244c48a092d11c463ce47838bfd1b12362c9a94f079e0e46540078b6b217249945d751959cee3e7a6f5c4851e3936865528da11bd632bc783cbfd019a3c1c5cc4deb9bd62ddc8ca50b9a32a42e4737931a9e0f384c7835265a4ca33847b84b779bd62ddc6f68d1d0e4633849238cb0995f2bb476c8641242a32ba609cbfd182630547b08aa515da3b643209143202e3a746238d9f19363c747ab88cd18ee2a945768ed90c8248548048ba30fc244646368dd925663a7c09d8d7519fa45ba6eccba31bb229147358fc50e9a410a63bcc7717fa2a945768ed90c82485463680cd221931de63b8bfd1b0249e43c3931298ef4c6c79792b31d893d5e6d28bfd19363c746cf8c471b022a947ab8c7715e63a6c9248ba70fc23a7c09d8d7519fa482c9638f0ea493492493c820b1965405e73b8f9ea2872a945768ed90c8239dc77b4f619ec2450c80b90b70f0e3aec96d8d9f188e2d546c18db718fd4b6e5fe917b25b53aee75d924b21de4022636cc6d1b3e311c4e792ef07663d040059094a2332ff45768ed90c82485406686eb2231326e5fe8da51b3e311c6c08c0719363a4c3c39133268e41744d18f4e993736945fe8c9b1b3e311c6c08c07154a3d5c5c48e9b078631648d18bf51b22344c8704c59988e31646559061127632ce3c392ee98ef2a945768ed90c8248548048f5719564acc63b8e9b196633649244cab99563b147874d8397fa36946038c471b063b9c645902099372ff46d28c071b02311c64d802925de1e1c899905c98b336946c08cab18b224ec3c391b096772cec5fe4c1398262ff26d2cda517f9305660a8bfda0d22ff499b8f6d244e2dcc6b490691d6a3f2c690831d1d9a47cc5a58025208547ce8f992269d6b41a45fe8f6d244e2dcc99b8d6921724bb48f9902d1695489e9138eb51a5a336a913d06920c934b65528f6d266e42e46289069090a3c7474e86471a5a39bc91391db029a31ba66dd06919b63b643208c19154a3db499b8eb5217237046f5906919b63b643208b6b090a3c7474e8647263602e47b892bb26b234046cc8e30983339dc7cf4d2d98ee336c3f788df1a593ad675a8f6d154a30646574eb59d6a3db4834823906623f2a98dcc7526353db67b68d6f172a4cdc8248d051bda047401281a5205a482c79790b31e1d34166b78d05209241a466d8ed90c8230148878e771f3d34166b78b95266e412468291cd1bda00940d2902d24163c3c95090b3a1664acc78e51cda09247347a68aa52092371c8348cdb1db2190473b8eab2475))) (q (ReplayFast.packedGroup 4 0x35946098b3b154a2bb476c86411cee3aac5a591809b4b2cec77b8c13154a2bb476c86411cee3aac6d28dbd264646026d2cbfd1b4a37b464b8c0716da31443818f2115b207c48af8ec323b63fec6468c7a96db2a946578ef696e73bdc5b98c129acb3bdc6b28c129def41a45528aed1db2190477b8bfd18262cec5b68275154a2bb476c86411cee3aac7cf8d8124c631d48eb8c1317fa36946c092631e5e310c5b68275189240b49038ec5090245849338da315e631928ebd1d71cc206748b090e122f2460277bce771ded498e5fe8c131b022a945768ed90c8239dc7cf8b6d04ea3124603926318262ff413a8c49180e047476892070412235c1a4848122c2499c8b791c318c9498e8eb92631cc2390c6cd819d06161cf47074c65919a31926c0cbfd18262a945768ed90c8239dc7cf8b6d04ea31246c08c07205e49e43818bf315b21e1c5f590fb1b7a366c9948e6096db2cec6098aa515da3b643209215163a39dc7558f9f16da419c8c08be51b6e1bac97e8f8d1dba3c746b3819b1bda3b1468590f919be481a5b6cb3b18262a945768ed90c8239dc7558f9f16da485458e906723022f940a08f8d0dd633dc76e8d5503363c747308ded19623cbc2ed819d1c5541a68349064a40f481c6094d0b982637b48168d0b1d8a36b487c4d6b9ad6) (q (ReplayFast.packedGroup 3 0x304c59d8aa515da3b643208bfd169639dc755918097fb304c5fe92151f3e301c5529331240e32bc1a48c131dee2ff4240902d1d8a37b45db8db7090a2c0c5828f1d0a3236549388e03178a3ce2657caa5195e3bda90acef718263e7c5528aed1db2190490a90091e5e36f458e8c131ad635945b98ef7154a36f48858f9f1e5e457453d92ed09fa37d258ecb1d227136f677b8c1317fa2a947cf8f2f090a3c746de86470a6e37b4768933111ae04741048cb122de120442085191e6a36547df8df70c56094c4c18dff21923b6c7448ee49b7b36f45524f9f954a2bb476c86411cee36947cf4dbd995e3bda6d2cda516e6) (ReplayFast.packedGroup 0 0x8348d6516e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040040100000000000440000020000400000401000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040040100000000000440000020000400000401000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ _s 11 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
  exact peel_all [9,24,34,58,77,102,106,152,162,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b17,b29,b38,b51,b53,b76,b81,b87,b93,b102]) rfl
