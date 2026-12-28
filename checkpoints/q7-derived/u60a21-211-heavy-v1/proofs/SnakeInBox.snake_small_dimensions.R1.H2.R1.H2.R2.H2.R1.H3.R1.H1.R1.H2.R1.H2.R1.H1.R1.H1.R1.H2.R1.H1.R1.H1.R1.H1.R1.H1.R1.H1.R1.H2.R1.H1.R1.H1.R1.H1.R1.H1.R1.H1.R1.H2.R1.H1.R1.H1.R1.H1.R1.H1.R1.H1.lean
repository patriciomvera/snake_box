import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4292945)) (leaf 96217938911367)) (.fork (.fork (leaf 4424177) (leaf 109410601984131)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 445120127705)) (leaf 48933703852103)) (.fork (leaf 4325697) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 35736342749209)) (leaf 58006419)) (.fork (leaf 1134023806189555049689116655690) (leaf 58384695))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 53762445)) (leaf 67626341195803)) (.fork (leaf 4473315) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 55974555)) (leaf 48934106603603)) (.fork (leaf 62125695672361) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4260137) (leaf 4342101)) (leaf 599)) (.fork (leaf 96218744217647) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 87421577420827)) (leaf 4276521)) (.fork (leaf 4407767) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4538769) (leaf 1228113899115955198962762645616)) (leaf 35736342700049)) (.fork (leaf 80823433846787) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 136904298930391)) (leaf 29140078370853)) (.fork (leaf 4292909) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 53598585) (leaf 4571571)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4227405) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4522453)) (leaf 439079592649)) (.fork (leaf 140204578660475) (leaf 4571545))) (.fork (.fork (.fork (leaf 48453926946) (leaf 54843921)) (leaf 4301323)) (.fork (leaf 4260215) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 55531042054213)) (leaf 35736342749201)) (.fork (leaf 4334095) (leaf 53746059))) (.fork (.fork (.fork (leaf 4325659) (leaf 56302275)) (leaf 53331750412365)) (.fork (leaf 59928820162629) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 1178586625400023222798062420060)) (leaf 39035280089091)) (.fork (leaf 55761537) (leaf 4424081))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53332287348761)) (leaf 4325657)) (.fork (leaf 24740152582149) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 42280214599)) (leaf 62129453998121)) (.fork (.fork (leaf 4374801) (leaf 4456849)) (leaf 4276563))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 15971647750865510403)) (leaf 134705544077493)) (.fork (leaf 52212482138) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 57730333745221)) (leaf 62129454227497)) (.fork (leaf 127008828317795) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 51132458688581)) (leaf 463241732871)) (.fork (leaf 4432411) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 78624276406403)) (leaf 44535388905541)) (.fork (leaf 673482905652448238364382035976) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 53025075)) (leaf 70926889394241)) (.fork (leaf 53959077) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4358445)) (leaf 87421443301511)) (.fork (leaf 4235779) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1105924)) (leaf 56351433)) (.fork (leaf 54532587) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 53331750363153)) (leaf 52229017165851)) (.fork (leaf 42334217707533) (leaf 53002939))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1109271653573455062323789299776)) (leaf 841863303177095435342177665044)) (.fork (leaf 56482521) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 970595771292620742025836265480)) (leaf 955748349207967563039883952259)) (.fork (leaf 53332689936415) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 135805726941411)) (leaf 4506085)) (.fork (leaf 635) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 124807791796355)) (leaf 56171187)) (.fork (leaf 55528894341157) (leaf 4473289))) (.fork (.fork (.fork (leaf 54352341) (leaf 4268551)) (leaf 25839664226311)) (.fork (leaf 4497955) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 128107668906181)) (leaf 140200686117039)) (.fork (leaf 136904298930329) (leaf 4391245))) (.fork (.fork (.fork (leaf 55614063) (leaf 980510172086854270676569718796)) (leaf 85221614641283)) (.fork (leaf 35737416605737) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1158785629216065251710269030484)) (leaf 135805189939383)) (.fork (.fork (leaf 107211712913411) (leaf 47832447000599)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 53332287348821)) (leaf 111610833232003)) (.fork (leaf 4588027) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 66526963769429)) (leaf 4587989)) (.fork (leaf 464852542219) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4407775) (leaf 99509896421429)) (leaf 1129071441495734758279361364040)) (.fork (leaf 138003407855771) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 99517816152117)) (leaf 95111849811981)) (.fork (leaf 4227437) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4243781)) (leaf 4227333)) (.fork (leaf 136901614297269) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227369)) (leaf 1158785629363639204299945443412)) (.fork (leaf 1143928535577249675705230868558) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 40132468775) (leaf 1129071441495734758279226654792)) (leaf 35737416605713)) (.fork (leaf 4309265) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 673482904471784551806394269704)) (leaf 4407731)) (.fork (leaf 1119166711812874212685653246020) (leaf 5021748))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4407755)) (leaf 55056939)) (.fork (leaf 4506031) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 55630449)) (leaf 4530727)) (.fork (leaf 50601672770) (leaf 133))) (.fork (.fork (.fork (leaf 4342099) (leaf 130304812884013)) (leaf 119311307415701)) (.fork (leaf 52883652708) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 26)) (leaf 105015105675311)) (.fork (leaf 4522423) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4456857) (leaf 53331750412305)) (leaf 4440493)) (.fork (leaf 48856629288) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 469148033815)) (leaf 4358509)) (.fork (leaf 439213826761) (leaf 58384765))) (.fork (.fork (.fork (leaf 4587973) (leaf 458677773053)) (leaf 55827081)) (.fork (leaf 4571527) (leaf 57596769))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53332555735117)) (leaf 457066963705)) (.fork (leaf 54663675) (leaf 4325717))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 85221748859011)) (leaf 52231030431771)) (.fork (leaf 110511187435657) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1143928535577249675704961974350)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1247920940039705221736103870584) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4538779) (leaf 4309347)) (leaf 792339655980340863884071403552)) (.fork (leaf 458812007165) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 466060649233)) (leaf 40669405231)) (.fork (leaf 444985893593) (leaf 55777923))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4473303)) (leaf 871577492225609516479488393296)) (.fork (leaf 583) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 454113813233)) (leaf 436126442177)) (.fork (leaf 66527500738601) (leaf 4456897))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 931005867666333557036501762104)) (leaf 113811198828687)) (.fork (leaf 4210967) (leaf 48934106505287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 891386950410734484999266664520)) (leaf 464718308107)) (.fork (leaf 53205321) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 55040553)) (leaf 4596271)) (.fork (leaf 931005867408065628105368862776) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 67626072694811)) (leaf 45631544647683)) (.fork (leaf 4374789) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4391269) (leaf 437468783299)) (leaf 767577834835439091427274276886)) (.fork (leaf 68727329169461) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4374837)) (leaf 443509318355)) (.fork (leaf 575) (leaf 4276579))) (.fork (.fork (.fork (leaf 476933612333) (leaf 43433863536647)) (leaf 53582199)) (.fork (leaf 4243835) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 461630923525)) (leaf 4407799)) (.fork (leaf 120406926319643) (leaf 4276531))) (.fork (.fork (.fork (leaf 970605443289473469417939566600) (leaf 473711993635)) (leaf 38655893521)) (.fork (leaf 812149115899509316028228730888) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 95118829920301)) (leaf 4407759)) (.fork (.fork (leaf 4325683) (leaf 62129722695761)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 475054334761) (leaf 53331750395921)) (leaf 55958169)) (.fork (leaf 58384693) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4243717)) (leaf 846815667870933741150711365654)) (.fork (leaf 140203907735727) (leaf 4440517))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 69827109511223)) (leaf 136903762026697)) (.fork (leaf 55204413) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 43891023967)) (leaf 58384717)) (.fork (leaf 4227457) (leaf 681))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 48934106112023)) (leaf 123709890928845)) (.fork (leaf 16079734143533146123) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 46574649350)) (leaf 58384685)) (.fork (leaf 45636067449) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 119311441666201)) (leaf 57269049)) (.fork (leaf 132507057627309) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(endC h 25 true (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4374811)) (leaf 827006209981051255601953816590)) (.fork (leaf 4243837) (leaf 452771472107))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4563499)) (leaf 42336097181701)) (.fork (leaf 4407711) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 53286355050)) (leaf 1138976170883411369896697167948)) (.fork (leaf 70926889607261) (leaf 4227345))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 836910939368709853920291733522)) (leaf 4407803)) (.fork (leaf 1059748007188411278803332268172) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 451026428647)) (leaf 57088803)) (.fork (leaf 4276505) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4366867)) (leaf 473980461859)) (.fork (leaf 30238247673863) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53328528744465)) (leaf 4358529)) (.fork (leaf 31339638497305) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 135804116066455)) (leaf 136904835915977)) (.fork (leaf 615) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53385567)) (leaf 136905372803303)) (.fork (.fork (leaf 7194383321030331514884) (leaf 841863304062557166928214392852)) (leaf 58384727))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4571575)) (leaf 99513654485013)) (.fork (leaf 95117218521101) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 45099130993)) (leaf 4407783)) (.fork (leaf 137997233119323) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4440523) (leaf 120406926254107)) (leaf 125909315919971)) (.fork (leaf 48933703852101) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4506059)) (leaf 98416693764227)) (.fork (leaf 70927023349823) (leaf 4211015))) (.fork (.fork (.fork (leaf 435992208065) (leaf 53332287234073)) (leaf 56138415)) (.fork (leaf 473577759523) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 43435608825863)) (leaf 629)) (.fork (leaf 693292364427837485998026178580) (leaf 70926084186217))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 54499815)) (leaf 106115691372703)) (.fork (leaf 72019286728707) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 48934106603545)) (leaf 132507192058031)) (.fork (leaf 623) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4243787) (leaf 46734412161093)) (leaf 1153833264669796396540917596242)) (.fork (leaf 105015642808479) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 1138976170440675999679115264076)) (leaf 120407194820635)) (.fork (leaf 53330676293663) (leaf 4522487))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 455321920243)) (leaf 55433817)) (.fork (leaf 970605443289509498214958530568) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 85222151577731)) (leaf 45501833335)) (.fork (leaf 136905641205941) (leaf 56711925))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4555261)) (leaf 31339772813337)) (.fork (leaf 130) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 16084304263614980227)) (leaf 445254361817)) (.fork (leaf 4456905) (leaf 4571551))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 30239724199943)) (leaf 827006209390692394298373619726)) (.fork (leaf 950815326183454880137596502080) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 135805324288227)) (leaf 4227353)) (.fork (.fork (leaf 130307497500845) (leaf 55531042086981)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 70927023808609)) (leaf 926053502972486242928262037558)) (.fork (leaf 70927023825015) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1163730740281207899548793618518)) (leaf 693292364427837485998026178568)) (.fork (leaf 64328477483107) (leaf 53401953))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 18144022454287)) (leaf 139104127393965)) (.fork (leaf 37934560485379) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 762606125262424593148619816980)) (leaf 70926889607285)) (.fork (leaf 1010214688548219814063071363096) (leaf 4522493))) (.fork (.fork (.fork (leaf 55450203) (leaf 4440501)) (leaf 53332287332425)) (.fork (leaf 4522463) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 72019286745091)) (leaf 51944013910)) (.fork (leaf 124805644050563) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 56515293)) (leaf 4243739)) (.fork (leaf 792339658304644129070137081888) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 2698708711537573147103288501221146424141955106)) (leaf 99509627953173)) (.fork (leaf 47834058006599) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 56875785)) (leaf 4456953)) (.fork (leaf 76425118900227) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 66524279136309)) (leaf 99509896388659)) (.fork (leaf 14844279480323) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 58384741) (leaf 1158785629363652716749034913876)) (leaf 4325655)) (.fork (leaf 100615985488007) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 139105067032699)) (leaf 70926620958785)) (.fork (leaf 4571529) (leaf 4440451))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 124806046703747)) (leaf 118209782210711)) (.fork (leaf 55073325) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 62126769446957)) (leaf 461765157637)) (.fork (leaf 57613155) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 871577492225609516479219892256)) (leaf 43488321625)) (.fork (leaf 822053845287203943693542785036) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 648721082183211673325238550535)) (leaf 4505993)) (.fork (leaf 58384665) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 69826975031351)) (leaf 56892171)) (.fork (leaf 121509793800269) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 76424849481731)) (leaf 35737953542169)) (.fork (leaf 44) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4374849)) (leaf 54680061)) (.fork (leaf 665) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1109252612881106658073752371264)) (leaf 965653078595662189055595044870)) (.fork (leaf 44535388905489) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 57285435) (leaf 812149115899509319876720754696)) (leaf 4505997)) (.fork (leaf 83022322917507) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 625)) (leaf 822024830477183337389646970892)) (.fork (leaf 4473319) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 7129)) (leaf 4506063)) (.fork (leaf 4424165) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 57729796874311)) (leaf 4391267)) (.fork (leaf 469013799703) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4563499) (leaf 58384737)) (leaf 4571537)) (.fork (leaf 100617059360903) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 119311307448473)) (leaf 4260161)) (.fork (leaf 66526426865689) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 66528305913909)) (leaf 110510650499207)) (.fork (leaf 4243763) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 109411541508227)) (leaf 53331750412361)) (.fork (leaf 1168683104938148213610415063128) (leaf 4358465))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 66524279119897)) (leaf 4456945)) (.fork (leaf 4555201) (leaf 683387635040034771392100712452)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 140200686117047)) (leaf 4399639)) (.fork (leaf 29138736029701) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4227361) (leaf 4227381)) (leaf 4538755)) (.fork (leaf 139100905971885) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 72019286777859)) (leaf 54303183)) (.fork (.fork (leaf 67626206978075) (leaf 4292895)) (leaf 56859399))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4538831)) (leaf 136905372803301)) (.fork (leaf 4358441) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 57072417)) (leaf 4555181)) (.fork (leaf 59929625469003) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 55941783) (leaf 4440525)) (leaf 4358451)) (.fork (leaf 4506001) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 101717107974297)) (leaf 1247920940039705215139034103928)) (.fork (leaf 123709622509781) (leaf 4342113))) (.fork (.fork (.fork (leaf 58384681) (leaf 4587987)) (leaf 4358453)) (.fork (leaf 70927023611969) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 14844950634499)) (leaf 4391289)) (.fork (leaf 56187573) (leaf 55990941))) (.fork (.fork (.fork (leaf 55220799) (leaf 99517815234611)) (leaf 122606218076311)) (.fork (leaf 4391241) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4391297)) (leaf 4506061)) (.fork (leaf 134704738771141) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4325665) (leaf 577)) (leaf 64328209031237)) (.fork (leaf 1228113899115946189564484649072) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 127007486189767)) (leaf 4342049)) (.fork (leaf 95115071037453) (leaf 56498907))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 137997098901595)) (leaf 72018749874179)) (.fork (leaf 473846227747) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 990405230067978467210733617168)) (leaf 121509793849421)) (.fork (leaf 4391295) (leaf 4424141))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 106115557138605)) (leaf 140204444672231)) (.fork (leaf 56908557) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53221707)) (leaf 123709622509769)) (.fork (leaf 25840603750407) (leaf 451160662759))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 1262776220732490710621275799678)) (leaf 15976151900248694787)) (.fork (leaf 4522421) (leaf 119310501748873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4440541)) (leaf 54494462076)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 140204577906811)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 457335431929)) (leaf 473443525411)) (.fork (leaf 118208171548823) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56154801)) (leaf 44535523123271)) (.fork (leaf 990414902064898750246514917392) (leaf 4243789))) (.fork (.fork (.fork (leaf 4571523) (leaf 140203907735783)) (leaf 14844816416771)) (.fork (leaf 85214231748619) (leaf 688339999733882083300511727622))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 708149458509379421723259224078)) (leaf 134705812644067)) (.fork (leaf 106115691372719) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 57219891)) (leaf 85218258313243)) (.fork (leaf 4211023) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4342039)) (leaf 454248047345)) (.fork (leaf 4211071) (leaf 4587979))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 1188490447982663666200514658400)) (leaf 673482905652448238364382052360)) (.fork (leaf 831958574674898568059919368208) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 478275953455)) (leaf 4587977)) (.fork (leaf 4571573) (leaf 467805692693))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 64328745918563)) (leaf 95115071070253)) (.fork (leaf 53331750035473) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 438945358537)) (leaf 4292939)) (.fork (leaf 53008689) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 118207768879239)) (leaf 4522389)) (.fork (leaf 35737953558581) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 50064736314)) (leaf 4260193)) (.fork (leaf 4587981) (leaf 4391243))) (.fork (.fork (.fork (leaf 4587983) (leaf 4211031)) (leaf 1084509830362490931463398277174)) (.fork (leaf 58384761) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4292973)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4432411) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 42682916941) (leaf 53975463)) (leaf 440690401997)) (.fork (leaf 4538839) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4391293)) (leaf 58186665)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4489665)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4538837) (leaf 96211495673871)) (leaf 53942691)) (.fork (leaf 1158785629363652716749034520660) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4522495)) (leaf 69827243532351)) (.fork (leaf 99515801968661) (leaf 42414448713))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4465183)) (leaf 44535523156043)) (.fork (leaf 57039645) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 39058595863)) (leaf 4440531)) (.fork (leaf 812149115309177476872504115208) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4588005) (leaf 134705544192197)) (leaf 96218475782191)) (.fork (leaf 655) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4325753)) (leaf 121510330736837)) (.fork (leaf 44535523123217) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4325685) (leaf 132507057823917)) (leaf 119311441764553)) (.fork (leaf 80814775779332) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 140200686117023)) (leaf 68725718556749)) (.fork (leaf 51407077454) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4522395)) (leaf 4391251)) (.fork (leaf 123709622509721) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1084509830141125496230477217846)) (leaf 53332555767885)) (.fork (leaf 134706081079523) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4424185) (leaf 34637770743847)) (leaf 4268551)) (.fork (leaf 807196751205662006868798095366) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 841863304062557166928214507588)) (leaf 66526426865737)) (.fork (leaf 647) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 56367819) (leaf 140204310323383)) (leaf 4473301)) (.fork (leaf 46734143692805) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 851768033450251791294591041560)) (leaf 4473241)) (.fork (leaf 4588017) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 53017886822) (leaf 106115288703129)) (leaf 4555191)) (.fork (leaf 434515632827) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 1025081454921766890906921844766)) (leaf 645)) (.fork (leaf 732911281978543932467369525284) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 42817151055) (leaf 30239724216359)) (leaf 4571547)) (.fork (leaf 437334549187) (leaf 4342085)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 57990033)) (leaf 639)) (.fork (leaf 58384725) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 47380054034)) (leaf 4522465)) (.fork (leaf 871577492225609516479488393248) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 47830836387863)) (leaf 139103322218701)) (.fork (leaf 4489679) (leaf 43085619283))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 68726792429613)) (leaf 671)) (.fork (leaf 101716972740661) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 42334217674757)) (leaf 53330676293649)) (.fork (leaf 53823291506) (leaf 4243813))) (.fork (.fork (.fork (leaf 56122029) (leaf 127005338427527)) (leaf 54335955)) (.fork (leaf 1119166712108040132263515553860) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 16084238292916330507)) (leaf 46732801122309)) (.fork (leaf 822053845287203943693542834188) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4227393) (leaf 1247920940039705221737177874552)) (leaf 4555235)) (.fork (leaf 4473335) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4374835)) (leaf 46843117578)) (.fork (leaf 131403384741935) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 49796268086) (leaf 713101823203226734181224775704)) (leaf 1178595087991454503742496538716)) (.fork (leaf 1228113899115955198964373258352) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 139103322218709)) (leaf 1143928535060736335292688089166)) (.fork (leaf 99509896388629) (leaf 47245819920))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 643)) (leaf 1138976170883411369896696709196)) (.fork (leaf 47830836371463) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 673482905652448238364382052364)) (leaf 58383297)) (.fork (leaf 464449839883) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 53565813) (leaf 585)) (leaf 99513654550581)) (.fork (leaf 1010224360840251973481320841240) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4555259)) (leaf 53331750395977)) (.fork (.fork (leaf 123709622493337) (leaf 56924943)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4506029) (leaf 58219437)) (leaf 653)) (.fork (leaf 130303739076653) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 131403384938543)) (leaf 4440573)) (.fork (leaf 4440475) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 43756789853) (leaf 57629541)) (leaf 89620063739907)) (.fork (leaf 101716973494325) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 441898509007)) (leaf 98)) (.fork (leaf 4210971) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 125908377215173)) (leaf 18144022437905)) (.fork (leaf 458543538941) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4538849)) (leaf 4522491)) (.fork (leaf 443643552467) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4342109) (leaf 89619258433539)) (leaf 1064700371882249584611865968782)) (.fork (leaf 56531679) (leaf 70926621139033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4522393)) (leaf 57645927)) (.fork (leaf 4276503) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4506097) (leaf 34636696870927)) (leaf 990414901474535384244131266576)) (.fork (leaf 4210951) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 118209782145159)) (leaf 4325749)) (.fork (leaf 117111747322053) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 450892194535) (leaf 58384705)) (leaf 4309293)) (.fork (leaf 4424149) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4473337)) (leaf 4309253)) (.fork (leaf 457201197817) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4588009) (leaf 443777786579)) (leaf 74225826193411)) (.fork (leaf 4424129) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 822053844696854088489839919116)) (leaf 4342043)) (.fork (leaf 122609976598687) (leaf 4522489))) (.fork (.fork (.fork (leaf 4440533) (leaf 70926889590881)) (leaf 4522391)) (.fork (leaf 767577834835439090877182820374) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 121509793800333)) (leaf 4407703)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4555257)) (leaf 172))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 649)) (leaf 4596271)) (.fork (leaf 631) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 35738356146207)) (leaf 1005271996146377638875499642902)) (.fork (leaf 4243795) (leaf 470356140827))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 464584073995)) (leaf 46440415236)) (.fork (leaf 136905372803273) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140203773255855)) (leaf 53332690001951)) (.fork (leaf 113811198697607) (leaf 4506087))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 62125695688749)) (leaf 136901614280857)) (.fork (leaf 99517816021045) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4555237)) (leaf 4210999)) (.fork (leaf 127007083520135) (leaf 466194883345))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 732911281978543932467369508872)) (leaf 5218911)) (.fork (leaf 940910596906454227163330347068) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 70927023743041)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1178595087991454503741959667804) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 56679153) (leaf 990414902064898750246649167888)) (leaf 4325755)) (.fork (leaf 1188499817268455153417153937504) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4489713)) (leaf 464315605771)) (.fork (leaf 57105189) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4571585) (leaf 633)) (leaf 41877512257)) (.fork (leaf 437603017411) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 53332690001999)) (leaf 87420906365063)) (.fork (leaf 57662313) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 693292363247137775041065943048)) (leaf 123710025162911)) (.fork (leaf 140204713140347) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 4424089)) (leaf 931005867666333555936184696888)) (.fork (leaf 4342091) (leaf 470624609051))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 926053502972490749277473914966)) (leaf 136905641074869)) (.fork (leaf 68726792233005) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 100615985504407)) (leaf 127008023044231)) (.fork (.fork (leaf 56548065) (leaf 4407779)) (leaf 55024167))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4342041)) (leaf 53332689952847)) (.fork (leaf 4424133) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 70926621089889)) (leaf 127008023060679)) (.fork (leaf 48051224604) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4506057)) (leaf 87421577486363)) (.fork (leaf 48934106505241) (leaf 95115071168557))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4473305)) (leaf 124808194449539)) (.fork (leaf 461496689413) (leaf 4235779))) (.fork (.fork (.fork (leaf 42145980485) (leaf 5021876)) (leaf 4489727)) (.fork (leaf 112711552868493) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4440571)) (leaf 131407277777123)) (.fork (leaf 58022805) (leaf 39192829977))) (.fork (.fork (.fork (leaf 57056031) (leaf 4260113)) (leaf 4506089)) (.fork (leaf 4424161) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1188499817268455151218130681952)) (leaf 4497955)) (.fork (leaf 453979579121) (leaf 4473223))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4325653)) (leaf 250)) (.fork (leaf 4538777) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 140202833862863)) (leaf 136904298930377)) (.fork (leaf 1079557465668652625655670014100) (leaf 54483429))) (.fork (.fork (.fork (leaf 122) (leaf 70927023824991)) (leaf 1119161876109595754168954421316)) (.fork (leaf 455456154355) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 688339999733990172990103502854)) (leaf 57730333810761)) (.fork (leaf 53795217) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 58039191)) (leaf 455590388467)) (.fork (leaf 935920755438411884356153589818) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4292891)) (leaf 673482905652376172523805573128)) (.fork (leaf 99509359501333) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 657)) (leaf 1183547452611514839356069757022)) (.fork (leaf 66526426767385) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 70926620958809)) (leaf 53778831)) (.fork (leaf 1252872095844639916863203786938) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 139104664461493)) (leaf 30238650343447)) (.fork (leaf 68727597867061) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1257824460501553204927940493436)) (leaf 140202833862815)) (.fork (leaf 4276565) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 125909316690019)) (leaf 732911280207620468745741565960)) (.fork (leaf 35738356211759) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 881482221023039860632889884708)) (leaf 52822711)) (.fork (leaf 58203051) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1010224360840251973481320742936)) (leaf 54122937)) (.fork (leaf 4210975) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 767577834835439091427274276902)) (leaf 469282267927)) (.fork (leaf 1005271995260933923337441165334) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 44964896879) (leaf 11545744547843)) (leaf 476799378221)) (.fork (leaf 55401045) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 132506789388489)) (leaf 54876693)) (.fork (leaf 21441483431939) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 54696447) (leaf 72018481422339)) (leaf 452368769771)) (.fork (leaf 58399683) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 107212249784323)) (leaf 4588001)) (.fork (leaf 35737416622125) (leaf 4227433))) (.fork (.fork (.fork (leaf 4506083) (leaf 4292941)) (leaf 435857973953)) (.fork (leaf 123709622493385) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 52642485)) (leaf 136905775440087)) (.fork (leaf 4530727) (leaf 4374825))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 140202699514015)) (leaf 470758843163)) (.fork (leaf 55530505150469) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 2163392811492445440261135065858036871672676356)) (leaf 66526426882133)) (.fork (leaf 4243811) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 138003542139035)) (leaf 51132458688525)) (.fork (leaf 5014110) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ba60ec6a90451306e354871698331aa41ed4c1796d20ff430b4b1196222da260ac55716d1304e0138b68982327ac5b44c0f86922da2606c84316d1302e0c28b6898130abc5b44c0796d21e7c5b54c0596d207145b54c0396d20e1c5b54c0196d200445b54bff96d21b345b54bfd96d20d5c5b54bfb96d221245b54bf996d21d3430b4bf78d5201fa5fac62316d12fce35489f097e31aa44584bef8d520ed25f6c6a909620dd25f5c6ef16d52fa61dc8b6a97cf01245b54be5937a2daa5f1c69116d52f8618f8b6a97bf2dac016829c97bb2dac364829c97b725f45b54bd98cba2daa5ebc2e516d52f563f08b6a97a712745b54bd1823a2daa5e7c8ad16d52f362ba8b6a979707d45b54bc987662daa5e3cb690da22daa5e2cb6906b62daa5e1c84d16d52f065b5851516d12efe5b585fb16d12ef65b5827b16d12eee5b5877316d12ee65b4842d16d52ede5b580bd16d12ed65b5898916d12ece5b5866916d12ec65b582ef16d12ebe5b584ad16d12eb65b589c316d12eae5b5827105392ea65b587650539298e5318b6a974f2dac1458b68974b10ec5b54ba38cee2daa5d0c2fd16d52e7e35481d0973b25ec32d80d097371f6c1544b99801e2e5e1b884ea96c72d8c2b282da97272dd428580b7051d2e5645286750a3a2e2c2bf8427172a2d8c5948b83062210e416d83630aca119413b812917252e5616783a305b52e4e26f81ea9717220c5948b8a972309ac3af8b15163222325c7cb2b171b220c5c5c8e903d52e0e5af89dd15562aa412f81790d722d925c4cb75149a292c5c48a4b17060a3a5c4c99b15da0a3c30486cb016d2e1e2bc89b8970b27cc2f9828e97072dd41a880b70ec61b2c2bc860913722bbc11c8b7e9703248c2fc829296ff25445bf8a191436231425d808908bd2dfe5ae887f01d21e9404488c5143e12ea5becb750a1602dc1474b7b8cc22dd60fd8b79902a08e44a88b7716f2286c50f8b7496f32de4159872b102a0c6c11c899b01122b1c25d4b7981d2117c43f8b5d1432231455f8ac10976266c318831b0e552dde50e8a2116eb27445ae88c516e71e9443f4b71859e0e8c2134b6d9106171447487a916d92dbe1f584ba96db0ea459181ea96d3253c5b44b6b8c522da63a283fe96cf104c553875696cb104c5a9875696c725bc5b0c90716bf277419f4b5d8d52165a5adc17d0a5d2d6610f852e96af14bc15081ae96ab14bc43681ae96a714bc1bb81ae96a3163430b4b4f841a185a5a6c7030c2d2d2e1e286169693017430b4b479396185a5a2c1ed0f152d0e01d878a968326c43c54b3f8d0e1e2a59ec80d0f152cee267878a9673252c3c54b378c421e2a59ac2ab0f152cce3cc878a9663114c3c54b2f81c21e2a596c6df0f152cae3c5860b088d2ca63c58291088d2c9e3c580cd088d2c963c5899f088d2c8e3c587f9088d2c8629781cd01ad2c7e297838901ad2c76297801501ad2c6e29789ff01ad2c663c5879506e92c5e3c5844f06e92c563c580dd06e92c4e3c5887106e92c464b18616961f0e9430b4b0d8c2e00cc14e4b0b8c2e26a414e4b098c2e0c1c14e4b078c2e201414e4b0586ea02743c54b0386ea25b43c54b0186ea19243c54aff86ea0b343c54afd82b6035a57dc5c301ad2be639880d695ef10dc06b4af581ae26544344af381ae0be44344af181ae12d44344aef81ae23044344aed81ae163c4344aeb81ae1e6c1ba4ae981ae11541ba4ae781ae038c1ba4ae581ae21d41ba4ae3869e185a570c3750a12035a56fc3750316035a56ec3751232035a56dc3750be2035a56cc87d06e92b5e500837495ab0d741ba4ad390a20dd2568c37502620002567c375117e0002566c3750b0e0002565c37504120002564c3750dfa0002563c37507820002562c37500ae0002561c375138e0002560c3750d3a000255fc375065a000255ec48b035d2aee4d781ae95730c340d74ab7854a06ba55ac791035d2ace22681ae956306bc509852e955f06bc372852e955b0dbc0d74aab835e0a542974aa9835e268c2974aa7835e1ffc2974aa587ee0a72551c09105392a864ad829c953f18f414e4a9d8f6e0a7254dc523088d2a660cf8446952f24cc2234a958c0e111a549c28d088d2a463bf8446951f111c2ca878a951b084c2234a8b835e04ac4344a89835e22e44344a87835e16044344a85835e080c4344a8391da0a72540c5c9053929fe120829c94fb1cd414e4a7b87e20a7253cc957053929de31b829c94eb0afc14e4a738f620a72538c29d00ea185a537c61b053929b614e82a30c2d29ae14e878f0c2d29a614e84490c2d299e14e85330c2d299614e81b30c2d298e210829c94c314644344a5f924e21a252ec43110d1296e060886894b326344344a578cde21a252ac8690e76035a529c869011e035a528c63b10d1293e43487b501ad293643480f501ad292e434855301ad2926434839301ad291e434802301ad291643484b90001290e43481390001290643488c3000128fe4348593000128f614e83150c2d28ee46d829c947308c414e4a3787c20a7251ac001010621a2519c001055a21a2518c4e1000128be11f8000945b0e340004a2b80360002514c9df0001289e000889d06e92896000856706e9288e000880306e9288600088cd06e9287e00085a306e9287600083d506e9286e000807106e92866000893f06e9) (ReplayFast.packedGroup 6 0x363e61d8bdd1b1d36563e9861d0219364e62c8b4b050a27026c8cc5916960a144e04d8f91022f4c2cc4cbf997e101264ac37d192a2e026c6cc2f14ee15c40b64d8b91b21e5a6c4c25f0c95361e58886049b0b2c4c58a820a9b07099c48986c3022a11c415485d1172a0f1a6c0cc1708b62d4444f4d7f85e6283c5964d7d82e2259a6bdcc3b1622282c45b85210f5a27026bccc3b16222172672c37110cd2e6e1888ceb041e05ac16180250bd222a45cd875b172a33925b8cb5308262dc416d4d779436341a6bac3c90e5a0c02659ccb310cd35ce1c883249ae305bc6a64d3b98762c4469d84f29adf30ec58884f1050a14844e08d6d996200225bdc47916f618226b5cb97141534f661d8b1108b634f26b4c5a1053d332e452857f1996109a677c43f19de0da26a7cc371a9d359e3ad81149acb23dc6b1c3910161332e5ab8cca9ac32fd445e863e9997332c553875705b631846afc3a304be0b3a6aecbe91429356e240840b0bbe20cc5b34d57914a2ca46ab81ce9ab31fb44af4d5785b627e40f589871aab1bdc11e4b6d96da14726a9c2d1000e2ab26a8c8830a3935365888d4c9a9f203c3ef4d4d9876217265ac61f1969352e5958465198207aa6a4cc491429351e28b81b69a8b134c3cb4d43971614726a0cc5b0e9534fe2e887bb045533de67b88a49a7b13cc69dcc9b0c0934e6439879d0a5134de054841316be192a65acc230d8232d269ac5d108e21b0c133807b015a27a438c8841112623e466b81490ad60a9c21780b91a4d34ce30f8b21163a349c4c1898b0e16274a698c56b06e202e2697cb8f0a3934b624087571a5720cc2054d2989f6097c16783a305b534662328d190b89345e63285c508ca0d8c33a84390a3a0c444418d170e65349e2528b0d024932ee29f8cba9973069c65c4ce999d20062638c25918e133ae675828896c72d8c3194cc19982137a5b2c4fb16c9344e689889a9a4b261c4fc82da9a470aa4690c56f0e41347e1b8856a9a3b02b442088930e8627343f9892d039e022c5aa8d1708260b6c45287330bbe013c44182ed0a3a21641aa867500721f2c1e380a90ba212bc2388cda9a37314c3628abb03b9346616d88a5074633da68bcb5508260b6c45285df0dee12044fc89869a2b210420c4cdf99be02b2689c7571a2320cc3a74aeb988e2baa687c4590bae07ca686c3710ce1342e2408b658816177c4198b649a1309fc3264cb597f232d2683cc430e0133f64a38cfc9a0b0dc44ac4bf395b62fca632cc6505b5340e16386ca9a03052403d84ed04ce11c43614ccb99960b6a67fc4ed08e133f65fc8c2b107e32d266dc6c319b533ee13f898e99f31bdc3994cf7884e15fa64ecc9d127133d660b889e99e70e441604cf1858e04fc03585da99df04fc035890096d730dc5b54b69932e27325b5c3e70e4e2dac0968b6899db312c0f14ceb940e33a615b8b6382ba33066608b6304ed335e056884119ae224a673c6c30eb5333e66785da99cb1b0c1e38ce38ba211c2670ccb30ce1337e420851d112619d43a183c7139a174447c87f308e2052442c86c30072099c1df807a99bb2e3442c803899b7099c03d4b6187462d840544cd9924a1f9a66bc5d111f211c40a486c319a6099c153807a99ab145c3504cd3935a301c3414cd18f061fea667c06b10e604fc3ce8529087d333621f813f00d5332e5aa841316e322945af8b710afd2bae5758b19163e06d2664c0ed1259331e49c8cc58e8e033c2ce89d499871ea428e4cc18252229265fc39106cd32d603e89c9196a1c7265ec081070a32ee3078cb993420864357840318e132de4e888c4996b1f3417a4c8395c62c8458d8c8299670dc445b4cb18952049a641c57b19060692657c253195b21cc0dd879d10c932ae55783d699532fe45938b2506ce1b64179898b0fde15a45f68adb15be2c3a52cc16d14b20942653cb7d08f21d1c4ea859d019e24e40728872994b31cc4cd4ca38e8e21cc4ea80e50b3a24e40674ca1957e12ea64fc5790ec60a3a64ec0e510e5326e1be813d118d2dbe62c860113812dde5118b6f16ed32661a8868d0af21d8c1474c8b9876322a64bcac515962dfa64ac9250381324e5718c91190624da648cae316a2116c3f24c8f95c62c5c5898937190622d2646c7cd1305322e0b7885c9913049c254859a990f0e442024c85924a0df2641c9830f9a2842640c5170a7931fe3e681e698fb19c41b8800e98f70e0c254800898f30dc45054c77930215e263ac0fd06a22dd43b1850b0d9615e423c86090342291c561899b16fe31ce4dc823898e3157c5c94c6f95862b245bf4c6d875207ac47480ec98d7104c16d8b5f18d30b3c1d14c6798c21d5a632c25f059e0e8c213857f1149318e24085df082531864ee86b896bf2d7c0bc4b6196c2027a5bdc84716f52dd605b8b7496f322cc5bc4c5f8d5223fa62ec6450589316e3de847498b303e444a4c578ab6077a62ac39d0055314e4f786c698a30d2c4224c4f8a0e061a626c9170bd9312e135875e9893106c0594c4792f6196a622c49b0235310e1d88040988326dc3454c3f862e204261ec4d5029d30ee46e85b6987308d43924c3787ca021a61ac541039130ce4fd86ce98630d644254c2f924617e2616c2790ee130ae2888b689853063c5b44c27923e2da2612c5f716d1308e13a8b6898431db45b44c1f8d52)) (q (ReplayFast.packedGroup 6 0x38d661782509c67310439f4e31951e217a717cc2f11f538b6512881c9c57294c4294e29985e13ba713cc2f0ba53896617816c9c472ac43e84e21988a17d266fcc450ed531b65fc807c94f3310437f4af998b2012a70bcc2f0349387e55889e29c2b2f7470a4d739636313c4704d7194a61344608840102de35c440d8d7306cd379e5888de69b072c7462887609b6b30ec6da4b8398922e0a6a6cc111a9936166208d849b0f30ec6c34cd39892334a6cbcc5d1b2d2d966198dd497ef2b945fb4b9f97522e7a655cbdf195536ee6198dba978331244358bc10a61322e5888c8a98c330446b84df39be60f2a6abcc41080e068c4ae4b8b98922a14544836b174a14c25c2cb111822379a5c4cc590645380e622897911aa07842fa4da39b462b440d08e0306da1e0c3fd83d102e2259c5788b77162a2c4c5628de117122e144398b8b058e12842ed806b027e10fc2948d5718c21e74240892d0b6a2d940f88d83028601ec1b48e1f162a2c4c61983190fda082c21985390d42375457c8e169c3f1e0470f8da306d229e46368e1c9c3f2d2470f8c53189a0efc2578cde9c3f29cc70e8c55064633842c44e1d94c62f5c4eb4cdf99be2e8c5c14e1b985e2c5c58986471925368e701836d0f061fec1e884f516ee15e456881a1058e368a684c14911f2224a6c0caaf162e2c4c6488d811a12108a70cc4a90bb9385e6208c2f162a2c4c18c87ed0c1a31f41054afb98661834007838306e212a4275859b12be2bec4174e159876019c12a85989c2731543dc4de597ea3792708cb770af22b446d182c70341383e5948d409c1b30dc3ef4cf195c62e0264ccc37093131ce61782bb0c19355e6ab892d0fe627343a18893108202b40f885b50f3a21ca6faca0b1622379a663ccc70e4221cc0f8856f0b6a37d4639879d047214a464c843f19e206825c7cb4b116931e663c88669a97352c1b18675087214741888ccb171d360e7028d8303e1382e1b8875c9c130e641334e07912e29d46c74ca1899a224c3828742996f2fb41c887ee943f311407f4db38c620acc22f8db3143e286c65b4db3994236ca6bec7830ff60f446be4e05804a32f61618b5f82d634661078ceb99d6031c1b18d19059e2d7c2328cbd0b89380e6db862510e532ee65d88729c030d8c21c4cc790e6331c63a4d219a421a5c4524d2192a634826ffc6a31bfb02545cdc5550a0a366e32c8b7d96fa0f7c6cd4db7829a2e4e5c98db71bc22e6a65ecde106212e4e6658db69a430e2c3018d21026e1a8c04a85550a0a19645c98ac316fa0f7c0e18939019e16744ea874701fa2e22690c1370d4602542aa85050cb22df41ef81c31272033c2ce89d50e8e31d418881370d4602542aa85050cb200fc3908d21197a0b840c181db12c212dc1984cbd936a32f25c9c1a116fa0f7c0e18939019e16744ea874708f22e4a5bec03f0e420ebc6904ca7994e1c842b78acf055137ee5be8dfa994f329c6fdcacd034134865b382a898e7325c1544a27944e34846394a2795960aa25aecb5d16fb11e45be4c73994e2d7656481a096e72dcc5ae4df99bf231cc5138a1b1bed37e65118df3133537de4e88b7e9beb2b441544b6795a22d9a6f9cdf31bea035c47a83749beb37d4434883b01ad37d6000891106e937ce6f98df50002178c1ba4df590d20d1406b4df381ae05941ba4df18bc209843fe8def94e6298c48d8bcb0b3d37b662e829898db2ca4592849118d92dde64b8239159e2b2c34689b911c62ddc4cd4deb96fa2b4423c81a09bd32f9415e84f69bcf30ec3024db9962e2c4c6dc4de598922c64589812f184a20226f1c62506d937865558aa918c9377e61b88de96eb2dd41474ddd95ba2b7c2e34ddb986609326e8ca8f17522eec6e84db597ba03ec53a821698eb2bd45798af118ea0a3a5c6cad105522e3408a8aa915561d6c6da8c65171d36d66da86c29973039465c4dd995c62d2c0d283231baf33640e04dd58e82300c4af4dd3937216fa6e8c85f177206e45cf84fd0571373e4b8871314dd37362d084c09b9713042d087f69b9330dc2dc4dc78fe627326e2cb8910e6331c07e4dc38e86224a6e0ca6304352d865b082da9b7f1aa40fc4da78cea0f1c2e884710d861d6c5ab8a25055204540d085b5194e1c842b780ad1082224c3a189cd132e0c445c48da710e536f66228b15162e0b225b2caa915562d926ddc48d177219426dccb4b0fc936de2e2846506c6031c107816b058600942f488a90fb61d6c15486c3171636d6238851d0ba219d41e34db381d2117c43f88c514322d726d8cc5d08fe365a632cc651b5f2dc46334b8d95a22cac6a582a906c604543ad86c308e217441e38675087214741888ccb171936b639683c89b5715bc1174da9951e2ea44eb814112e2221436d8b9f1782217a5c1c481150a2a245548aab17062d94325829b01522f940d84da78f3a0b1c2948ccd999a176a6d2cc4113922b5c2c44da386a21d8c1474da1962230ec42e4d9f962e2c4c5a8862d0fc931a65c18c6905b531863f989cd0e86224c43988410f3a02b40f885b496cf329c0d04b87962230ec4984c9995ea2bcc1a88c9911c60a3c5bb8763170e266a5afcb5716aa097c5af8c6116cd367661781170f4e20a2663c0e5198d366e65d88729b3312a41c14d978886301449d4a6198762f7452e8a610b3128c65318a310b3d) (ReplayFast.packedGroup 6 0x2c843bb4fbf962e310c59082809f7b311c52289a497e728f4254855d17e53eee03284bb118a1a346e84bf7974e1f3438f8bf69f732e9c2d98bf6973b29145ce4c1b987a2c4c60d4c1f987a2c4c60f4c19987a2c4c60c4c1d987a2c4c60e4d77951635da7dbca7112ca13a439e4fb594e223cc39e4fb394e2092439e4fb1978e129c0ff4c6d951e04f446b8c6c9f5f2a3c25485b118d93eb654787cd0e3a31b27d5ca8f07ba31b27d4ca8f029631b26dbc873037636dc31286e2997321cc65c81ba9bc721cc6db8de299a30da466883d109e931c61b48c71019e1672681c1a11a0618225bdcb7b034135f66be81a09f4f068416383509f4b068423c850a9f470a3c3c085f309412de614787810ec62de2690c28f0be60482688c2db082602a43ab8d111a4204142894d218fd234826afcd5f05b53e8616d835505d938061d480390f5221625b1c3a906222d8c7004cbb875200e45b186d69987330c1d44cc999920ea26fec311099a37f44cb805e99d30c4401c8ce90871359e18884651c012da65b483109bff37fc17d831097372e6c127814899ff052468c8cfe96bf2d7c320822a997b0aa438c8cbd0732359a702c2a900f6381448981149b570aa43cb8dab1975339e1548ce702293e7e01786089f3b104c05485df0f95344e68984129a5702a43ab8d2b0f9536266c480a899d733ac2c884cc9f371c142664e098e3201ec65e8e0896fb1c6403d8b7d13d210627ccc71913d202b26cdcd9b068e1c6268ac07b1a2a2df26aac8a51aaa07aa67cccf911493e5e452804f01153e5647481ea998333040f54f938072119436b4b938072220c42c4d4597263512546c72d13322a32537c72d0b4e29ba5cfc72d08ce2e7a7c8c72d0ff93e3e2d0867915193e362d080ef173d3e2e2d086109f1316841324f878b42089a5acc13d100e2d62596c13d0a762cb2587c13d09062c3a7c2c13d142d3e0e09e85ea9f0312a432b81129eff12a40df8b2c9efb12a40838b0e97db12a43ba8bec9ef712a42e74f79895221527bbc4a9006d3dd625483289ee712a420e4f718952108a7b7c37105ba044a7b6c37107022cb2512c3710c5e28927b5c371017e2fb27b4c37106753d9e1b8884e9ecb0dc405a4bc3819621e45e14a51819620945284f6381960ae45cf4f61819626727afc0cb0cfd3d7606582109eb725940648a8c9eb325942a18bc29eaf25944688a6e9eab25942724f5392ca19f27a8c9650605302629c823318113a3629c86f51d192bde29c851b15ed3d3e29c83e914493d3629c819317d93d2e29c826c9e9314e448a4e1f8722007c70f4f47872216945ac4f45872212540894f4387220c947464f4187221dec57b4f3f87221e8c5124f3d872213e279dc39103113ce61c880d89e6f0e444944f358722105a711c64f05a6388a799c64f0fea2a32715c64f06be38aa798c64f048e2942716c64f064e38b2797c64f00613cb632789729e57193c1a94f298c9e1952793c64f07b13c9632787849e47193c26b4aad8b560de45564f218b560bfc5464f1f8b56004c5e14f1d8b5617345284cab8b5608946554f1b8b5622145cf4f198b561e3278bc5ab052d3c562d586929e2716ac09a4f118b562522787c78104de0ba2786c781083e1282785c78113022de26d9c99b0cf60edc0aa4dd3933619ec6e98db29e131f344678b589e0f1f340068b2c9e0b1f344a68c089e071f342b48b0e9e031f341438af69dff1f343368bec9dfb1f344094efb8f9a112a77cc7cd03293bde3e686849deb098c7114ef3901632aa778c6e919553bbe06d8aac9ddb14dc5564eeb887a2a32774c1cb17853b9e4fe8bc29dcb0c145e14ee3844229ba770c4c514dd3b7e5018e2a9dbb23bc5284edb82c2294276cc4e714a13b5e0288e2c9dab1eac5cf4ed38a922e7a768c06f173d3b3e2a78e1e9d9b222c70f4ecb86122d62764c4c716b13b1e1f18c089d8b01347464ec383322bda760c92b15ed3afe2fe8bec9d7b073c4964ebb908202b275cc0fd06a13ade20f812098e327546384b7389b22dca6e8c8e316e70fac5b94da99ba236a269ecc531a7935ee62c8d7a9a3b34746634c93985e324a6accc331ab1323e6178c8e996b31045478b4f196936566198d949bd331746f44a59985e2962624cc5313a535866198d609abb31246ae4eb598961212759cc4900053ac662c89c09d5f31643794ead98b21a52755cc5907753aa662980689d4f314c19b4c45988a0b22752cc4508f53a8e62287c49d43311444c4e9f986625da74ecc4d04f93a6e61785269d3330bc49b4e97985e183274acc2f10c53a4e5d3877c9d2331344754e8f986e0462746ca5310353a2e61788289d1330dc4554e87986e15ca742cc330fa53a0e62e84f69d0331242644e7f98ba1e1a73ecc49028939ee624830a9cf3314c3554e7798a620ba73acc3307f539ce61980929ce3314c2794e6f98a6274a736cc4b111939ae62580f29cd331044e44e679882082a732cc4100b1398e619863e9cc331042c44a25944a117272fcc5d13b1397658280ba9cb730dc0a84e5998aa20e272bcc5d0c25395662e80d29ca7314c4f64e5198660432727cc3305a9393662981dc9c97314c2ac4e4998a60e6a723cc490361391662e83389c8731743584e4198820fe271fcc4112b938f6620824a9c7731142124e3998a61b1271bcc530051))) (q (q (ReplayFast.packedGroup 6 0x27447568d4b0afa22dc84c8ce51b2e1bec67f8ce70b6a34e46774b359476359c2e290a916c629c467b8d290346429c5f38ff51abe2a9c6338cc113261f5c5b085630ca631546048b95166a199c6748ed1174242947564b359ace171467b8b351476287450d8d6721522d8c0d18c091982171467b8d290c2a11144d38d5f14e22e546a58aa717ce319c7788ff518aa1f5c0888b610ac62d2c4c9872f07da162c6bb840708de20f417b84b30ce63ab46748ed11eaa3e2c52888b717722e8431c8b9d112e339453a8fcd1b2e36c45308a5705e21bec75a8f0b19d63e948358b0919892cd65a48c6aa14b22dc6728d971a960bc437d8f0b19fe3e9480ccce7203233ba853ccf7169231aa584cd23193930266b385c519ee24d45a48c6b085634a414d8c091612359c2e28cf71abe24d45a48c6b154e319c8538cc10ac6264c8528c4d1b2e339459a4c099aba2e8c5848c051ace171467b8d5f126a2d246358aa718ce29c42158d2917d23bc485390a91982158c5b190590ca642946f18d4b181200243738b0b1b2e39746a2855119d20bc45bc8cd11f4d397669c8d670b8a33dc49a8a711a5242a45b190590ca6352c5ba8cef1f4930266b385c519ee357c49a8b4918d62a9c6338cc1132642946588eac961713c47e44b099ace171467b8d5f126a2d246358aa718ce29c42158d29214e42a4660856316c641644c98653214a0a6c6f18b951a962c246268d5d174a2e8c4e88b0b182a33447d38b789617395c373800503563dd45854b099ace171467b8d5f126a2d246358aa718ce429c6608563132642946cb86e719623ab2585cb0b16122e9c5d88c0915d2397465b86a70d6e3772854cb231981429e5a38a711ace2d8c2e28beb19ee34a45b087d71fe942966b385c519ee34a45388c55165e41645b14b35916e359c2e28cf71a5229c45e38b3516c6068c7fa8c551d59428e5258d0316e942865e28c11181a42746db8a75213f0e7c7e7509d9a8a34e284dcaf11e8d42666f58b5d1bf63bfa84bce5519662e2284aceb9212a327c80f50959f4a2dd2849c60115f142463008eb0a11f34546e1867516d20f1c6638ce319b542366818b74a11715141538e6719a61f545754d019f4a2dd268ccd19037a1b7468050899f4e2de2843cbd11fa142166928cf8a10736b4840cfd10ea23a2a83fcdad1d1541265f49048a0fb1fb41038d091a2941ee3138e48a0f32f4c72850779d161d4483acbd11fa141ce0c68fd0a0e33e9c64f506f953e3b82836c46120c941ae6718ebb1f32419c82b8d08a0d3269c0a18bd11f9e028c7e8506799c63aec7cc800b1a1141967cf8c9ea0c73e9c5bc506193e6348282fca1d144241764e88fba9bff371c6ff8dc31d76331a82dcc9d18e141665f58ff4a0af28ec82acba51da1352e33a8d4b1bc234ba719cebb1b860f1c7cd8ce31a1234fc7cc8cdb126a07841168e32a0a7026474c5051960a2c040818c989ab713ec6ad504f9f2a3322826cb2b209733047c950499d6635742208fbca08f404c8068cef028637ba822ceb920873274662501f958637e480f8a1d14423eea820cb9316563e5281fcebd165635526e2cac31b8e37fc6e18dc5207b3aec817503b96563af48068d54a0731f54736503799f240368068d24a06b40744f98a4d206a3e8c80f50359f4e2de2819cc2b00f2151473e501595162a148088f98a0632a145438e4d0dd6392a809ca4d1496404c8188b7515da29347d29013202940c680f8b7aa05f07c469185b5199e3842816cb77203e3c1a810d02118d540ae5ba901d149a292c7cf8c9f16ee407c6738d03205316d46675027999a339c80c502595ca2b9c6ed502395562aa46c48d3720432d4c633501f959a4052563cd451a7233348098cc5193a362c5c6900e9ba7374c563867b0d1a0552563cac1158e2dfa80ecde30f8635f4666901b971a40662da8d38a02f29345c68c6f0b6a36cc69c8d21199a1f0c4f95015994a31ba809ceb9193d40460ac8a6d11cd403e7d38c9e98bf293c5268df30e12085462f500d95562aa427d8d0aa0172dd45268a4b1f4e340c5778aed1bee327c6524afb98a62bea699cb1b1a65317e4e8806518bd40262e08c2f1502363c6ba88289a77314c69d4cfd951e2d1c67e4dd180ca12ec462899b076e37425b9c0650976231433d804516e5401e5ee8c3b073e16626b7cc591add320e6178b4b19052dbe5a48b6ea00b2eb42d086f90d3133d6557813d12ea33d2801cbad019622ec34c5001975a25942c186989cbb14e44908e5c9fff0e442148e5c9ffb2eb432780550d3138c65d585ab0db638c27fdcbad0b560ef434c4ff9955e1f342438cf49fef1f343b78e5c9feb2eac0d68e309fe72eb410286989d2728fc4978e929fe32abc0508cf49fdf2abc3268cf49bab30cc39484d11ba937a65ed8de89b6310544108db09fdb2b9c61882de9fd7316c0bb4fe994c61c327f3ca6313ad3f9661e80de9a0f2a2c6834fe3950a313c0c84fe198b627da7efcc5b0a193f7661f83aa9fb7313c58d85ba948330c4520886e9fb330c452087929faf2f7461d80669fab2f7461d83cc9fa7298c4eb4fd194c6167a7e7cbdd1876085a7e6cbdd187616627e5cae71862125a623cc47163e14d27e4cc3b162214827e3cc3b162224c27e2cc3b162206727e1cc51163a17ba7e0cc4f163608da621cb171886) (ReplayFast.packedGroup 6 0x29d48668fd695f744ac6a18cf71a52269c8668fd49923199c55289e717c23bc270dcc81097d2bde01a8c291fe144a68948cac9d9b231c5a48c2119e936f617581731a86332c3008b6f1b7a22bc765512ba09644ac6a18b7715a241c46668d390b6a07c46658b95078e338c7668af71f31434e5bb8ad120e2350c67b8d290286378c87a89f31b0a434c18c8c5519a23e8c5eb8fd29d9b3b3457bcae31a86332c57b86471c363a6437081c11c663d1a57bcd4319962b3c5658b1716263b0457b8f71196232446c88eca9c6733646c84ecd9a862ddc5689071199a34e42da81f11d76332c5ca83c719c633dc69480d516522c947668b7715a241c46a18cf71a52269c0a18de321d93b3684e913f02e60bac7148d3f22862c347588b890f5a31547e380091b3231cc766869f189a336c0f08e3f0346431a766d13f05d6450c5868eb11a86332c1428ecb097e2ddc5689071199a34e42da81f11d7633dc694821d172a0f1c87a89f31ce23b3489f84bf1cee39c40b98e2905d6350c67b8d2901aa332c5ca8acf1596304c6f380090db236647808647093e15dc74c8f09161a21ec5c48c55072e38ca766cb611d9a44fc17581671a86332c5678b2915962c946088b8500121b646cc8f010c8e2bec74c8319161a3852766cfa317b621ec68482bd174639428a1d1430c8e05bc7668e98a287350c6658acf15963b047618d99190a3a642348fc69d9b31ec7e34e159c262e225accc73161a3ac257dcc2f0c8e2bea876ca7519a244b65e8913ba0ea028c7e65105926a357289ac2bb1d3144be63d8de6a2832d6c73b512ba09643d44f9912b2282412c89590f513e62ddc8978c9f1a4244d45b9512fa25643d44f98b771a423e8c8978b72a28334845b98a7721ea27cc5bb8c9f2282350c6658b95078e338c69c85b503e23e648828b4b1a86332c58b8b1318222e146b780090db23dc489d8f08a20b42746a18ccb172a0f1c6718d390b6a07c47cc8b4b14ee33dc69489a70e22357c58b8b13220a2d84178912d1a86332c5ca83c719c63e643b38c8d19b21c2c8768b58a25b22d451e912d1d1545067d18d4319962e541e38ce31a7216d40f88f99162e2c4c8a08d431a7216d40f88ccb172a0f1c6718cf71a52269c6af90f517a644147038e151f9a401c5b08f9f18ce30e46db8ecd21d9450684e913f04e60bac69390ed08b63b2a89fcd4319962b3c5658d4715ee05bc7e34ecd893e0a14766513d872e2e24670cce11cc144ee22d8d2696b339c422d8b58a273300c6f35135947230cc6a18d390b6a07c475d8ccb172a0f1c6718cf71a52087438890f514ee449c89a8f9f19b644e453b8d4319ee34a44d3871117a644da89cd09d02de3f1c00490c5189a0efc2578d0916c22e8c5ed8e50a26f3f344858e8aa26b28e412e8e34a267166c738513199f6399a897ca391a8633dc694871114ee3a2c896ca771a8634e42da81f11d7633dc69489a719962e541e38b15162e30b448587cf0fba34fc3008ea502e6240c6a38cd9170a3ac484e8a7117ba3f345db8ee0a2572ddc5688ccd20e144a66f78ceea24f29dc892c1171d15448e69c85b503e23aec6e18b6916aa2d5c86a503d8cea0f1c5b38d3f2079448609d8f530c86394c71c86270cce354a714cb15162e0264714511f94ea2f4c7eb4b8f95c62c5c5898b8ea23b2d2c848511b984a042c88ccf851ca9445e2558d48a22b19d41e38b15162e370c69f8b69163a3a8c3568c44a1c335148705113a1ee440469c5111a1ea27cc690510f9a7e11f466d510d9a8e3f22885cba1221328ec85d5107833636ea882cbd51c2a3f5c633802116e1440e5788b691a7244066e190ffa1fe16d2875c675078e338c75d8dc316d243dc860890512d243ac69f50ff9d7607c2865cad11d6e34e486550fd99b23ac287dcd3119a543ae58a8b1716362c7487586630c02321c62250f99a1a3982587cb0f0ecd3b3665881031d9943ae58b8b1321d543de6f08ccb16d143d65688de31af943ce75d8b691b8538a63008ea49c4f389c5328e28a1e342fc85c8d29201a33dc69c8d430b6a07c475d8dc316d243be5aa8b571ab543b66c88f98a1d7349c7cc4be988562fa477850e9954a3bc2873cbd7028642fc5948b2514e63f440c68f95042a33245d08a3b06fe3b42872cfd714f634e467750df9abe437c63550e396ee2b4483850e196ee2b4469c8ccd20e134de69b8d8921bf2a9c63350dd93e63e8a86dca731c39436653a88971fa9435e2a8834321ab319c63150d3962a2c4c73050d18286373468587f71fad433e08b8e269a1713ec2a883431a1543366a1855106863192865cccd1f4d2dce5678c97158a36ce6d98a1d1442288c5b950c99f4e34e466650c79982330a825cb292095431667d8f73158a2fc46c250c3972a0f1c5b38d09207938be53b81171c5d430685f8b291f2a2e4a85fcb671b8e370c81e50bd96322c4c6148e80a17714947684fff975a3ffa85ccebd1652355285bce9f216b3e243fb50b38a8a3aa2858caef15da3bfa857cb23198542b680e89f3149a292c5bc8f9f15de2bb46fb8fa3194942ae5b885c49cbb37842e24dfb93a201946f98f4ca033199c2a88ef09613395c5848c250db233fc80c909896bb33bc5ae8dfb1f4a37dc63b8ca49613395c5858c251b1633fc6734d77800a14b46a3909919de42746098b0aa14b)) (q (ReplayFast.packedGroup 6 0x1e2485f90b91a4a2ca45928a4714920ac40578e4d0cce448c875813311aa337c7ca82150bfe0a0c4c88cc919a245c65398da98ca636a258ccc7f0cea0f1c58c8b13189a15348b88b1b198e334c8b55171959e2b2c780516b9a123aea57dcc0b15f545b686690e3199a444c71390c0a22b2f5c7e84e27a1c6378c0a190ed159e2b2c72486d91a8e12fc8ab8f009c9333347e382531b6e37bc6684cf59d2e375c75650eb815e1c8c0998e3aa2df2f643aa8fd2a2c7433488890ed22c645bc5b98969207a43ac0b785d919e943ae8b1916f219a44445b98c530cea0f1c671902b21c643ac66681f10b6a34e267ad0ed162a2c5c3008ea502e6351c7e3516fa2de1c445bb8ad1217e42e469290f1199a41c28b7d16f19ea2dcc53b8e491c6a4334666914d22ca28dc10a85711c4d364e0468e50a2d3180481e516fa17e42e469290f516ee44445b98a7721c633348788c9f0e22433c7cf515ba2b639828aec635121a394a8b1d0cd16ee2b448b1915d19ea2dcc8b790ed22d205bc7e390cd22922c5c58980090db23dc46588d931a4d458e8609113199a41c28aed0bf217234948ae90f1199a438a8aed15d22c645be85f90b91a4a2ddc568916f0e2243c46669070a2df45bc8668cf516e63924666914d22ca29dc88a516fa17e42e4692916f22222dcc53b90f516ee1c4464f90cf1f3d45be8788ccd21c5364e578845b1b263c228b4d169219a2ddc5688101207a45bc08f8af122da45aa8b7d0c122263334838516d9696002436c8d47196212fc7588ea70ef2116c784516ba1da05bc7e35169a1da433458a8b17229205bc0808fc7207a00242ec8e190c023a9288ace35146e08542b88e26a2cf35b45c45165949e440a8b1d0f516ee458c38890cd22222dcc8718ccd222643048b28a4b219a44445b9810122ce2c6c58e8cc71d4e3aec2cd8e192229459e66690cd14962da46e18ebb03e216d469c5165a2be29dc08b8a3d1d15458e7cf8c9ea2c31fb469d515fa1a643b28aed0bf217234948ae871122222dcc8669149147243d45bb8c9f224e3e7a8aed0f1199a438a8adccfb001145665428a8b04752ede5db8bb51dc1455e58d8b1d1d4d455624f8f42a2a72f446774ef3954a3bca8a8d0f513e62ddc4aa854d1f463794861514f99e2375c5c4514d949a440a89cd0e71f4542f65e98fcc9c67124482750eda17e42e46928b7715a243b48788ccd20e1324e5718b171626191c6498e990dc20704719909aa1db2ddc568907121c2269c0a18de321d9380e33a83c719c6380c75d4b71962a2c4c5b84cf5a1ea27cc6904e4996ee2b4483851498cea0f1c6718b671f3240ba8a1caa52031432e0ea88371aa52dc63f68e669c9f1fdc7c48e4ea25719d41e38ce316ce336c8174e039b862da45438a4d149e2a2c80a8e030a4a0852810cd5f068615448104afb84a636826facd2116e543368668df521fa350c6658b95078e338c8668f9903e22bea89acb891d5a2c3489a4df5a19a37d46a1912b16e233dc8658b61227e09cc58b8b132286349c62782eb1abe36bc694893d19962e541e38b7715a22d2c6c98eb11d96180431691491a7e342428788891c91452675d81f10b6a34e46669070a287332c5ca83c719c63e640f885b51a72333487150d3962e2c4c5a588b504e61d9c6a38cd916fb3f1c3d68eb0a19743346fa8b712256350c6658b95078e304c6f380091962432c6658b95078e338c5688f991b3607c42da8d39199a3e9c75b8b73106225a45be8d3f072e3852865cb4b1d622e243008397221e07c42da90cb16e620c44b490d2a21f338c8878eba9c2b18047564df59bc637d4666909d1c2a2f446684df596ee2b44838513d962a2c4c5a5913ca1a734fc68a4b71a19a350c6658b95078e338c5b890fd1f3207c457d4daf93ce24346d74afb95a216d469c8ccd20e22dda87ecb4b171e323c3b382bb21f92dc66a18ccb172a0f1c67190cd16e216d40f88f9915f644fc13990f513e634845b98a77169633dc6948711162e2c4c71a8a3d11692dc65bb8ad11a7233348384afb9a8633dc694871121ea27cc5bb8ad120e234846668b73213a29dc57d890b1c4d31466278e369b3f30a46cf862d1ee23fba68dcb49228b30847fc50cda19a350c895914519962e541e38ce319ee34a41b98de31abe2ddc5688b29164a41c46668d39213a16d40f88ebb1a36101c2b08cdb1a7e33445398c5116c232445ec8b711982319c661890d05b22f8c7418c4d21a644fc2194d1b9a862ddc5689071199a34e42da81f11d76433484e912b228a332c5ca83c719ee357c6948d1b1a1e350c6658acb159e44ac8a290cd16ee2b448388ccd213a304c6f386d91e023bf40048cb11b3237d468f8f651a8e314c562864722863a5c5868d6f17123b2c1cb8c211fe245245f74d1b96c232445b88c6b18ce2d2468d8c4f095634246148cf51fe2042c6a39139217931466098de7001238647144d1ba25624346a18b7715a241c46668d390b6a07c475d8dc3193e33dc694893d19962e5487a89f31a3638dc04686bd18a2189c7d18f9b1f3e2e14189816f0c8e452e7a18366a29337946b94f8b9f1612ca8a3cde51a1143368958d4319ee357c6948a75219a2bec70a80fb1776319c5b8866721d145166a1912b19ee34a438890f513e634845b98a3914ee241471a4e15a256350c67b8d29134e) (ReplayFast.packedGroup 6 0x449653b8a37224942de53a8bd3216e3a7c051890f1ea23f4289dca73028212f489d51e19ff63c7a8c1c9db2305477e57185bd0faa3a6463e8e66a3bb34a467b51db94e62f5c8394ecf96c241440818e0b1d9d3fb664c8e0d01563fb2845c3bf2115476670d8e6ea3af3f4c5498f20a3ab394474f89451481474e51b8a77175205044e78fd11fa61d4454a8e251f1e3ccc7718a051f6547465eb8fd315223cca83fca771bde3f44520875120fe16b28e7cbd71fa622446ca51cd979a147c74f5009822e225c80451cb97ae37bc28f8f51121e3a7a8e4c8810a3e42da8e3c7d51c2e289400751c597a6381c85a8d94a16f2f4c85b8fcca387050c7e951c19a46410a8dfcbd114e637bc6e59006a37b2b8c5c051bb95c62e046cc8c11001236828dccc63004236228dbcc430af541168228b6498db2d3c30f8c6ca08b2b6473251a59a46469480f90451e1946968d28f0aa36b2b6473351b38d1246428d8cba5233546be60882530d1236848d6cd6b1bb53fde5d68ff69e7f043c12b8f3ea3573f4c5488e00a087410c8bd51a9994645ea8d3cc77234b410c7d251a3974a0dac76851a197d63d6a8cfc9d11ba146765fa82071cc5466e1b58f1aa3332d2c5c44deb8fba37aa8cbca7720ee242c0518e8b210e37340304d4f866a353a8cac17f1a59464e5e49006a3230cf47064d4f960a2c046a7518f9ebe130a8c6cfd3231710443298f331f6541de51b8bd114ee3f341808f911b5a41da8c4c8bd01ee310c45a8d2716a23f6a8bfcba522fd38065c985c51f2a2c8c70051879a520a6c6a48be516c146165399075186a3e548c1c2d71e7d45fe1b58b9f1da618648bf8d48a3032d2c5c4517f97d63cca8becfa3203e42228bdcb751d723e9464f901ea2f33f348b4c6eb1f9d434e7e991778ca63cca5b3cbd119dd42fe82f8ca49ba7417c6e94e159946404a6cdc675078e338c6cd8f991b86331c5b49013198a348c64e50f59a46327280ed01d13e63e8a6abc043180e2fd46b98ff0a2a345446ab90f516ee385487a8b77159e2b2c6a18ccb21c643747618ccd190a42fc86690f513e634845b9846116cd42fe7cf8c9e9c2b44445b990e321ba385466690cd08c2438485f90b91a4a43c43888a7722922d2c8bb90d3170a44ac51e800914b232c416591691d6138567cf8c9e9bd70b2c7124dbd8ea238925b3cb85213937d66a18cf7162a2c4c7bd8e60a2a343d45bb9151219a43d44f985471be945467cf8c9ea0af002c82b4d579aae433487a8b7722a2151c7cf8c9ea2a343d44f98d2116e5355e87a8b7721ba355c8a8912b22222dcc87a8b7716ce45dc7cf8c9e96cf33348715177a22643345678acb0f4e118486090e10fda30445c28d3b190a2c6c7615151a2222dcc53b90f5217e42e45bb90e3199a3494878871122a23e7c64f4d57a1ea2ddc86e8d5722ee355c53b8a391a8633dc694871121ea2ddc12e8a591f3e327a8bbd0cd21ea2ddc8bb8a771472350c6658b95078e33dc694871116ce30446f38d471b7a37ac69c85b503e23aec69f81010fba38926f5cc111bce002467d8a391a521c445bb8c771bd62b4458a8b13199a340c52c81011a7e34543f68e611ef633ba5b3cd4319962e541e38cf7219a43d45bb8b67213a11847cf8c9e96cf28e46718d290e2243345bb8c7716ce37ac5688b151626333468184611b1607c475d8cdb0fda33bc7bd8a591cc204040618d3f19b238528bbd04b0f4e3e7c64f51519472097452c4e138fba38926abcb7321ea27cc6904f7b9a52050c62a83971fa62f645b050ed8ca6431a8afc9350a9a38fa8b1c7d71c072a8c7fa5147a28e2d828bac4bf1d4d368e53181431dc207947e851738c8e318463d8e98a19b43348b98da322ea42fc85c9165229a384469290f12226378c87a89f316ee380c8b991630c8e42fc85c90cd1b4645d469290f101aa3844889915f1bc62bc48768b29164a318400486d91b3232c47bd8c7f1d323a5c586831919a244ac7138d57171245447094e039f46439c6684da3a2e643b48b190cd229205bc3238ae31d3207046428b8699272b8c0b786471d3207046428b86a2eb2ddc5688ccd20e1457e8b99163219a457c8ba91132182324c87690bf217234948788143219a45cc7088de322c6191c724800906ce36646588e99161a3ac4142909b1b4645cc8769163217e42e469290f10286378c8668e111c92002470c8e29207a1e242228af116ce0784701902e9b47368c881517596ee2b446669070a2bf457c8b150eb97fa38326cfccf718d62d2c6cf4b19982231846b58d60a2db2a8c82c4e27a17e2ca4592916b8ca6413a8b9d16322e6457e866914915c6457a8b9d0bf2172349486690f516ee438c6f18ccd222643c46689173219a45ac8718ccd2226389c8608561207a458c8b68e191c5145b60048b8521d945ce86e8c9f1f3e291c52490e69c4f42fc85c8d2521c6333471390f0992b2e1418c8c94a2d742fc85c8d2522d643c466690e299bf3e442f04d57a17e2ca45928d571f2a33228b5cb7721ea45ac86690e3199a444c6f18b7721ea458c4f98a471492337c0048d99196245cc866916322da19d41e38ce32056438c66f80091c3238a481e86d9163243aa8b9d12b19a245cc87383191f4545ce5c08e97161a0aec758516b9f3e327a66fcde30286392487650eba19a33348898de3127a)))) (q (q (q (ReplayFast.packedGroup 6 0x33348e78cef237e44ec83c85bd0f822b8c8df90b7195a30c44a2833d238e3e6a83ccffb20f23c7c76f890ea36f2d3c03c86eca3a71f045718e99142232343708f37157e0cd48e98f4316a2047c8db4f9d8f820cf47ce4e6d9c3639c27d8cfd30ca62a347998fb11fe63b9a7cec5bd15c6229c8e34d2b89f62aac5548d2b16a63e728bbc1fd22ee128a735c3c719c6339c2da8d3918ea33bc3e08b5716aa2c7458d8dc31b8e31341c787af1cd63e6c6848b931cda37bc0a18d5b210939ae5718c491c363a6266fccdf1b2947a669c8f59999a403a76fcf5123ad47ae6cd91f10cea0f1c6718ce70b6a286c8e08ebb23d6404c69c8ccd239e3b7c1e38ce319ce16d469c901317422ea450e8cef14e62f5c7ac8dc3078e338c67385b51a72404c3e08ae30b7a385c0078cef17ae07046428d0d14221b846628ba1189a47a46058cad1bde3d444878e9f186225148c18f9b1e0e1f5473551e999c6322c8154f599ca2103448785e10ea63d447e98def23ae3ccc7fe8a951eb229a45cf4edf99b63b7c3e08ccd2026292c6e18dc7071e25547cd90a302de47a45c990371bbe33ba76fcbaf19dd47ae6cd91f10cea0f1c6718ce70b6a2e8450e8a1b23823aec6e18b6915e22bcc57a8b1b163a2c8463a8b75217e34e45bf8ccd1a0647ac57a8a1b15e642fc5bf83c719c6339c2da8d3918ea2c8458f8b1d16362e8450e8ebb1b863134679838f0f5e3e6c6848e6d239633ba8f5d1eb0f8234e46628ae31b860f1c2de8e170dc228446438c8d0af62d3c81682d723063a8c6188cef1a7e36ec5398bd7239602bc4878f89195a3d444538fd11f36028c76f51eba11e33bc5d08a7317ae3654206890f1ea23f4c3298f32975f2e845398bd71ca2103448791779ea245dc7e951e995c6420c3708e98a39f428c5778aed217e2dfa735c61f1ccd3b7e0428ede9cdb31d46628b1f163a32b4657833d181639b473586d91af139ae58f8b1b18fe3c1c03c8cd29cdb229c20784091cda3a1c7c183f299e731343e08ae31d76370c1e38ce319b616f470b8d350dc22844007883519e632346868f9b0af61f545a78e6b1cca2cf481651f18cea0f1c6718ce70b6a2e845d48a1b1432470475d8dc323ce47c433a83c719c6339c2da8ba11436470475d8dc31b8e366c8e78b69202634e46628ccd19de29cc5eb91e91806302c6568def1236050c46481411ea240dc7918f2f0e0e243c8078dd3146e3c6c5d788e51726428c5778aed02de42fc5bf840123d6466c36e8d09199215148a58c4d071e40cc7cd9083074d452e7428a091f36090c2bb9083079e31225d7ca1b201e374c5d08ebb1b860f1c74f8e51186228247cd8baf229605bc6268f1115562e845d48a1b1d76370c6e38ce319b6452c5778aed20e242fc6e98b7f146e100478d8e8b12161f743e78d3f05ce3a347f051e9878e338c67385b51a72404c67791cf23d205bc81551e9878e338c67385b51a7233348f48bd714e62e8450d8ebb1b421b648048fe5216241c46e98a3711ca45fc38881431da23f447e9875103ae38928bfc4011b420d9c5eb9013198a2a145448a871742370c6e383c7206e2e4c8418f9b071e45fc68485451d6a36845058e0b1a8e0d9c36c8c31141232b48c891d317fe2d447f84eb59d0a103448785e11e5a3d445cf8eb503023f4a804c3c719c6339c2da8d39199a47a46d0800919f61b645eb8a7315522a145448ba11436336c80490b120e2374c51b88e51e4241fc206890f0bc23d445cf8fd3152a3cca804c3c719c640aa8f8cd8b17ba2f4c53a91f114362bc45ba8d39199a41c46818dd3146e40228f8cb69149634e4666900f1ba6170451b91f11ca23a7c4a28f531d16242c3e790bd02760c045cf8a6f15323cca7a9ca750d4a1c1c7938f53200e290289bca750e22269c89b51f194ea243c2f08f531b5a44da8f7c8311c6a39347ae8096a3db0dac5c58c479ec601ca8f5cebb1b860f1c6718cdb23d60f1c6718cdb189a311c66b86d91f8d47ae7428a091f36138c623c1ef0aee3a3657690831d1a0f3c4a187371cde40e42a28c46a297338c8154fe599c640aa790ca3714e6050c7688f211fa62a547f28f5b0e3541fe2008da11416382c1b386d92026331475d8dc31b8e40dc5c990831f36335c7428c31141232b48e9919116a2116c5ff8ff8a10707bc2bb8f4299af313463f8efb1d76370c1e38f9b15d620d4684854519ad474e20083ad1e86127c7844f21946e29cc0a1829b1da23f447e98c3d037a079462a8f2123a62efc6d28c4d1c8d47a675d83c719c647a40b7902aa3d32f5c5398a4b143647a45778aed20e242fc6e98b7f146e10048418a3717ae29cc5d08a191b860f1c74f8e51186225147cd907f1ea21c1c74587dd1a7e0b9c8a551e9878e338c8154baf946e38d41ca8f1a9bbf2f5c5398ba11752287450c821d02863a7c7288fd31bde251452088d30e2a3d6c80091d7152a3c7c5348ed0a297452c6bc5083921e17847a890829fc32e4c04680f11fca2a647f08dcf175e377a8e7cba114363aec6e183c719c62bc45798af5163a2c7c63a8b75198a34e46668cef1a0641c45398bd7217e374c5bf91e3146e151c38389cf00c2472c7a88f1b1f1232b465791cf1b2a3a7c6058cdb189a251461891e51f36341481c51e79c2a2da46518c74a3cb282c6d051e394ee28dc08b85471d15) (ReplayFast.packedGroup 6 0x335e7cb8ba5146e29dc8098a8515123e846958be51c8e250430c8f511b5a38943a88cd6a3a742145c950059b16136c80287ed117a19ac5c98d09174a2e0c842500582a6338c67385b51a7233348098cc515562aa45428a891b86371c8c29005182a30346778cad1bde050c0a090371e322e4c85184d116ca209c0b48cd519f63bec63f84bf211639c473b8d0908b6127c5d291d31c8d40160a98ccd1b86371c75e8f21206e2e4c851840109a2356447b9183201a3552679cdc31b8e33cc62687ed117a19ac6849005174a28dc53b8aa9150a2a245d48bbb176a391c14d89410c3235a481b8dad173e2e4c71a8e8b037a1acc3e78fb51ead401651b8ce319ce16d469c8dc31b8e3af466f8f97174a28dc53b9013150a2a247d08d2b17ca391c4a086191ea236b4745875119ad33ce6718ce7143616d469c8ccd239e054c51b901319c633cc6b5902a99e7362c8cb8ceea277374c57187290f8244ec1e38ce319ce16d469c8ccd1436473c3e0872915c6404c6628dc31b8e33cc70b86e11422003c6468efd172e401462687ed117a34245d29189216e362c5b38dcb144946266f08a8515122e4c81b829b1c8e2fac700513b9d2a336c370800f19de358c5cb8a73200a313489d8ae31d2a07046428ce318c240aa89dcd8b16ce45dc89d80471b9632b460686891bb62ff48d98335214544ee8098cc5227646fc78c8cad171630343449188a2d30e7c8b49006a31334245fa8dda944b28946564dcba37e1bac6e54a258fda3cdc55f8689067a3cfc8c48a249b9729cc1cf8def1b963f3a85bc7290f822b8c70b81c1190a31848155005878e338c6ea902aa39334ac7d04c6da2de1d544648f5100b638fc36e8f32a3db2e948f64a9b99de2f7451b8a77078e338c869918d1a1240dc7fe8b6509a240aa774caeb1cf53ff666a84bf1b86371c5c985451ce146365548143231a368a8e2c3951da13e7669c8ccd20262a145448fb115aa33bc7ce8c1117ea39d41978c8518c2428a7cecd0906d62e948698b9f1776186475950d386d646c45d28ed30282434a8e9cbe51a2146168098d3923bf2f446774f2197ba054c51b8a77199a404c6f08aa9150a2a246e18dc70286428c2688b6519de209c0b48da319f63bec63f91ab21163c845d28d089cdb13fc7cd4fb199c635ac8154cd79fa233ba6b5c4d118c235ac5b24cdf94ee339c2da8d3920261c440a18e8b0ea23f446774df18cea0f1c6718e6b16d22bcc57a8df7217e47a467385b4a17f42fc5118ca49cd7402c6668d3919ce16d2679c5b5202634e4677507994e63f4a8f5ca7322dd47c66cd91f10cea0f1c6718ce70b6a2e8450d91c11d76370c8f391e923d641e457183c719c6339c2da8ba114363aec5788af315ea2c6c58e8b1f164231d45ba90bf198a34e45bf8ccd0f82340c44080eb1b1633cc6778bd71cd636546f88cad15f600246cc8e9899e71f0469c8cc515c62e8450e8cf31d3207046428afb19de32b45eb8cdf1bdd41e65b490131a7233348e790790f820f1c6718ce70b6a34e46668ae3214605bc74c81c1190a2e1a83ccd8b17ba2f4c53a815720f20f1c6718ce70b6a34e48098ebb1b86371c6268cd7071e0fbc3d78f9b1a1233bc53a8bd317ba1f045718ba1175228747d88def028640dc5c985451cda3a627d8c7c11a7233348098cc515522b8c6568fb1028640dc5c98e990dc2428c19a908299af313453a8bd30f82404c1e38ce319ce16d469c8a8515122b8c5d08ebb1b86371c66d85bd1d3233bc3708a11001e343466b87d523be399461e861f054e31546848fd30286050481b8f1919922fac7594cd7878e338c66d8c4d1bc23aec6e18dc71f36335c41a8b931a1240dc15381431cce2b648c25079a0f22f4c3e09013078e338c67385b51a722b8c5d08dc30b7a3a6467786e11422003c0e08d0d23a61f045718e99001e34345088c7f0dc23ce42de9013198a2a145448dc31b8e3e746568def0286050481b8f191726422c2718d0923be30f45e051d39f36474c6f78a091ea2243c74251d398fe323479c8d39199a404c6628de11b86371c656833d23a63cdc5e98bdd157e2a145448ba1175228748e28143119205047a88f91206e3ff478c890f1dd22f047428beb187a30c46648f3f169e310c45a51c594ea2f4c6f08a8515123f4c8e28bd314ea3f4c62a821d05363a145e08e4718622a6c5e3918518da33228e2cebd1f2e3e8462a8ebd201a40dc6aa8b9316460b5c6648e6505b212bc69551d39a12422c8518b93075a40dc0a19184a0f3336c83c8bd30f8234e46669013198a2b8c5d08dc31b8e0f1c0a181411ea240dc78c890f17262e2c7428d0918623a642a28c81097e428c8e98cad14123e6c2bb8ea6a0f333bc5548ba9143a37bc8b78fd31f62194c5c58a8d0c3147ae33a83c719c6339c2da91c11d76370c8f391eb1b1641e48e28a7517a62f745d08ba9143a2bc463a8b751a7233346818e07112e0c0425e87f723923e448028f1f23ae33ba8e2cb69202634e48e28d392026292c1c78cef14ea2f4c5ee8ba11752287450c91bf227642dc7fd8a411e3e3b7c46951c5975e33ba83cc675078e338c67391c11d76370c8f391eb1b1629d45e98bdd23e216d45d08ba9143a286c6cd8cdb20f22bc45798af516362c7458f8b2116ea42fc69c8b7f199a33cc8e28d02a0f32da48098d39198a)) (q (ReplayFast.packedGroup 6 0x37c450d91e71ba63ca489d8c7514aa2d5c5aa8af515e6470475d8dc3153619d41e38ce31be2286c67385b523d234e485f8dd319de2dfc51b8c2d1ab61c440a18def200a054c8478deb231a34fa616ca3722762bd457991c11d7619d41e38ce319ce16d48f490bf16fe295454d8d9b185a1c440a18def200a054c8478deb231a34fa616cc2d1d76370c52a8af515e647a485f8b7f1a4a28dc53b8a1d14362c6c33a83c719f23e7475d8dc31b8e28dc53b8b21163e2c6c33a83c71882054c8028bcb1bde47c446481411fba0ccc67987ed1a6a34cc5d28fed19913f7651b8a77143a286c52a8a591e613e768478f9d1bd634fc8c68def028246c46848f1d1b3a33cc1038d3a9e53362c8c58a1b1ba628dc69c8c75232e33ba66fc2b52119462e230908c98db30f47684dc98c02287a7eccb4b153b10d457c5033986226cc71584571f35463612b8c75198a2c8458e8cad200a2bec56b80091c323a8a6f5ca771bd53fb60de8f1aa00b31d46628cad195e2bec8d78a0b17fa382c8d94c2d95ea2bcc8f490bf16fe28dc53b8a1d1436295475d8675078e338c6168a3714ee29547ce8e8b1c6a40143a8814121023fa45dc865303ae3fb2616ccdb185a2f2c6f791f1119244947984c2d98ea3314656833d0d1232bc51b8a770cea0f1c0a98c2d1d1628dc53b8b211636273c8f88bb91e3630f469382731a8e3f227f6cf331da53e7638389cf23e22ee478d86dd1eb530b65908b1d185a1f7469f810f1e9e05cc75151f18e0e3d444e78ba91fa23f4c0f28f5b15222a547ab8bbd1e3544ee8e08ebb1b8619d41e38ce316d244ec7354a9ba382366c54d91c11d76370c6f88675078e338c8f88ce71f392c3e587857a9e6b32b46578f351ac63fb254dcebb1b86371c81f90f71a4a2e342da901f16562c9c8f38a9b18ea34e466687c321ba46346774ffd81d641928c6c5b51a7233343e18b5516ae356c4d3814318ea33145788ebb1b86371c5398bd71bde3f4c6568f9518aa332416c8b4b1a6e303c56a8d8b1c0e434e7cf8c9e95ab31d46628caf221b459c7e44a9b95363aec6e18b69171a16d46e18d39202642b462f8dc72076050c8ed8cee95372a6c5788b8d0b6a34e466687c3203e43745aa8ebb1b86371c81f90f71a4a2d5c63a8cc516422c6c5958b2723ce33bc5d085b51a7233343e18d5b134e050c75d8dc31b8e29cc5eb8def22ee3f4c7ca8cad1da2332451e82d9193e2d2c69b8f9f181e381c2bd8d8b04e632bc8864a9b9d76370c87b867516d22e342da8ebb1b8634e46e3903b0536050c809901f203a40fc6928b2b164e0f1c6778ba1202633145428a890b6a3aec6e18dc719c629cc5eb8def22ee3f4c7ca8cad18aa332432982d915262d2c66d90231d66303c6848c250b0a425a80bcacd202d461672889451d3d45de5eb8fd31f2a2a546644f9d8b6a333c8315005946e287450d91271e3933ce5ab8b551ab6371c5c98d2519f1420653b8141139e420289dd1c11d76370c33a83c719c6339c2da91e923e2479c6cd8b6914360f1c6718ce70b6a34e466691cf206a404c6628a4b1d7644ec50d83c719c6339c2da8d39199a473c81a901315523aec6e18dc71d7a29dc51b8cf3200a28dc53b83c719c6339c2da8d39199a40d48098c4d1f3a362c8bb84db230a2a6c1e38d39199a40d4626918517ba28dc53b9013198a2aac5548a4b1432370c6e38ad519de434c6848bf5231a40dc5c985451ffa39d46028c0d195a0e7c6f788c902823d7c6e68f231e4e208c3fb8fcf1ce21c2c77d8c7f206639ec73e8cc915d630f48b88a9d18963c6c39c8fd917621f1c6e45177878e338c67385b514ee28dc6268f9d1b1634e4809919719dd401680291ed1a1204bc8bb883119de3e5c63691c90e22050c71287510f9e3f447f4918b176d45de6718ce70b6a34e46669035146e47b468482071bc2370c6e38b93206e45dc5dc8ed10dba38028bbcce319ce16d469c901319de28dc53b8ce319ce16d469c8ccd206a292c6e18dc722ee434c6848207172640dc66f918d17ba26ea802ca3714ee2a1454383c719c6339c2da8f9d1b1640145ee8a3714ee34e48098cc51432370c6e383c715aa33bc5e8919721a6463426d8d09206e2fd45c98ffd0a8a39d46028c0d195a37bc4648f511e52016c738870b1df631fc8198e7b1cfa33245758c3d0ca6312c71f8e4105963f72802d005202634e45e88ceea00b401426d91eea00b0f1c6718ce70b6a29dc51b8f9d1b1634e454d901299e7286c1e38ce319ce16d469c8ccd239e40d475d8dc31b8e336c679900502a6404c1e38ce319ce16d469c8c4d1f62362c26d91df189a054c1e38ce319ce16d469c8ccd202633145558aa91b86371c7908c15181a33bc6568def028640dc5c990a309a22d94413816919aa33ec77d8c7f097e422c7388e771a12116c2bb849f1cda3442790cc4d199a0f1c7908dc31b8e3af47cb8c4d02a60f1c81b8b931f42428c20084d11ab2209c0b488f719f63bec63f918321163dfc684861f196a399c69587d51cd940168028d39199a40d40a98a3714ee2aa45428a89150e2ea46e18dc71d7a3ec43f688bd0cd634245d28b8323a60ccc66b8bbb176a391c14d89410c323c646d68b9f08e638940de8e4b0f9e3d5c7db8f97111e34ac7d04cd7946e404c6e18dc71d7a335c53b8711028638943a88fd119dd) (ReplayFast.packedGroup 6 0x333483191e31a053fb65d08ed1187a29dc0a18bd71bde377c7e98cad11ca315457d8e0100120efc7f64cf39b863aec6919042961f28ec7688f8386fe38028e9d1d31be2370c75d8a27194e3e748ead0bf1bed43965e890e49f0f37347c48f8714322f5c8ea51d38cea0f1c671902b23a63e0c75d8dc30cea0f1c6718ce70b6a47a481c8b0f19e6370c5b487292116320425f915699e73e0c75d8dc316d22dd433a83c719c6339c2da8d39199a340c6e38ebd1f2e3e845aa8b0f23d240e48e991e71b3633cc6888b0f1f063aec6e18675078e338c67385b523d240e48e98729211607046428b849a23362c66f8d1121b2225c6e18b690cea1f0409d87291b860f1c84586e1001e321c5cb8dc91a7e15840579121206631345b24e1b8e521fb470d4dc996422c746e44baf983e3eb28e9cf831d76370c33a83c719c6339c2da91e920722c3c8e98675078e338c81551d396ea34e46668d0320c619d41e38ce31b363aec6e18b6918ea339c2da8d391a562c7458d91d30cea0f1c6718d9b19ce16d433a8ebb1b862da463a8d39198a2c7c58e8cef01d62eba8e9ccf319de2e845eb8f211b2a31348e94e1b9cde386c84551d3a116386c62451a180164682695c5bd19de336c769c525174228ec53991ef1da52e7e80a8f630de13d3e5528f56a07319d41e38ce320562da45798af5239742fc5bf51e186023e446f791e0975f2e843e08ebb1b860f1c6718bd7175e472c66d8cad0b7a0cf47908e9f230a39446188f9b20721f547a74f21974228ec20685e11e422e7a81ccc4d13c23e6c45390389e9f3d3c39b4baf92aa2eba65acbd314f63f426acd085172534461a185511a2539b63e08e16a1171f0474b4f839a46410a8f0cba11752287418084bd1f22475c8f04fb182a61fb45b24ee39dc63b5678d8140961f2c3c75d8dc31be23b5433a83c719c640aa76acb0f0cea0f1c6718ce70b6a366c5ba8d39199a340c76a8ebb1b862da458d8a1b0cea0f1c6718ce70b6a47a46e98d9b1476479c53b8fb114363aec6e18675078e338c67385b523d2374c5b48d3915ea2bcc85f8b7f18ea331458f8b1b1b36479c67789cf1eaa1c1c7a886a514ee16d46ba8def1b1632b48f78f829f6344946ce8f291b1633cc66d8c111f613b565ba85b51a7233346819063143616d48f48dd3174228ec8f186a5139e3c6c1bf8f32a3db47b46844cfd8e5e2a8c67e8cc89f1b28ec7c68ed5137e1cbc5518f5aa34328ec5d28ed5173e18648d08eb29e430dfc79951d59bde47528efc3430aa2354a7d8c7ed1a753e0e3448c111d7634245fa8ce319b6054c45e8e7302d20cbc63f8f831cf62ffc65791b2a3df3ccc6d4c52514762a8c6d44f559476002c5d28f1aa2e7054c79f88f71bb5384e53b81011c2544962309124993729dc44b84611f9935d65e88a77112e11847e68d7522493e7669191a6961f45ec6628d2319393b8e53b8e351d160d843a88ee31b9a3f426bccd23234d3fb667d8da49fbb37846658b691b863aec69190429e5328e412e8a5898672a9477051c1981a47026c3cc111b0d44ee66c8af894bf3a2c52f8fcc953731343358d4917ca34da8e0c6891bb5366e6cd91c11d76370c6e391e7153644ec5618b0315922bfc5668b8d207e2dfc2da8d2518662c6c5908b5516ae31d46ad8d39028633343e190611e522e342da8c331a7231d46778b8d0b6a3aec6e18c331a7233343e18b551b8e40fc87b8d2516ae356c4d381430e2231d46628a5516422c7458d8af1203e2bfc58191e70cea0f1c6f78cad181a3f7453b8bd11fda41d27eecd8b162232bc7ee81431bde29dc3888dc31b8e2e342da8aff16062c446578d7920822d2c5878a3d1f3a326a7eed08f16962c3c7e48a3d001237ac658911d1a7d3ca66d98ae3169615ec58782730ece2c446408cd91b1629d46778bd11fa63a6462a82bb15f144ee8e08ebb1b862a6c8f38d9b0cea0f1c671913b15e22bcc57a8c75198a37c450d8ce70b6a47a469c90bf199a2dfc7948c11181a33bc6c58cad073e41dc6e987290f82320a6bdc83115aa433c832518da31a3ac256ac7a720c9413e5aa8b5718aa413c69b8ad50cd630dc6bd9097172e34347b48ce5180e39946cb8e7313ca3502827c2d9209d30b65e58c2c9fdb028c8368fcc993738941998e8a9af31fb46bc8c9b189130ce75d8dc321ee479c33a83c719c62da46198ebb1b86371c81d8143202633145c685b51a723fb46068cef1bde32b27f6cfed171a0f1c7ee8d8b1d76370c6e3903b171a16d469c901316562c9c69a8cee9fdb317c1e38fec98673aec6e18dc7171a16d469c901319de405c571903b134e050c5558aa914962cac5938c331c66362c8b9902a9c6729cc5e890751fa63e540518cc91f9a3f3c16c86eb1c66011c39c8f55094546ee18c8caf23753fb653b8ebb1b86371c81d8143171a16d469c901319de41cc5e88fdd1b1534ce0c6916b1fd134d65ee8a3714ee050c5e88da31fa63e545488cc89fbb3aec6e18dc7202633145c685b51a7240fc6719047195a32bc6d08a0b1c16353c8154f9d94ee050c3ee87510f9e34fc7e88fe9176e31545389093231b35b47e45077a31641da616c91b1b813ca689d8675078e338c6738a9b1b363ca457a8af30b6a47a485f8b7f0e521f046414f29a276470475d8dc315e219d41e38ce319ce16d48f48d39199a))) (q (q (ReplayFast.packedGroup 6 0x479c6e38de31afa27cc51d8fdd1d7a366c6878fb70cea0f1c6718ee31d76370c5788b6915162a1451d8ba11ec619d41e38ce31b363b8c7db8aef15da339c2da8ebb1b8647a485f8b7f15e22da469c901314363cac6e991e71fba420c6774f6399b614947b186f10e5e2a8c7754ebda2fa13443948ebd0e522a145448ebb2342342445e8dd5104e36648454ebd99b6149475e8ba7174a342467791ad1b1647bc80a8407211646ac0078207172e375275ec52515562aa475d8dc31b8e3af451d8ce321763d8c3788f97202a3e840f08d13211634fc6eb8b6ea35b05bc6a68c112359420e1e38ce30b6a34e48098d2b1742343c5458a851d76370c6e38a5317ae3c848418bdd1f1a478461e906714322c3c1df908b0dc228440078f3918fe343473387d515d6334c43d909aa1073c845eb83c719c616d469c90131a562e842008cc51d76370c6e38a531b1605bc8418f2117ae2e8468784011d762bbc8e480a51d0a30c45cf8561211634fc370810f1e6e321c79f88871f7e3a925cfcba11476338c5cf8bd717422aac5548a85150e3aec6e18dc714762ea450e837f206e050c222893d1bde3f4c8ac8e4b1e663bac5358a9f048a400c1fa809b1dc940de75e900d206e33245918d54a3932f5c6208ba11a1e2aac5548a8b150a370c6e38ebd1476294c7c38ddf1ca226fc81b8c4d01e202347cb8d0923923e8467e8c13184a344c61e837f1916332436c8b4d0d823eb2841ccf321161b840e09083190a3e6c57d9185195a1a3c7c18dee94332f5c5d08a1902ae372c8c28e9f1f9a29040518d6911a53e0e7c881229e5729dc7db8ee30cea0f1c6718ce70b6a3f746f18d7d13e647a47954c47984e3eb26b5c90509b638d258ccc6114162e5c60884d11476054c58c8d6b1bb634246268ba70016311a679ca3b19e640347c18ed09e572bbc57690bf16fe19d41e38ce319ce16d45788ebb1b862da469c8ccd2026479c6cd8f2b1b3619d41e38ce319ce16d45788ebb1b862da469c8aef15da42fc5bf901319de343c67191311a1e34e46668a8515123aec51d8b6702de343c2009013198a3aec6e18dc714a62bbc5c98ba11a1e3aec6e18dc71476294c768906b06fe3fb25c9d03723a62e4c7e380091ef238647df91d11a7e043c08f8ea296cf45f40a98d6b16322d9a898ccdb04ba14946d490151e660c82795cd8b19de343c5298ce3210e45f48d784d11d762a2454291a11a122f445ee8d0f0802370c6e38a3b19c6054c70d8a2d1eba46ac7d8882711ee460c79581431b4634d47e98a711856251c8984f2b9d7a40346aa4e2182021f747098e211e561a928d7ccdb04ba149480a91efa3de0c82898cc551f5d3d7648284db202a38d47ae86f0a3572f445ee8cf3201a050c8d58da29c372a2454291a11a1222f40a98d0f151628ec7c68c3d06fe386c7098d3f021e2d9489888269c373ccc3524b0f99e62c3c806508797ba2e842e090871f0e01825b3cc4d1a12419c5d28c47988e2f028e8ca3b0202384c3528707139e3d4478a91d122b1474e5d08a3b11ca24147c380611c6935a67a88cb497333ec45cc908aa0731b0472a4cf399f22e4a651cca31f493e765d08ed09dc7348c8bd8c9d1989421e51d8a771d161f3c3a88ba917a23b8c8434fb79f6e37c46e18ebb144e329c6fb8f9d217d38ee1168e3aa32729d48c94fb79f6e33cc33a83c719c6339c2da91e9207235a439491e71a46366c51d91d302862d9c7db8cf30cea0f1c6718ce70b6a47a481c8d690e52479c6918ebb1b8e474c340902b16d22c6c58e8b5518ea386c6628d39199a33bc8d78a25235e33cc33a83c719c640ac6b48ce70b6a47a481c8fb71b36474c7ee9189174a002c5b48c75198a2c6c58e8e1b16aa1f0439491e71b8e16d452b8a5b200a2e940058b6918820a6c34086751796246c72d8b6b1766411462689c51a923e6c255842b123a1da46338d1ca08b050c5398c2d18aa1ca48225005995a1a248028a5b14e61ca414d89a717a20ad47e78d5917262a6c3e088f723063e5254dcb650cd62a6c69b842b02fe4352802cc0d200a362a512cd0917ea22f45128729216d28966c58cdf1ab228944138d99211528968e08d6116ca32b460a8c311366246c1cf8d3716d61da47cd4b6799b640ac5b48c75198a34e467790bb174e37bc65691c1104e366484551af99e619d41e38ce320562da463a8cc51ad2339c2da91e920723edc6cd8d0f0e52479c69191af23a542de6088d61104e3664845512d94e62f4444b8fcca08b3a5c0078b971a1a41128d7ca730b6a269c0a1906b1bde2fd465691af225a362a8c4cb75199e340a7dacb4115f140ce66a8e729ad319d41e38ce319ce16d467991e91436374c53b91e71a46366c8e987111ad2366c33a83c719c6339c2da8cf323d2286c6e98fb72072479c69191d31a1e3aec51d81430e2219d41e38ce320562da463a8cc51a7233bc6f78e1320d632b469f8bf5206535a666d8f2916ea34e46668d02a0673034344833d22e534466568cc49f6f33cc33a83c719c63edc33a83c719c633cc8f38d231b36474c67385b51a723334831910b19b631d46628d1123d240e48198cee9f6f40ac5b44cd78b0a309473d50338b6a34e466689a7028637bc65690330b7a2bec0048d99211540ce6c58e072119344633a83c719c6339c2da91e914361c446e98b751a72) (ReplayFast.packedGroup 6 0x29348bb8ceea2eb32048ba50ef99c640aa8f3cc0d197139ae1cb8b889f6f3edc5788b691b863aec6918c9d198a45ea766d1951d9a39c27dbcfb71cd633343e18ee31b4e2e348f38d231d76370c87b8b6916362c745aa8b5718ea43bc8c48d8b20b6269c0a18dff207e349486b916b2082423c3f683191cde166c6cc8cb117023a5c58682bb1d6145ae5958b2717a229ec8b550d7971a16d480f90d720ca43928c4cee323ce348c75d90ef02863edc7358ccd0f86369c6cd905b1b862da487b8dff16562c9c539918914e6304463a8cc5207e34945c685b516562c9c18c8c95161a413c6168cad195e2bec0048d991d2e0aec8c65189a312423a8f3d1e71b863aec80b5065856a41925f4caa517d1353677081e51b81462669991891f2a36a4664519589f646e46c48b53232934d67e487ad1d5941f65718b80a1eb269c7038f9f193d434e44090d2a20f2204883517782862cac5938a7323b645dc3844fb79f6e2bc45b48dc31d76348c64e8cc522f5358e3238e96a1e7191c0b78e99038232145c3505b9cd633bc82d8c7521e6348a8b5d16b1fa5405e69191a89f6f39ac66687c31dc637fc80f8d9b1f6e3aec6e190f716d231d487790dd202e33ba7dbcd232351405e0a18b2b164e29cc8ed918922ef28ec5d091771da1427e5e4909e9b4f3b8c6cd86751b4e405c7db8d63171a16d469c8ccd206a405c51c8a551b8a40ec8098de1149e293487a8cee9ac729546e28de12076407c6b18ac7171a16d469c81432026293c5268b2b164e33bc83e8d350e11358e52a8dc5207e2e342da8b051602304469c9013198a411c656880f0baa38346b183671a993ede1e38ce3205543d653b814316562c9c8ed870922ee3e726d3cda715e22da46e18ebb22f643d46624da79cd633343e18da71dc62b245618b7f203e2e345668d9b21de41843888db3147246247db91a91a463aec8368dc316d243dc58d8a3922c23632836cd8b150241b42b88e8aa2c330446ff890504ba41048b0908e9f6f3b8c7358ccd0f862b245618b7f159a41846d9901f21ba43bc3888d9b14723b8c5c685b5203e34e466687c31f6e3e7c64f5189a03e46247cf8c9ea313291c5248708a0fb2a045e890729cd73b8c5c685b51a713ede2a39126a1df3b8c6ff903f1a4a43bc5b48dc31d76348c8d44da79dc637fc81f8b8d0b6a2b245618b7f203e2b346cd8da71f6e3aec6e191e716d22bc45aa8b571a4a356c69c8711199a1f0c83090dd1b6639ac75d8dc3171a16d45b48d39199a1f0c33a83c71bfe40fc87b8d2516aa2d5c6ad90570e222c6c578901f20fa3e7c64f4e6b9b16327c8928f9ea0fb29dc6088a3b1b3a3ca4820907d1a7535966b28e749f6f348c8d44a5f9502118452f4da79dc637fc81f8b8d0b6a2b245618b7f203e2b346d38ebb1b862da45788b5516ae34946ad8d390e2233343e190611f6e36ca6d3cd23193a33148bd4fb7a3c64192771c675078e338c7718b571f6e2da467385b51a72404c6778d9b1dc6369c5ab8fb716d219d41e38ce31cd6339c2da8d39199a46248f48a4f1482374c6ed8a75239e11dc8f38d231d76371c5428a8916a63f748d08d091d3611dc8098a8b150a29345258ba11a5646fc769815719b633cc24f83bf23b23e340318c3d1d2e1b840078f431a1a46d274dd03509a21ca474d8cdb0a4a36a48f78d0f202a018c2038e971c0245543704e9b97ea1ca42688477117a37544138169065e23dc6cc8c7f1dfa3a6c8c18b99165a3f044a38c2b1cf93a6e5718e9aa3b32b8c2a291d91d35376e7db8ee30cea0f1c6718b5716d2339c2da8d39202633bc7db8ee30cea0f1c6718b5716d239ac67385b523d2293c5208dd323ce362c8c4882b1a7233348e78d231d76366c51d8a851512376c7db8ee30cea0f1c6718b5716d239ac67385b523d2293c5208dd323ce462469c8ccd239e348c8098cc51496366c6958f211da6336c8168bd7174230c41d68e9f1d0a32b40528def1f061a3a816ca4d2059376e81a84d10e5230446a68a0b172e37546ed8b19189a2fd48f68cda948346247718b571f6e2da45278675078e338c7358ce70b6a47a469c8ccd239e479c6918d9b2026371c7ee8a41210e19d41e38d9b1fba3b8c7db8dc723ce2d5c5b48ce31cd6339c69185b51a72293c8f48ccd239e46245208ebb1476404c5458a8515122a1c6778e2114ee3aec51d8a8b14962a1c6718ba123a63b4c8e88cf319b634fc7958ebc9c4340d46b88b190cbe25fc66d8f9b1a7e08b471050879b1633bc53b8a4b19c6421c81a91af09a23aec5428a8923423424031840114ee28ec67181531c3622f45168b651eba23dc8aa91aa9483343c6cd5169979245a28c4cfb70cea0f1c6718ee316ae2da467385b5149646228dfcbd314ea2f745d08ba91e4246fc74f91851482234c38a8f271ea240048eb8ee69d7b22bc42b825709e23f1c65f8ea0a05b11dc1428e970dc228440e0918319b240b45a3883f1d5d37c664e8c709947328c7854fb79b863aec6919042a09310ac8244ee39dc63edc75d8df11b853ede7db8aed15de3b8c6fb90bf1a46469a795cc3f021e388469f4ee39f6e19d41e38ce319ce16d47718ebb1b862bc45b48d3920263cac5398cee9e57366c6878fb70cea0f1c6718ce70b6a3b8c75d8dc323d2286c7958dd315e22da469c8ccd15de2bb485f8b7f2026)) (q (ReplayFast.packedGroup 6 0x34c44e88c0321262d7c2b08e6716d935fe69b8fb7207e324467f8c6318ce35fc6658d9b1aa22c8c7ca4d7f99862f8c1bf8e030fae0b6470288bd0b9633ac668866520c62f6c7214c83997a1f045718b4b190615ec2de86630ece381466c8d7f16463e526bfcb4b13a2366c6a88ccb1a5e17146618d7f0dba10d47da8d3115f1455e1bf8ba509562fac6a44e679476288c2228aa306fe0fb42558cff0b0a04bc7334d31999634c28bad0b913a234e42da8ce718063494511917515c62b4c6cc859b22ad45d665e91750df6415c67f517593a228ec5d48b1d163630cc84e91751d4e2c342cd84bf1962351c5be4c3396ae2d5469b8bd5186605fc63391b8986729d45ee8a23134e2d5c5aa8db51f9e319c0848c3318c534c620a8f94a2eb2c7458d917515a5300e6658d9b16da300c6cd8d5119962c8458d8f95086a34c45718b4b0af61d9c66c8eb09a63300c6658d9b1aa23e5421a8cc715ea2bcc65e85b51a7233348678a21194a2dfc6988e090eb2307416b8af9161a31f2698caf5199a433c5108af3194a37dc5118c751c6633ba8bbcde303462a8c511844515ea2bcc255905907da194c51d8df7217e33448674baf9dee2eba601d0b91806332c6cd8d251aa2288c6638b5716aa2db47ca8aa322ee31543ac84151a6234da8bbcd9b199635447ca84351996366c5b691771b36332c6a88f95183a3ab28bbd177149a2c345a58a9d05d63ab2526c9d1151e300c57c82eb0afa320477b8c8d18363d943e08a4d1ccd45de6658d2f15ea2bcc77f857d1d5934c65f18ff5158e28346984a9d8f8227446408e170e52399a63ec5bd0f82399463e8e16983b332c6978af515e60bac45b8f4d1a1a3072698ccff19b53ede5d2800b222d40fe5118b5716aa243464890d4a22f2f944449116983b16f473fc2d71cc9300e6018e7f183a2b8c81f8fb716422c7c58d8b4b1f6a30f46698d310fc93ed685c8de316ae2d546658d251a6e2f8c4e88a23028634bc7da8c551fea380c5338a6d0f82320c3948ed117722e847e98cd120c53ed685c8b4b16ae2d546658d9b1a4a34dc6a88f951f6a2d2c5f18ae3144631d45908b1b0afa32342bd8dc51c06381416c85b51a7233ba7dac43515f1300e73f8c1d15c6332c6cd8d511f2a2c7c58d8c25082a2d2c6018ae3114236645694c039cf6300c7da8cb115393ed63738fb51bae2b4e74c8ad31701411e6f68b3d1ca929fe53f84911fa5422e53f8fd29cff42e460e8ccb1b36354481f8f951f6e34946978b5716aa2c7c58d8af515e63bfc5bf8bed1ed615f429690bf114202e48678cd3199a30f469c85b51c0a371469b8c251cf6300c7dac41516963ed473f4dc595c6288c5908b1b17c61f5c7018b4b0af5307681f8a8f1f6e332c6978b1f16362bd45798c1d1f6e40fc5478dc5142227448458e66983b2fb465b88a1061e3072733ca23199634bc6638e671c66381470485b514760dfc69c8ed1199a2e848314e338dba050c53986531fa62eec5dc903b9fea29b47684dc5963e2c6c77b8c7f183b30746694ac78346380a81fcccb16da366a733cde3199634bc6688e6720c5424e84980990402321c6e44a4d8e523a5a733cde3144631d457a8af319a233bc8678d39144232942da8e671bed43be2818c151ca9399e702910b1979447e0ab911ea1171ca48454f6596422c6c57187e49f6f332c6978b1f16362bd45798fb70b7a366c6658d511f2a0b5c3ac8e65086632048454fb79dfe2fb475f857d1142334c4a38b2d0eb210d475650cf999634bc8384a23a1722d5c5aa8d5b1a493eee53982d9185938565a48eb09ba737e46e9502f9ace33dc2e24cf995c63e64821cd23208533266e38d511b362c9466450b99b8e42e46cd8cf91aa137fe80d90609afb27cc80dc7c3199a406c6f18d7c9b8f371c6e18ebb1bfe40bc70a5111a222366a510ca21143a27445118fba9d3f33dc697cad11a5e366a6d3ca27194e47528f2cfad0a593e266718f8923ca3a7c6d351e599c6339c2da91e49f133e2467190cf19c6339c2da8d39199a41c27c4cce70b6a43245bc505f8ca62db2867cdf91ba6433c5ba8ce70b6a417a6ddca9516d9433e5eb90cf146e3b5c8f150cf822e151c6fc8a7320ba476c0c6819b208623247a88d231c5a1c1c4878cdb219e14046dd51e59a7233347d38b789b9f29cc5318a9515323fa40f28dce9daf29cc8f85027a04e403a809cc9d19ce362a74fcce319ce16d469c8ccd20e1417e6818d391999369e671917b198a369c75d8bd71bf2374c82f8e9f1bf2374c671917b198a417c67385b520263b5c6fc8dd317ae29cc6f78fd323ca31545d08a3723c6151c65689cf00c22bec78d8f89001230f47288f7319f631347db51e59a7233346818b749daf362c64e4e9f93a241748ed818d2086339c4648f511b1616d47918f31121e15c42a3819b1d3e36ec76b8bb11746313461f8d09054e396c6578cad181647947b28d0d17e2399a72dc7bf1cb5404e4648f510e0e478c7984fb79b4a2fc47344da79a46410a65dccbb1f263b8e5918cc09b3719d41e38d9b1dc62e342da8da71f6e404c69c90ef149a33bc80f901d207e2b1c52a8dc52076269c0a18de115562aa45258c2f16562c9c719503f971a16d469c8a551b8a40fc8098cc5182231845058e0b1a9e411c6564a4d971a16d469c8a551b8a40ec8098de1149e) (ReplayFast.packedGroup 6 0x34bc57a8af31712425c175857d116e308c7a68f071cff34340a98e7e947b2f5c6658d9b1aa2288c0a18b2116363f4c5b68f9518aa2a546e48a3d147632f421a8b4b227615ea81ccaf515e6332c6978eff0a5a3afc82a8b2d184640e282ac7c90bca365a726d0b91a4a2d5c5aa8e4d1a6e415456a901b1772300c6cd8a230e22332c2e28af117ae3dac6668d390b6a346486e82f10cd63e4c7028c831bfe29f46bd4d199996339c6018d9b14462bd45798a21194a374c6fb8a371da2468c67f85851c0a1b745b64f6b9806366c5118ccb1a5e331c57a8af3219e3dac8318a21194a374c0978df7146e3b4468c8b6c95ab42e46f1905517722d5c5aa8d251c9a34dc63a8cef19a234e42da8af5219e28845798ca51bee300c6e98a371996339c6cd8a230b8a3b4456a8af5219e28845798ca51bee366c66585c506d6371470284af1f252b5667f86fb1b8a3e4a641ca23199638cc5b651a3999606f45b65055a0aa468c511814314e63f4a8d1cde318ea2bd45798cef19a234e486785b5144232948d18df69f57288c0a18dd314fa3f4a82acde31806415485c8b5716aa332c6cd8d251c9a34dc2e28fab1f2612bc601905f1c0a16d469c8ccd219e320c6e9505599a2433c6418dd29f5742e46f1901b16ae2d546658d9b1a4a393469b8c03144608745788fab190642e46f18b5716aa332c6cd8d251c9a34dc5118af515e633346688d390b6a339c6718b6d152a194c70285850cd61a6c67f8ceb20aa406c511821d15e22b5486e8ba3230941565108ca51bee28dc82a4fab9ba6433c6668cd11a7216d46738ce31bfe417c70285850cd61a6c67f90dd19d62e947fe91849bff37fc57a8af313a236cc6fb4c8395ea433c5108af3194a37dc6cd8c7519062bd48678a2115e632946fb8a371446332c53e8b6d152a2a447688bbd1b45320e6778d39234616d2726cde31806366c6ff8af515e639346f18c4d190634e42da8fab2172332c6268d9b1a4a445c5b64fab99a2468a726c9d11bee42fc6d990cf19a229f48bacbd91446050c6658fd305b22db28d1cc03219e374c6cd8ccb1a5e17146e28f93234645dc83151a3946e339c51187ed040e38148d18cfea2ef288c3888ccb1a5e2bc48f1908c9b8b433c6018dd31ecb29dc51b8a230e22332c6978af11b3a4232641d0b91996366c6928c7519de445c5b64c03a172332c6cd8d2518ea2d5c5aa8af515e6300c6268c83199a433c5108ca51bee3d9469b8cef16da445e5ec8a2306e62d5c5aa8be305b23a0c7228ab918ce318c55a8cb794e628aa7b2cccb1b363d945b64f6b95ea433c5108af3194a37dc6268a23043a332c6978af10cd6418c5d08bd71b2a42327b2cc8318ea3d947b58a7319dd3d966418c751eca194c6774f65952a332c6cd8d511f2a10546418ccd18062c8458d8f6515c62d2c65b857b086a44ea7b2ca951996366c6a88f9515ea320c66690cf14422bcc6528df71806288c6978cc71eca28ec88b4f6598ea320c57a8ccd219e28845798ca516fe33bc4ed8435082a288c0a18cc5198e382465e82d70b6a37bc65687c91eca3ab289dd13b0ecd32de57a90cf14422bcc6528df71476288c6658d2f198e445e88b8af5219e28845798ca51bee3134511829b199634bc2e28a3b1b92418c178812f1f26455c67f51179b92336c33590629ecb3d141004dc997423b427b5cccd18ea33bc57a90cf14422bcc6528df71446050c7e98a2b177229b454c8ed094572ea40a18fd31fd22eec5da81e51fea28ac7704c83a17234e42da8c031996366c6928d2f0b8a2d5c5aa8af515e6320c7b580b91b922d2c7b291171f2632dc37d8dc51a6d32de6cd8ccb1b922b8c5798d2f15ea320c7b580b916963d9465b830f1dfe28446018b6d151e306c0b18b80a22f42e46f18af3199634bc57a8c831ed602e46e48b4b1eca30f45718b21163615ec5bf90bf219e3bfc2be8d390b6a339c6018c4d1b363494511837305362d5c5aa91171696366c6a88d311711445e69b903f1b8a33fc5f2911717723a0c5b682d919a1371661e8c031996366c2e28079028e330c6e28e049b9342e480d8af315ea320c5bf90bf199634bc77f87491a7216d46738ce3180631346cd8d25144624f42e28b5716aa2bc465e8dc916be45dc6658af315ea320c6978eff0e162c7458d8ea6a2ef3e4c8bb856122ea34dc2c2866b0d3633fc86e8ceb09563ff443b8e4ca2ef42e480d8ccb1a7216d47028ce715ea2bcc6978c831dfe1d246e48b5f197a2dfc85f857d0db232dc6018d9b1a4a35445118b5716aa2bc42039177080e338c6268a23127a2d5c5aa903f1922318c63387a11f5635f480d8407144624f43c48af102661e848ae8ffd1c753eae7d58e4aa2ef34dc6989177025e437487a909d182634d28bad01b0ac23134511893d16ae2d54578903f1922318c63387a11ca6392c7fe84ab21ba22f467f4fab895633fa6e4c0991b9138ee64f8fa31f3e057c0578e3b19d545de6cd8d511a620c3c66585c519fe307c8bb8cc3168e308c7d54c839b36332c69c85b51aa22c8458d8c831a1e42e46f189d11b36332c2e291751f2634e42da8ce719c6300c6268d2514460dcc14d8d2f16ae2d546bf8d9b199617148ba8f931a7216d46cd8d51199634c43e085c521262c345a38cc31f2a10d475682eb19022a742de8e16a127366c6a88ccb19ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca487a8cdd20ca1584870903d170a32fc7144cc7a1ba3ff48608e1d14f63a9e75390e0a1eb45d475390f521c136e68ba8a23028636e41398fd31a8e2f445c290e09c93378c6e3901b199645d48668af121c62ddc5948cd11c9233747fe906521ba43848478a731b8e406c85c8ccb22ea350c5bb90cd15e22ca47248cdd20ca43847fe90dd0cea0f1c6928a23198e3aec5ab8b55170a1b6452a8c7f207e34dc73d8d0922da3e546644a559bc6371c80d90b9199645d45788b77219a2ca47248cdd1ffa43748718cd11a8619d41e38ccd1a4a288c6638ebb14aa1b6463f8b1f1a122fa48918de31b8e332c8ba8b291c9233748718cd10956406c5058d0500123864578917516ee43347fe90dd21c633346658d430cea4544511893d0286331c75d8dc3163a38a4616903d1b6e1e847258c4d12123e6c01e8b90a11f2bc48ba91511996350c58a8b1314aa3154713908f063229e42198d47170945b6506916c963f42e48ba8d251626288c1b98b5716aa2c7c58d8de517ea334c7408d37189a2f1c5ec8e829b732bc48ba915116362b8c6dc4e49a2ea39246f1917521c643d46684e49a1c23a9e6f1917521c6288c0a18b1d16363a9c25f8d471c9143d680d8bd114f6332c8ba8af122a2350c5bb8a230286295487a90dd16b20c647b28fd296b32bc48ba9151163a2c6c753859b1b3232c45ac8b809ecb389c8474c039f2a332289bca3717a644da73dcb1f16362fd4612812f1cf5433e82b8cfea2eb378c8ba8cd1219e300c6e98a771bc63d948ba8cd1219e332c63a8cef1a7216d46738c031ba639346cd85c521f6378c85c8d9b1aa22d5c5aa8ccb1a4a3d9469b8c7522ea33bc69c85b519ce34c457a8cd1219e28845798ca51bee300c6e98a3716fe39346978dbb231645dc511874904b631fc6868cd718da36928bbd17719962c8458e810f188a03147ca517796be040465e91772276418a87dce0521f6462c52f88311f25462e85c8d5116ae2d546658d251a6e34c457a90cf14422bcc6528df7146e288c3888d2f15e236ec71a918b213a304c72a8c791bcd3d966658d9b1eca2db26c9cbdb11ca364a87dcde315ea45d466890cf14422bcc6528df718ea33bc69c85b519ce39345908b1f163630f4292836b197a33fc87d8d2694bf2bd48678a2115e632946fb8a371446269c3888ccb1a5e2c6c5788f9d1da2418c5dc8b751a06297c84e8d3b982234ea7b2cde315ea45d466890cf14422bcc6528df71806374c51b8b7f199631d46778d390b6a339c7268d9b1aa2288c38885c516422c7458d8f951eca42e46f18ccb1b3635447ca8c5d15ea45d466890cf14422bcc6528df71752300c6e98a3716fe31d46778d390b6a339c7268d2514460a6c69785c5163630cc6f18ccb1b3635447ca8af522ea33448678a2115e632946fb8c7519de34e42da8ce71806374c7268b1f1636320c05c8d0d1a3e37fc61e81bd196d320e6f18ccb1b3635447ca8af522ea33448678a2115e632946fb8c031ba628dc7268a231a5e320c3ac8f9d20c639fc5a5843515f130ce65e8c3306fe42747ce906302a630446ff8d3b08663e4c66a8fb71ac233fa7b2ce05086a37ac7b28b5f1f26029c6228e190b3631226ffcaf5219e28845798ca516fe0b5c6fb8a371446332c69787591f3a39940a9906299072c8458d8c3d06fe349a8bad0b91a4a2d5c5aa91751c9a320c80d8e4d1806332c6cd8d511446050c6978af515e627446fb8dff1dfe42fc53e852d219e3334877901b15e62bd46fb90bf219e333469c85b5199634bc4e88eff0e16300c6ff8a7d1b36288c38885c5163a2c6c5788d7b15e62bd46fb90bf219e33344e88c15207236dc51181431bdd35ee7028d7b1cf23e4a877d0dd17ae3f4c7ca8c551b2e1f246f78db6a2eb34dc53991751b352ef61298fc8a0bf2f8c16c837f1fe932de6698cfe95332a5454c8cb69a3329cc6164c839806332c6cd8a230b8a320c6e98a7d146e346482f8bbd18aa30f454a8cc3184643bc5a391e4977b3b445de8bb916da2a446d1505f9a323054641905f1806374c51b8a7d15ea28745798ca516fe366c511814318ea33146638b1f16363eac7f48bb917962f4461a8ed1187a468c51e8c151b36354463a8cc502a637146658d2f163e2c6c5964dc599fe339c80985b5195a1a246e280051e9233547398bfd04a638326e2cccb20aa3e5251ece0519b616d467f8cad19a62fd4344848919aa39d266bcb1f16362e9c5d28e7b19fd36ee5118ccb0b8a30946118cff19862e940de8ed09a33320c68c8c031ba628dc6cd8a2319962f5c7ce8dbb1f55346682f8c031ba628dc6cd8a23199634bc58f8b1b20c6333469c85b519ce381468c8a371996288c2e28c5519ae2f145dc8ed1187a2a5451e8cc299af406c62a8ccb1a5e2bc48318ccd146e288c4d38711163e2c6c5b68a951da22e9c5d28b7919fe3e7c6128cd714be042c84e8f851826395268ccfab178a2ee47688c3d234633fc596cc2519a6042c7c28e55208e1b045964a3d98462d1c7b5d1e51ca9417e6018dd3146e366c5118ccb20be3eac5dc8ed10dba2db2641cd9b219e333469c85b51906406c8678ccd1ed634e42da8a7314793dae7b590dc9907320c7024f6b9b3635446988ccb1f2a39fc21a8eac95ab308c5a390969cff332c6978af515e60bac45b8e7f1e9944ee5a58c151996) (ReplayFast.packedGroup 6 0x382c5cb8af0a0372ddc568907095e3203c5784dfd9f462dda6d7ccf71abe47741b98b29164a2f646d78e8319822f8c66150dd9bc216d40f88ebb1b86323c8ee814319ee29cc86e8dfd095e2d845ec8fd29bfb37842da81f11d76370c64790dd23ba050c67b8a73227a2d845ec8fd2a1bb33dc8638b61095e44f25b4cb7715a234e4666907095e32bc473a511b96ee2b446cf83c719c63e640f885b51a7233348384af197fa2bc47064ccb96ee332c88d8b691446437488d8b69144629ec5e88ccb16ee2b446fe901b21c629ec5e88b15162634948788143229233c40078d0d14f231547e95149a292191c74b86e1001e321c6868e2916e2361481e8c4d117a271481890c2a1c73334871501ba38633348384dfda2362da45118a7b17a2332c8668b77165237f458690e32036333488991c319ba2dc421980c3190233646398eb09bfb446c5b48a2314f62f446658dfd1702003c6868b15162629e462a8a7b17a2438c6668d2521e2050c7f34dfda386333487150dda1ba33346fe901d1a4a43c40a18bd114f6470c8668b15162622047cf8e1d18aa29e42198c811ac537f664f8b76a38744ac8898d251c4e470c8785031a19a2ca48898d2519ba43c437584ab0ac224f48188e4b10ee37f2519cf9f193d2da688d8b691996350c67b8a33154e31ac5a491dd02862b2c66c8b8918aa439a519cd4319ee357c8ee814318ce28cc62a90e694672b2c1428cd91d59453e5a5914e98cb350c8ee814317a229ec8638dc1134e028c7e7802102fe31925b4ccd121c5446e8708ccb2235417e551905ea2372b2c642911b1d2e11a47e34acb959e2b2c0e08e970c8e3b0a88dcacf159636647e3816f1d81332e6658a229bcb305488d8de4a1fb357c89a8c6b154e319c8a082851d59450645b8cb119ca166c8a08d96a26b30845a490969997332c18c8d9f078e338c89a90fd19b607c45b450c796522c9416c90c696d316d469c8ccd1e1943b65948b2521d943f66a191dd0286367c1e38ce316522c945398cc11986194c7e98bbb158e3c346668d390b6a07c487e8f9895e330d47f4513599960c64895913515e231a45b48dc31d7607c42da8d39146544d689a8d2521e23334871502f95e2437c817506595e240ba80dd01b20c934ce6998dc6a0c3406c830517d9afa45f266eccdd1b8d359e5788d670b8a2e546a58a7119ee34a46af90a916c6330460481a3214e2a9c5f38c671fea31543eb865316c2158c4c98b3513a2290c51f90a519d240646bb8c13213a2d726bbcd4b18e232746bb8b0894872cd46b385c519ee42a45b18a711a52068c8538be71fea1f5c5b08d5f154e319c66089930ac6194c62a8bdf18122eac5ca90a519d2199c778855113a2352c6388c9d1aee2c245e28c131dca42745218b5ca1872bc48614de395e219d46748e5d1f2540365788b62a173403485c4f0f9afa3c3a760caf11d813d065788f409f3f406c7cf4cd19bc63342764caf11d913b2e5788eca9e8f2bc47a34f0995e23c22761caf11d8534866be8d209bfb2bc46fe4f0195e23c026facaf11acd3e8e6be8fa29a4b349485c4c8f95e22da26cfcaf1172944d65398cf71c4e050c7e98bbb16523e546648ac721fa4522519cccd16ee2b448074f0d96ee2b4480750bb947642ea873cbd114f63f4a665cde3199633448714ccb9996350c8ee814319ee2ca459290e714e63c345198ccb1a8633dc5398ac51b3232c47b98bef1ef644d2519c0091bce2f146098fd316c243de66082d919853c365788a7314c62ddc5688d4323ba050c5ca83c719c62ca45928f0d21ee2bc45398d4323ba050c5eb8fd3164a2ca46608cc315222a4c8ed8a63172a0f1c6718d39213a16d45ee81f11b4628cc7cc50f7999a4372786cf0d1f4e333469c909d0b6a2f745e8907503e23f4c0c68cc11f32330c5498a911466368a86ecb7715a2403a519ca33147608546c0ca3f14863b92873caf11996350c8ee814319ee2e541e38ce316522c945a590e72036332c5bb8d8121ba2f5c6a18cf71abe379c7e38c051826302c5b090f71a7236dc2da81f11d76367c2788c66a1cf439c5eb8f592096323c69c909d0b6a29ec0f88fd3198231546618b8905b2194c45b8b6119b634342578df4991f333487150e79afa3e8c5bb4f5996ee2b448668157213a3d626c0caf115c62b3c565800906ce36647a086471d31367e5788d4319ee2b8c6af91dd06e62e541e38aa7130a31ac6cf8d811a12412c15e8be51b5e390a87bcccd21c5332e5bb8ad11446332c87b8dc31d7607c42da8d39199a41c2665cccb21c5288e6f18cd121c5332e6668ccb199a2d2c51190b91afa34948788b7722ca45347d190e70c8e323a511caf1172a0f1c671902b16d2370c75d81f10b6a34e2665d14922722bc46668b95078e338c8158b691b863aec0f885b51a7144e685c8d7d1a4a43c45bb9165229a44e2578cde320362bc46658a23028645d45bb91511a86438c7fe9149171e2d2c3b38c8f19b20aec57c8cd118aa29cc70e8db921b93ff680d8ccb22ea43345bb8af11ffa378c6e3901b199645d46638af121c643345bb8b2919a2423c87a90e120ca33727fed0dd1ffa434c75390c0998f378c8ba90e3198e3342869d01b22ea43345bb8af121a5331e80d9175199643345bb8a2302862bc46638dc72036392466591751a862bc48a890cd16ee)) (q (ReplayFast.packedGroup 6 0x2cac5938bd91982330c16c8fe695fb45047564eb996062c042e386471d722bf469791dd02862e342da8e9f21ee31748958def22f633147678caca1ef366c74f8b611a5e47740a18b2b164e44ac5ec90f71fa53ae65c685b51a7231bc5668ac314e629dc6778db31d723ada895cb8d0b6a34e4677917a9fd70bc424f859b1ced3cf679e8f4718423faa6d0cae715d23832771cdf51dc64032880cdf50b8a31ac67b4d1789f642e468b4c03a2f634e467751659a8237b26a8cd511b37332c6cd515f97aa05fc6da4d4382ae3e8a57bc87b15ee39c2882c42b220937862bb832b1ced45465ea8fce9997332c8a88de11a86457c66691651bc2350c6928c0322be33348808da12256325c3358ccb22a2457c6668de11a86288c89c911a992f325c6f08d431446332c8888b7314fa444c7e88bc51996325c6f08d43144644445b98a7d222641d487090f118aa36848ad912aa203408c69c8c8f2201444e8af8ccd2226063451150f1a2be33346f08d2521e2446c5948e1d21863e548b68cc8a227300c6f08d43199644446d0912b1a4a444c88d915116ee2b3c5948ac5229a43c46e890572186387462a8f9519922a547ce8fa3117a440c6f290229c3b37846a18ccb22a2325c511911116e629f46d0912b16ee439c7e98e1d21c22f2c7d18db7117a2e142ea90e31415300e6928c03028643c46668f0c992f34940a190f1199a457a601cb291bc2350c5118c0317b2332c8888b7314fa3f4a601c2d91805378666591511bc2325c80d8cd114e6332c58a904b1c4e454480d8ccd213a43fc66890cd1bfa2e145058d9f078e338c6d08d390b6a07c46168cda992f440c666915ea19b43345678c97158a470a616d1dd028633dc6168db70baa438c626866b1b5e2d8258acb1515a243fc8ee911b1b3e0f1c5948b251a6634e42da81f11d7643f41df8d0922da330466150fd9a6634e487f91dd028633dc5398c2d1b6e43f46058c0f1a8a31945b050fd9a662b4487e909d14e643fc8ee8143185a36dc1298dc31a662b4466590fd213a3f148628008962b33448af4dc39a6634e456890ff23ba050c66591510fda29cc6168db7181a0cd48718a0b18c2351487eccf718ca2d841cb90fca1c730348714d33999a34ca568cda11b3e0f1c6718cdb03e216d469c8ccd22bd43fe6d08d9f078e338c87f8b7715a2370c75d81f10b6a34e46669070a1ff336c0f885b51a7233348af4dc39bc2370c64790ff162a37846e18c8f18aa33dc66591471bc2370c6478c5523ba050c67b8ccb22a2304480d8ccd19a2431c5b0866b1bce282c5cb8ce51caa301c6f78e75101e36da8a3cd45228e33448638b61182a19ac71390fd20952c5669c8ccd1e1943fe62a8cf7199643345678c97158a457c66890c716c243fc8a88b15162612bc73090c50fe2166c35a86e71cee365c2bb849f1e8e383c6108c0f1ca943fe8258dfd238723948e14e27a19a2b3c64b8ac509b6470a8adcb151626456c6f35113a236332c5678c97158a28e48e1cd211b6536865bb8ad11b4233348384da19b42288c665911116e629f488d825d147231048a891c322ca45346929113177243c471390bb0e22050c7f48215145e38926d0cda11a7243fc6a191dd0286332c5bb916f22be33448768dbf1a8647748b7915f19a243b40a190db1e1d36fe5b98a7d1fa62f5c7d14da196ee2b446669070a2bf2ddc5689070a2df2ddc568916f22be412c6a191dd0286310488d8ccb22a2367c1e38b29158a2c9453990ed185a439c6db909d066a30346d0800914163dcc5cb8dbf233a3424660916d198545be6689070a28f2ddc5689070a2bf350c8ee80d5028633dc88d8ccb22a2367c1e3901b080e334487690e7213a05bc6088da10db231fc6908b7314fa457c8b79146a237288c6658d9f078e338c5bb8ad122362da487590ed19b607c42da8d39199a41c2875ca7319962da46a191dd028630b488d8b7722a22b146998ccd1b6e0cd48738fd31fd242745e28bd7186a36840048a0b1ee6382c6df8fa3101e43ac8d64d3396ee2b448384b69a23645445bb8ad122562da45bb8ad11bc2440c666907096d32da4692911114e62b3c5948ac5164a43c48b2914d028634cc7ca8dd11c6633225b4cccd20e1446e8a8911b16d2350c692911116e643045b48d4322222dcc692911b14e645448668b292036136c4728ccd213a37f4878816f18c230440a1800914160d9c6588e0b172e3da486e8c2d1b6e203c578866b0fc627148d68bfd1c1a3a3c2a58f431fd543068608cf118aa38448668b77162a2c5c58985c11f461fb473082f501861fc46468cd91b22349c22d8f469c2343840b790dd1ada3f1a678cb7715a233c45bb8ad11c22050c8788ccd20e138465398c2d1c2205bc5bb8db71c3a302c57d8fa314161fb48714e11999a3842678d0e120e23334878814321cd3d0e5ad8f42a1bb31548c04b69a236378467b8b690b6a07c475d8dc3191e43748258cf118aa431c5b08b4b227a2e2433582eb1bfa44fc7ac4cf19bc22da42da81f11d76370c647911b21ba412c67b91dd028629cc6788de116d216d40f88ebb1b86323c88d90dd209633dc5bb8c4d1b5e2d84335914917ae3e8a8a4d1dd028629cc7e94cf199e245445398c2d203633346db8335219a303c6908b7309b623946a291491bf933c65b08bd91fa545267e38a0b21c7) (ReplayFast.packedGroup 6 0x473c1e38ce31d22336c53a8dcd1f3234a474f8ce70b6a34e46668a611f4e3adc6928d8f09f6439c6f78fd123962b847ca8c55186a028c6f982d91b122d2c21a8fd905d615f445b8b9d1df2323484c907120ee33146e98cad15c6303c3e48f6f1146310c45a80f7226a47746ad4e919996473c1e38ce31a523a7c67385b51a7233345308fa71d6e363c7488ced1eaa45ec64d83011b5a44946f991532196472e53a8dcd20e5326e66591cf078e338c67385b522a6326a676cccb239e0f1c6718ce70b6a34e46669060a1b30ad486c4e919996473c1e38ce3144e3e645718c4119ce16d46948e9f16963a44175857d196232045ce8ef71df2323477e909922a633b48e58a271d220bac640857d1df232348e783c719c63e645a58ae31fb6473c1e38ce3144e3e648b885451d2215f477b8c411d9a306a7edc8b520a6310a8e5d1cb188622d42bd84cb1fb545c66658d9b1a5234945138c411d2232c41758c811d3e2e742be8ef71df2323427d9099239e0f1c6718ce70b6a454c6768d5b18c6166c7cc8b4b15c63e6c376857b187a310c4578ea9189a45c48db86fb198636248ca8be315421f5c6288e82a2e33b3460d4c519c621c3a676cd9b239e0f1c6718f9916962b8c6948f9b1a2e33b466591cf078e338c7cc8b4b15c63aec6948ce70b6a34e46668d251d3e342c66f8db51ec2025c8e58d3f221e310c3d08c510af533b67c9845b1fde1bb46138c291835472e57190529d233a445134ca79d062f8c5704a27999634a474f8a27194e35e48e54e919a52473c1e38ce31f322d2c75884351f292e766658aef15da3d328d8cd291d3e3402720c5451a7536a66e690e6a35b13448d64ee398d23b8a857d0af1b3531a66cd8c69215d2b866cd8d291d9a3e6c66151cf9a5242e483250cb99de45ea52bcfa716f129865238f5498df2fcc5818aff1ef941866e9907120c236ce5618acd1b6631ba7afccc118d237d2667cccf20e1469e36981731f7e3a926d3cccb1a46469c6d34e159562356c6924b3b99962d2c22d8fef19623dfc5c48b3b1c293d568078b751a0643465778aed2395423680791d52119373666581431a5242e483283c719c6339c2da8dcd18052bf669484151f2934466888fa49e5b2eec5598fce9e63332c0a18d29217241941e38ce319ce16d469c8ccd1b1e23248ef8f3094433c2c6778fa4a3bf34a474f91de9e4b10548ee4dcd8286363c85c8dcd0fee23247928a211e5a44b47984f2d9b36332c79281431b1e34a474f90b920ca0f1c6718ce70b6a34e46668f9b1e5a3e4c5108f951f4e2f4453d8d251b9a1fdc4648f3114b622047e78b79232a30541788415226a356c4c98afc9e5b332c7968f2523aa050c69490b920ca0f1c6718ce70b6a34e46668bd114f6349474f8cdf21a13c9666581431a5242e483283c719c6339c2da8d39199a3a7c80751b99842305417890469d9b34a45918f949b1f332c69490b920ca0f1c6718e9f204e37e28eacaef15da47528efd00f14413cb66cd8f2d028634a427d8d171a4a34b47cd91df1f26363c76691b905e23e544c98563082a365c3738cb11d593b360a190b9143a286c5e88a7b1b9a1fdc7c88fcf112e3b6a857cf9b215e3e528efca1d14362f4453d814321723e4486882b51db5363e0a190b9143a286c7c88edb1996050c6948e9f217241941e38ce319ce16d469c8ccd1b9a1fdc70390629a2f2d4c6968d249e5b366c5e88a7b1b9a1fdc0a190b91a5213ec4648aa722be03ec6da8f2d1a2e363c8ef83c71a4a318c6c48f9b1f263b346cd814309f637343fb915f1a522a9c6928d89119242e45e88db518c63e5420a91df1f363e4c6108c1505e239546598f249d9b332c0a18d291d3e338c0a08ca31a463aec66d84af1d9a21ec22d8d091eaa3e626c7ca1d143637343fb814321723e446c78eda9e4b2d245c44f2d943a286c0a190b91f223b6c5e88a7b1f22014c6e680610fee23247968f25028642e47af8141224a381c5308897225a3f3c15a8a572196473c5708eeb0ca636a472091b114da38c45f58be7173a33b474851b19f22014c4648f2d1e4a050c85c8141236245c45ce8e91154233b63ec8ced1572354a570cf5f0dba3baa720cf5f078637344008e3f1c82124c1e951cfa17200840bf8d529b3b36746e94aa9955232446949064a1ab2a1454584dc955740bc5548aab21a9408e21a89db1edd421653e82d917b23f4a736c5bd1cd93ffe5a48b889d5f30843738b49182e1d6472a8e570cd62d043e48fb91d5e3b1c1008ae91ffd35466a8908516c2408c832500d9b362c8c661900d18d23e6a519ca4b1465467e21a8f0916923aaa62ccdef195937664ed82d71f0144865259120a0932aa482451e194e62f5c8f04c2f985e31646ec4d6b950228e46b55197946e465a8b1cbe30346458a8b4ca7522d137ce6f9919e949f293c80f91ce9fef2ba47fb4fbf95c23efa621cae118853ef65448fbc973b2a245ce4f959aa233dc7ca4f9b99ee17125cdcf9b1735454e69c91529b4729cc6d14af7897e2bda56ac50315a93e1e5d08f86a36730348d951718dba45c26ceca771b39422e208908aa26f170489b4e139472384a6a7cc0d1a9d41a653d9068a0a3303c828509f94ea427a7ceca371f3941d653d9074a0bb37e482e51dd9326158c7578cb31b2d2b1e3298ac69a5f366c69791dd0286))) (q (q (ReplayFast.packedGroup 6 0x30341e38d09194235e45fa803d02d239d25cdd1cf078e338c67385b51a7233146779013195a373468c5153988234a48e783c719c6339c74f8f0b19463e948a98d8a9ef334a47cd86351f26007423583ef189a2d247bc8e991a52473c1e38e9f1bce1b645058b971af234245cd8ebb1a46369c5138df1194628ec29289b31cea3f4c5d38ed49af330a443d8ff89ef334a48e783c719c6339c2da8d39199a3a7c6088a569a23473c1e38ce319ce16d46948e9f1822302c68851b197c6068c7184d9b97c60dfc71850279996409a821cccb208532ee65d8d9aa027332c8094f8999963e228d2cccb234942c666590b09bf7332c6fd4f4d99963d3265ecccb19793e4e7c98d9aa09b41346cd4ce79996339a783cccb1e0d3dfe6658f7e9edb332c7b64ebf99963afa661ccc31b352fb66658bec9c0b332c7024eff99963bfa808cccb15162a148088cbc9a47332c6914dab999636aa748ccc522f5373e7ed9076a0472d447fc4e9999963a648118d291b9e30ec7488ac1157e473c1e38e9f217246c47bc8dcf1af2408c0b78fc7001232c467c8fdb14a63cc27bccf89170a3c0436c4d79999634a474f91cf078e338c67385b51a7233347d38b791b36408c6948f9b1af23e4c0b78fc714162e5c0048f791eee3dc46a386d923623a446928d711f62127c08f8d5b1886116c5a88d2715ee3fe459c8c1aa363332c8e783c719c63e648214cf998aa34947568fff050a356a74ccccb239e0f1c6718e991f32410a74cd0231d221f045608abf15c63a6437081c1190a3f1c0b78f409af3332c8e783c719c635e467c8e9115a646c47488ac1157e3d043704c938f823e6466d85bd185d46c66658d792046473c1e38ce32362348c6498f98a36334a474f8c9d198a34026bccccb1a52473c1e38ce319ce16d469c8ccd1d3e41c46bc8dcf14e63a444e88a1d1b1e42e46e98a37236233146ce8d9b1d22274451b8dcf1a523e6c76b8bb91ea136766ce90811996408c6e78e91239e0f1c6718ce70b6a349427d8bd9179636246578cad0d1234f2840cf1d1e6242047e883331b793d467668f51198535e66658dcf14e6408c61d8e9113a2473c1e38ce31a523a7c85c8d79199634a474f91cf078e338c67385b51a7233347d38b791996294c6e78e9113a2287469491cf078e338c67385b51a72333474f8d8f217241c476e8dd311ca3e1a6bccf891f32348c6bc91a5193a374c5eb8cc5146e47c46ce8b7a9a7b3a4419e9023181634a47e48a0b1c163a1c3e48f949b9f332c8e783c719c6339c2da8c029fc72adc7f14ff79fee3c12892d12519d92ed63948dd29e3734a43ac8f94a2a7332c8e783c719c6339c2da8d3919de454c6764f519d22274451b8a730e0e273c8f88f511e362ed46e75023999634a474f91cf078e338c8119013198a340283ec5bd20f93abe4a38fac9a2334447854c4796a2187c6234c01850a3ab2653c7d715c1408e6948e9f2046329c8a98d00994f332c53a8d29239e0f1c6718ce70b6a34e474f8ced19de34028a9cccb239e0f1c6718ce70b6a34e46628cef193a449466d8d2299db37345e88fd2a04733b48114fb189a23ec2811cccb1b9a34a48e783c719c6339c2da8d391d3e439c6778d009aa744d46ad4ced999634a48e783c719c6339c2da8d391d3e33b46658d29239e0f1c6718e9f1aa6332c6948c551b9a3a448e783c719c6339c2da8d251d3e13ec6f78ae11f2a0b6416b8fd91b1222dc81187c9195a33146804d539f32348c64e8cc51a0133b66778d00a24b194c5704e919996473c1e38ce31d2244948098cc522f5449669291251ab613c48e783c719c6289c7cc8fc7001232c46c851259996366c8928ced20ee473c1e38ce3144e3e646948ce70b6a34e47cd8d1716a2432c5eb8d5315c63f6c7c888cb22a6332c6cd8d29239e0f1c6718ce70b6a34e46769077224a432c7ed8f9111962f5c68b8f9b1a4a13ec6098d89194e332c6028c01239e0f1c6718a271f3233b467385b51a72432c6a98ae316a22c4422d8fef1b323df41a08e98994f3e4c046890d194d454e8a98eaf1f26116c69e8de700121b647bb8c9b1ff22ccc4788daca2a7473c1e38ce3144e3e648a98de69d5f349427d8ae1212e2bf46c45097811a24345f18e829fb72f5c5398fd299532fe46544d5399963a448e783c719c6289c7cc8d291d3e339c2da8d39199a42e47c48a531ea9449666591cf078e338c5138f9919ce16d469c8d25224a332c8e783c719c6339c2da8d391aa6432a892cd5b224a3f6c86551259b36332c62a8ced1d22473c1e38ce3144e3e646948ce70b6a34e47cd8d251d3e42e427d8b5316a23b347ca8cc32196194c16c8cdb1b122cec89284351fde304c1a686e71d5618b484b918d1d5e395c2be82010d3605bc2348b07168a3be46468c871b063e246178ea1236d354e62a8d2509f62d2c5748c131b12314616c8ae0a36f058c8b8cc4311693f6e6cd8d291f36349427d8c271842330c16c8d88a2a70024892cb4b1a5232c475584351f292ba61428b0b1ada3aaa654c6d919522b945748f0499db33b45c24dad8446306a64dcf710dd933b651391cf078e338c0048cb11f3234a47ca8b4b086a3ac2630cccb21621b646304e919996473c1e38ce319ce16d469c8e91219541de6658d291d3e473c1e38ce319ce16d469c8ccd20c53a466658bd1144e) (ReplayFast.packedGroup 6 0x339c2da8d39199a3e9c75b8d9b1be63e442f08a2714e646c466d8f1b1ab63e544c98bd914c63aec5ef8f1f1fe641dc6948f9b1d9a330c6928d1714e646c46ad8f951326289c8e783c719c6336c78d8e231d22361c0048cb11d5941de83b83651d0a31340e98ca1091e33847564ca798a22f645398fd2a36331445ec8e99236205047f34d179a2e31448e783c719c6339c2da8d392195345e74c8d1715462b8260fc87b183d345e6948d17194e2d248e783c719c63e6c74f8ca31b4e3aec66d8f1b1dde34247ca8435197234a468b8f0b19463eb469491cf078e338c67385b51a72333474f8c112196295c6e7918f212d3eb64868f9b194e473c1e38ce31d3e369c66d8ebb1dde34247d68cc317c62d244e88f9522a63c6c21a8eab05d615f46a39099198a473c1e38ce319ce16d469c8fc9195e432c4c28d19231e397a65cceab1f2635e42be4eef9dde34a47cd8e9917ca3b346618a0d1c61328e7778e991b362b82688ccb11fdd3eb66138b491e36251c7d6857d17113c2e7118e909ddf34a468b8e23239e0f1c6718ce71f363a7c0a0870f1dde3e4c84b8f0b1a22404c6c58ca3181a32e468c8c709e17345c0a08ca71e1629cc5ec8fd29a2334a48e783c719c6339c2da8d391d3e34446088d1914413c2e8e783c719c63c2c66d8a5d1e36379c0048cb11ffd425e5ed909715c13c2e6918df09ddf3bbc6918df1028229cc5ec8fd29ddf1c3c0a08d291a2e329c71191cf078e338c6738e9f1d76336c7778f0b1fb634646888d8b23ce328a777cd17194e473c1e38ce319b63c6c52e8fff05d6351c6f34f0b9e36388c7488bc51a522d2468b91cf078e338c67385b51a723a7c7ff8c110afa33bc6bc8fa51a123c2c15e8be5157129767118e909c7338e452e8e4a9c47388c77791df1b1e42e478e8f612242349476a8d0b1dde3a6485c8aad1daa0ad444b8a53012e44847bc8afd1a4a342c70a907b0c4e2d246268e371dea363c7778f131daa3a642b08d071ef238546108ab122422bf46298f151b9a34a48e783c718ae3ab45708f950afa22dc1008aa31a3634346728c871e7639546cb912508fe2d1451d837f1b061cbc231831d188a410c730910e9deb3bd462d8d970dce32c45c44aad955a3bcc5f38ae09c47349476a8d0b1dde477c6c790b921b23c72890cf7915fa349476a8d0b1dde477c74c8d8f217213ec62786671032318c5568f1d1692346c07d862721b20ad4890857d0a5a04ec6268d9718b6388c62b8eaa9ef3473c1e38d2519c6339c2da8d3909f636247bc90ca9dab34a47cd8f931dde477c6c790b91e3a3b5478b8d25232a31fc6558d291d3e473c1e38ce319ce16d469c8ccd1e32418a76acd291f363e4c76a8d8f23be3bbc85c8f1d1a5231fc6008bdd1d3e473c1e38ce319ce16d469c8ccd1f4e2de470391e118053c665ee91e11c0d3c5e6948d25232a31fc44b8eef1e2e3c646e691df1d3e473c1e38ce319ce16d469c8ccd1f4e3adc7cd8e991b1e42e46d38df3224a295c75d82e31c0e22040cd813b1c562aec6968aad22823bbc78c91cf220a34528a0d14115aa30946618d09141a2e8c8244d15878e338c62684af0df6208466d8d151a1232848d28ba310b62f4c70388811c9d31fe57e8c1518fd32ae8e783c719c6339c2da8d39219530066948afd1b1e477c77790b91e3a373474f91cf078e338c67385b51a7233347d38eb71b4e37cc8928c011b9a44946948e9f1b4e3aec57e8eef1a4a3a6427d84af195612bc6e6912515fa44d2655cd5b18c62a946558e550dce32c47ab4c0199b6300489a8c4d05e2295c70390b5220d30066e691251a523a7c6d38ebb1dde3c646928e9909f6356c6318aa519564504882cd291d3e369c75d91cf078e338c67385b51a72333474c8c4d05e21bec52b8d09174644128a0cafd1a5239543738cb11d5a264c7ca51259b1e477c6948e9f239e0f1c6718ce70b6a34e46668fa71d6e37cc60a8a5723b6432a8efd1cf078e338c67385b51a7233348ef4ed589f634946c48f79239e0f1c6718ce70b6a34e48654f57850a3ab27bccbd514ea373457082d91fa52e6e22d90229957473c1e38d251d3213ec5e38c2518423424631842b19553bbe7778afd1a52473c1e38ce319ce16d469c8ccd23be29d46e68bdd1a4a3a7c74c8d8f217213ec5cd8a6317a23de407d88971a2e423476c8c6314762a947ab89ab1fa13de65cd8bd11ef212f453a8ed51f9e34a48e783c719c6339c2da8e9f1a0244946628c9d195a348c607914119b53bbe69491cf078e338c67385b51a7233348ef84bd14ea3a7c74c8d8f21723b5444b908d14a23b645d48a3b1ddd45066948f9b1a4a342c7c984af226a356c8a08c009ddf29d45ee8e99217203ec0848f4f1ddd31fe1788d2518fe354a5cdcd29239e0f1c6718ce70b6a34e474f8cef1a013b5669284fb1b1246548a84f799b9a37bc8e783c719c6339c2da8c0298ff0bc457e8d2922823ab44c98f949dd333540024b0b98262c2a77dcefb18fe3ba2653cae11d32068c5f18ca7154638c43878e15239e0f1c6718ce70b6a34e48a98ab91ef229cc8655153a39e0f1c6718ce70b6a34e45ec90caa3632a8c8d84e91a39e0f1c67190131d212ae67418ab91c893de66948f9b0c6a3e4c00e846b07de31345a48f7922a63b545cd917a9dab473c76a8ebb1a4636ac6768df09dab)) (q (ReplayFast.packedGroup 6 0x32746628fa516e937865b08f9aa2cb3a7c8074d579c46458c7714d939a9e2e846c94e53a0a2136c7294e9d9efa357a5a6cb3716722ccc8a28b4d00ee3a727becb8d18cd3c165a58eaa960700240b78fc8999f3a7c66750d59586435264cc7c919312c068bd8d3919dd2cae51d837f0e5d42b674f8f69201642b462f91db19a12bfe6718cff15fe0f1c5d190ad1be92bfe8798ce319fe0f1c5f58df5150a3522582c3731c4539ae49e8e22a1e70a6c7114ac3888a388a742c0d51c4541464d38e229f8b1a047114f698286388a6a7c21d1c452b263888e229ceb0bc473a4acd9a8e2e12645cae31cd92bbe74f8aef0012322a56ecd471bcd3a566088de695033a7c5ea8a8114b63d52572cbed15ca398a5f6ce9f1b322fb456dcadb15ba3a528d3c601234d3836894917a9707339c2da9128a0470c748114d2f9a5e0fb26a5ce23134e357c5b0915f18cd34be2c5872ea1cf35448a29100a03f339c2da4b8d96a631aa74fce9f171a16d469c8cef22f534a65a58b889d3f3a7c6948c55203e32c45c44e9f9a52315474f901f1962357c5a48c6b154e319c1428eac9a533a7c694814321ce34bc6a583c719c6404c662917a9a4b2e0c6924aab95563492697cd2f182638346f38c851a960f1c6718acd15923b0c6a78f691a463e647e2905122f5353e6978c131bce282c70586d91a9e3a148bd4f69993a33148bd4e0d9a5e304c5668ac91bce1b647808e0d1ed234bc80f8f7319623664561864721e63a5c5868e6b17dd3da66978c131c1a379c64288c7141633947b48e0b1a8e1b64588901f1eea2c1457f8b2b16022c0c7828e0d1622407c57f8b0315c62d2c7be4f0582de191c6a785c7050a3c246108b491e0a355c1788de122c938366978c131bce407c5888f751a1e38340b78c6f1e7a0a1475c4f3d8db22d247844e0d9a5e304c6f386d9159a2b247805051971a16d48944fc59a5e304c5888b0515fe2cac58085d51f8a1b6450583671c1641447068c991e1215b479e8f05204618b45fb4e85971a16d48944d4f959a2b246a78f00a03f34bc004901f182a379c7428cc522f53a16742904d171a16d474f8d29134e352c1e38ce3202645a4656901f04d22b345648d4f1d81407e742904d04d2352c1e38ce3203e305c7f590131a862f7a60bccc522f53fae0048d2f1826379a742c0091a5e3a146098de69d0b34bc37386b50b3609a45958e851fd62d4c6108c17182a353c1788ded1bc2350260bcfeb1a5e308460b8b8d0b6a2c1457f909516923fbc43d8fb91d8e303c8944feb9d0a34bc13485e7203e2e345618ec9093e3fac74888211bd2018c7e58ec50c8e356c6c58fa3171a16d48bd8d21198a36cc8c98cac9d233a14764849f0b3639da8c9c5c12325356e64e8cc521292d466108b5108b63fba742cacd15923b025efcd2f1d3e34a44d38d5f171a16d48c98a75204232b47ea8c3901f641446334de99a5e1a9c8284be198162ef2729cbd515023f5a83dc62720f6206472950e997c243a2697ce9f16c234bc5c685b51a7233bc8bd4d2f94e634ba688cd111d552ed68078bb5211140a67118a3b1b92415c54c8d091dc60f1a839ca7720e5296e52d8fd6983f30540978e5494b7296c7e74c27965e32a27a3c5631b2d381e71189a71c0d36465a786e11422070466c8d91184e3d1a625ce23028629cc7e85129998a388c0a19128a157339c7d285b5198a44a669c91289f53388c0a18a7317b23f42576cc0f0206395a577caef15da2fb256fcadf15b63c0a7e3c4f11f8d432e55f8ac11d81473e67183c7189a0cac410824319fe34945c18df5239e354486587d720b23ea455090aaa197338c1e38c4d065620841218cff1a4a2e0c6fa90651abe138c6a58e050b6a34e466690cb19c60f1c626832b1042090c67f84e3189638142da8c1ea19742ac6338a570b6a35445f591cf06e62f6c55c82d91a72432a625ce050b6a34e46668d25170637d46a88beb1756312c8e78373053608746a58a95037a40a47d48de913a22f6c5d190ab156e29847228bdf1c8e3a14772505990c21f5c82c4e859f7a06a4800862b1d093ffe8a78dd2983f473c6a88d391542416416c90ca9f5334945c190651abe319c6a88beb239e0dcc6a58ab917b62f646688a56a053352c4308e052052295a754cf5f1f292e0e5c18ba5174642b2644cd9119123aa2613cc2708b63fe27f8d1cf1dc6458c6a84b4d969a07a47f88fa908b6307a57ec5e51ebe3e528efcd391c46050c6628cef1a3232b28c9ce23134e464a867ce231b16404c8678cbc9c47388c65891df15fa34947568fff050a356a711d1df0012388c6098de69c47388c74851dfa3be473c1e38ce319ce16d460151dfa3be050427d8d25194e36228efd1df13a23a6427d8d251b12345c6318aa51b1e31446cd8ae09b1f473c1e38ce319ce16d460151df89f634a46928d891a2e318c5f08e99154a356c8ef8e9f239e0f1c6718ce70b6a34e46668fa71d6e3e6c6c78a27219629cc5ec8c511d9a3e5466191b119b63c6c65388c902823e446cd8e311be628340c68f1f1d262ec479189931c463a448ef91cf078e338c67385b51b1e42e478e82e30336396c8bd8e2d198a30fc65688fd181625ac7e480090d6e3e0278fc4fb1a52349468b8c6317c23e6c7668cc318a23a645528ca7028238c461e8d8f23be3a7c8e783c719c6) (ReplayFast.packedGroup 6 0x43c33581531e7e4362742ccef1a0143663f88e649497292c832902121b135ae6b58de313a232f42da8d391d0a0ccc8d3919719de34028d3cd6b1bc63a144188e091f3225a45af8257021e469c1998cbd0b6a34e466689d1146e449c6808cc519de32746ef8d8b159a4222742cd6b197a16d469c8ccd1f3238bc6f189d1146e29dc7428d01211233145fe8c9d2366274451b8a7709b638d28d9cd8b159a33bc0028d931dc633fc54c8ba51da135ae6f18d6b14ee27446f189051d0a28dc6878e2f2366433c6f789d1159a0bac7718ea915460dfc5458435082a35747558667169244026f7d089199a334469c8def0b6a38947098db719ce1d443e78b5f177a312c7f4860100122edc62a8cb114e23aaa867c9d11bc629dc4828e85236628dc6808cc5193a343c6c5909d1a8a404c666908919de389470990cf22521d445af8bf5067a1a246259173177244247024d93984a04bc8238ea89d0b28dc4728e349c5f35446f18e2f106224147428905106227447e18d9308da42147028be519793a1674290111bc6350472989d11f86364c83750119c0a4212742ccbd210938be4e88d511f86378c6c98e2f08da207c48689e7210a3a746fa8e851c0a2f9465e901106fe3b8a717cde31a0235447e18e531c5e42746774be59a8241be6808cd119de4224837909c9c8f2e945f28e469d0b3a144e886dd1dc53a1674287d71dc53abe6158eae9c5f27446c98a371c5e42146738fc319a2422456682eb1f6e46646a08e051bd644728cccacd05d646627dbc9d11b2642246738cbd1f6e355c67f8e0517ea054c8d68d0316e9447688e8b5e9a831d647544e0386fe380a7e1cbd920f20b6477151b3a366302c6088fc3211236dc6f78cd0a367340484e8d45199a42245fecc0d225142162da8d391a0242146774fc3999a30448445085a10a3b8a717c7a71c5d46a65ee8d8b23512d6e3ac8fd89ae32d2c57e8b88975f381c8464e1997ae194c83c4f3b8ca6334259bcd511a9600845c64b4d9d522d442b18aaa9f3b403c6e98f9d21113d9e84e909f1b6d2cce5f186dd20761f5c81a8ff51542440259ccb3916662fe45888c131bce1b645058d471ece339472b8e550f662d346098b331672379c5058ce51caa395c3d98b11166e32a456083671e762fe436c8adf0012386459182f1025e2ebc78084011ae22d6c7e18f0917fa451456b8017102e3a9435d8f0297fb30546f3816f235a2b345058bfd00da382c8d98d41000a395a5a6cb4d1e122bb47fb85a917ed2a068288a809a5f2b0c6974e6b9cd641ea71cce6b1c7140a68148eba94b7414452d50739ed241ca8a8d05122a13f4e7b48fd2a38b47147114bb59d3e2ed2874d0e91c4541e67b49078960b2c1455c509fa0a2427a59dce9f1675318674f8c6098b33da462c4b9d9d3e2e72563cac71c4536066c08e2294c33a7c5304f2da0a23cb27aace9f1ea9340674f8d00a11b3a7c8464a7f9ed229fa8afd05122bd436682890d8a10b3da48424c939926348a52bce9f14ad2fa65f48e229b93372471150f3a1e6455a7dbd0f31f6d38ce7198e229c07380c711505fa0be388a8b6d16d1c45458e8b18e229f773da47dd511fa0a2447a72dcfc51cb52a6654c8e22979b388c28f8bcd043a1a048e68bb11cb5432674f90c8a1173da48455137a26e388a68ccf691a3145a6828916899bf3a7c66f4cb59ed232d288acf69222937be7b48deea3d73da48f550bba176388a6b5cac91ad5478e56491e29e532b247944deb959237aa709cac91c25377e6ef8e22a0c73a7c8314f9d9f3a388a807ce9f201d353e6a79184a25b414489651db9ed2476a5dbcbb71c45368e6d18e22a2134424711510ba216388a850d051214142c674f90b09bf73a7c6fd51279592449a8a1d1431c4538be5648e2e9923324471150a39d3e428a83acf6920e93c1e7b48dee9da33b447115057a0ae388a7facff51c4534266848ebaa0d341a47114db5a0a236d2805ce9f20153e667cc8d229c1338246914f7f9d3e3dfa7b6ce9f1ed93afe74f8ebe9a7f34fc75d4cdb99b6348a77fce9f1dfd340e74f8d029f4f3a7c7d350719d3e41c2844ce9f211136566a78d94a0232b0c8084ee59dca388a778cef11c453b867708e22a0d7348c8358e2294b32b2452c4a319ed228c26e0cf691b813fa67b48fe89fcf3da47f34fd7a0a23f5a7ead0511fa93a2e5648e8a96573da47e94fd19ed23f42741cb051d053f3e8288fce9f9b41447e64e3f9586137272fcb051cbd35268798d489ca3353c7284e4b9cd6392a723d0f31c8d2f068798bc09c8b2c147224e43960a390a742ce851c7d38f67428e3c9c6b2b2471a4d5d95860fb2712cac91c49332e74f8ccb10592e2e8798ce71c0a33fc5c58ba506d6440455b8d5c949f45945274a8b95862a2c5428b2a9e9b3a7c37380051eea3d246ee8da11e9945f671189d102a63b445d0917c968f3a7c5a38f06a1372d2484d4dd79fb2375c645503b9c462f8c5d086dd0fae40ea54bcbbb177e2a5a683c43523193ace8798ac3174a28ec50d8beb141a2a8c25591570e5e3acc69789091a0e3e2c7de4f3da1e62eec5dc8d4898df1fb47c94df19b1637c275dcebb1a4541be5a58b89159a0baa541ce2317ba2a0c8374e9d9d3a3e6a6a6cf330d7e396254bce231ed22a5c5498d4ca2f341448bc4fa592d6467a691ce9f1a46)))) (q (q (q (ReplayFast.packedGroup 6 0x45146f18c4f0c5a35ca550cbdb1aa244dc7718ea9086a2cbc69c85b5197a2d2c75582eb116e33946588ad9213a31044e88b9d188e334480590651abe2a8453a8b5316a2319c6f180fb0686337c7ea4aa1a2022a845f38ea91e9234e42da909d155644042b18d97189a2bb46db8f6722d22adc79d8de2971734e42da909d1d522aac2b18aed1b2e36dc7b38c4d22d22e2c37d8de29e771bec1788ce71c0a33fc4308d491fea2e8c79d906295db1adc5768c0f0d4e2ffc64c4b2fa2f63b8c5979109188e33ba884ccc51dc62f6c6a8913715b23aa421a8c9d1b16351465e8b4b1d560bac6fd8c030ca629cc6f8c18d1fd12f6e5ed8b4b197a37c25edcee30fae317456c8bdb213a29d45ea910919a238cc6e08b031add44267718ea922122b645ed909d22be37c465e8ce7167e2cf43eb8be3086a427c81d86dd1fea2a8474e8df515122a1452790351c8e33fc5fa90a108da378c10385451d6232c489950a1a13a2f5453a8e8322a23d9c8508c4d18721a246b28e86a13f2f5453a8c5d2016419459b8a5b21192f6e8bd91eb19dd44268bd910922f637c465e8ce715b23b8c3eb8c5d1d5210d47558cb10b362f6c677909d14ea2f542368b371bc641945448a85160640ec7238cff19a2151481a82071ce144268848df1197a2b6477187d717c63aa421a8bab213a3d9c5ee8a7517aa457c84f86b71b02296c72f8e8318b63f7c53d8fe69fbf0fbc00e8cd11fbe0e847978fd91ff63b9c17588b7174e33547b78f5521122b5c8e05109a3d633ba5edc7d714e62f647f34df1998a45ec56c8ee30fae317464e85b51b1637c469c8a75199a33bc7198dc1201635be0519065166e4542723c46b1c8d39066a48ba314ad2b4e5718ad295bf20dc6da4c27a2f203ec74e4b2fa2f63b8c7198cee9ae733fc2a68b38988f194c6d44b39974a06f45f58d489f5f304c0b78fc91416339436c91451dfa308472a8faf00ee2ce42578c471ae53b0e55f8ec297f32fe464286d9165e309c56f8ec395823b0a598c4f11816340a613cb31184d340e5058e0b00123dd464281970d6e37746d08ec299133e9c80fd01f199941664868e9c998b33148bd501fa03e34e28e7ccff19b52aa60758aa89e073c0c35d8eaa982310d47564bbb9ae6346a735caa317ce199c7784aa99552023474e890d1cd543ce67183c7189a12bc2c290f29ebf179421a8eac9c5f38bc6e94e89814645e26f8cbd917aa37c256ccee315b23344744900b20ca3d7c5dd8d671fe244dc60984351d560bac6a38de697772b646688e89201641946af8df522f633bc69c85b519ce338c65e8bbb178a304c6058c111aa236dc52b87d717c60fbc7418e45160a1da474e8c6719d62a844f391cf20b2388a8e7cde319fe473c0fb854519112eee8bd8ad919de34e42da8cbd1696339c6688bbb189a340c6a883ef0c6a11ac52b8de31c8233fa5ddd17b15b233bc69c85b5197a2d2c6688e89201641947af8435177645ec56c8cef1a7216d465e8b4b19a23a2480590651ebe10d46af87d717c635bc4e88bcf17b636dc52b86b7177a094c63080090db2282c7ba8e0b1bba36847804d6f960a35bc6334bbb9aa244dc75582eb1a8e379a744d17b15b233bc69c85b519ce3a245dd8bb922123b8c36e8d3b1dc645ec56c8cef1d1244245e28f0518ed34ee65e8d3b16963aa421a8bc5226e2ba47558aab0afa4514627862d1e7a33fa69dcd510fae3fd45368ed0a21331345dc8bc51a7216d48848cbd169634ec5a58ea9178a2f3c6db82531a0d34ee6818d509d1345ec56c8cef1a7216d46688e89180a304c6088d511a7632f459986351bc63b8c5478e84966745ec56c8cef1a7216d469d8cbd1d12304c6a88c1119a23b8c5998be30fae40ec7548aaf086a3862742cb3b166534ee7448c131aa2458c7714e899dc63a247f88c7716963c146268d029d133b8c75486dd22f62b646778d390b6a339c65e843516963a248bd8ad919de34e42da8cbd1dc63aa421a86dd19ce33445f187d720763fd45508e19189a18d42358de319fe151469d90629d13354489b8ae91d562aac2be88b7184245146728c4f0c5a395467f8c4d17d62e946a44d03a26e3aa421a8ae91d562aac45b8c2119ca411a63bcff1226e2a8c7548a8b086a359c75582eb1a8e379a782cff122f62b646778d390b6a339c5a591371d5210d45748eab155615f4658914516a218b4879cde321e633fa70ccb4b15b233445828e9d1bea40d456682eb1d614636129860123192b6656c8d390b6a38645dd8bc517b22f2c6a88db7226e2ef40048cb11dc63aa456384351e0a32f270ccee30ca641e256ccccd15b2295c70c8ee295b3333456c8ee313a229847d38eb70ca631845398fe9031a41746f98c771492340a56cce331dc52c0e8058fe719a134068b68cfe9953308c6544d6b9c0a16d28e5cbd1239547765a5913723ba365c555852d08b6346a89bc4151d5138be71791371ad6303c6098d451a0135ae6b58b4b1c5e3aa421a84151d5622dc1758f491c5e3aa420a843513b635ac89b8b4b16062ffc6108aab15d2158c6a28f6f15b23a246804b03916e3394658857d1c5e3aa420a913715822afc72b87c922f63c045818d45225134068948d00a26f378c26d89d1232e45a489b8e2f146e29dc6688e851a7236dc2da833d21121a2471a8ce7106225a47028b5f15fa) (ReplayFast.packedGroup 6 0x427262fcc5f20163344752ca7317b206346e04b019d522eec6a88b8b0eb238142da8ea5160134068bd8d011d5210d45dd8d511d5a0bac658859b1c12351c7718d511ce233445398bd91b82417c0c68dfa9ce345ec6a88ea519de081c6a88b851ce239dc84e8c4f10f62aac24f90a320ca440459b90e89c1332f42da8d391f8633ba680d17b1dc62eec6a88b8b1a021fb466d8e051c1233fc2da916d1a720b646774d0197163aa47718d011dc63aa45dd8d5117163bdc6c94d0198aa1d6466d8d011c113bde2be88b71dee343460c8cb31a7216d46738e05197a33fc8b68e691cc20b6418c88a319a241847098b5e996745ec5dd8d511f8633ba6c9cea9086a3ab25ddd1371776305475484351b260bc46598f470dce32c47564d939b263aa421a91370dce32c47564d939d5210d489b8ead198a2eec60a8d931bc63aa489b8c9d17160bac2be8f491a8e3bf4555856316162bb46cb866b1c0a16d46c5916919592eee5c58bbb1c0a16d469c8ccd1f4e336c6718e092112378c89b8ea91dc633ec175857d116e3d246728db119d6346c8bd8aed2251346e5558b491a3635e46278cff141a390441a8b7899f73aa421a91371d5939065f58e40977744dc5dd917b2112378c25788b719ca33ec5478ee299f73aa467d90550b6a44a25ddcead086a3aa2844d0891d513bf677e8bbaa11333148449137193a2e2c806843521e634e46668dd9198a43cc69c8ccd086a40345919089193a2e2c6a48d8b202638146888cfa9bb338247cc8cbd1b1645a45258cad181e1f2435b8dd9189a161467f90f92119376665990550d4e1b9c6ec8f4c9a932a8c525908d1516447c8324d118b0a313467f8a5717d634445068ba31a9143ce21a900d164642245c585b51a8a339c7028cbd19f629d4626858521e633fc5f58d11141a450c79e8c2715fd42265c58c1321123aa477184351cae16d46738e05197a33ec6718c4d0d3616148798ceb19fe2fac6888a0d1e7a35245d88ba316f23e8c52b91d520ba33346688f9f031a0dec72d8f5f177a36da72bd17b198a44dc7548c131a72395c6774bbd85d6351c5de5089951e3b8a72bcf07225232bc35b8bbd18f2282c5ff8e0b193131e660987c9177a31e472b511fa042447c84450f99672344689b8c4f150a1fac8808b491842344267dcb8b1c0a33ec65e4cb39d522aac21a8b4918423aac6598e5499f72bf4754843519f63aa487c843515fa2d246108eab0afa22dc77b8d1b1a1a339472a8d9720aa2f146098b4522f6398460c887b2252378c6a28b2f14ea33bc7448fd099f72aac2b18d970dce32c475650f99d522bf45a58f251556308487c86e70a5a32c467d90231d5a2d0c73050f99b2e2d145a08ead0afa22dc81190f8965f2cbc84e50d5993a33126b5cbdb19c60f1c5c58d6b14392f6e50e8ce70b6928765238d391999291e5238a1d2119286e81385b51bf2338c1e38b8b1c09409e5248d39199937e66fc8e9f204d292650d8a489b830b646e04aa995523d528b1d17b22be3a9484e8cee9d4b2f645398ee305b23f9a643c201190e3a9404c906097172e2c89b916297172e2c69c85b519ce2f6c86a81e116be31146588a8916962d2450f8ec8951332c42cd857d15122e2c69c85b519ce2f6c86a81e116be101c6f18d791d9222bc50f90b30df63fc2622cead018a3aa250fcb8b1a7216d46738bdb21aa07845af84071bc622bc3bc8201190e15f477c825d1f7e287c62280990bb211a46e98e1f14662d146608df495132f6c86a84071bc611445c58d390b6a339c67f8a891ace458c62e8be915622a9c8178b510afa22dc8738ce5189e3b8c7548beb22da2b1c8dc846f19a239025a8cb8b1a7216d46738cff1512458c89b8bdb1ace43540f08b5f1d5603147544be9971634e42da8ce719fe2a245f48df516a23a725f4cb8b1a7216d46738cff17d22a265ed90d508a22a245428c47178228ec5d291c497d3458c5c58d390b6a339c67f8bdb17d24404610913721aa07845af8ad916de3d9c45b8c0f19ca395c3e48ea8a1ab2e2c56c909d1a7216d46738bdb21aa37d45598e6b1d3a298472590d522c639ac8808c2114c237d474e8ab3226e2f6c6b38b8b15b242746da86e719622e226dacc1f1b69392e67f89350a9a12ac79e8bc11c9638e45228abd01ce3f3c7de8a6714ca14ac71f8a3514a136d688f8db517a233448444e6b95662f6c7358b8b1a7216d46738ab317b62fa467f90d5155e40bc8b191371ace1bec75489931e8e32cc7554e6b9bc639ac7714ab3a1aa2f6c8328b8b15b242748108a61155e2a9455b8ab31e752d465578bdb154a2adc5598f3ba05e41945c58ad9213a40846f19163226e2f6c6b38df51a7216d46208ee31982264c75588b719ca3d1c6268f3a94c3378c86a9163226e31745ed8d671bea2e2c69c85b519ce338c8808ee31982068c21a8eab0afa22dc8738d7919ca313c67f91b91b622fac6758ac702f633446a48ba31541458e5ed8d5122c63b8a86acbdb188e28ec29290d515463b8a623cb8b15b242748058cd1188e3b8a5c5d17b19de2e2c6668fa71d6e27445308a491be629cc0c68fe90ca63b8a5c5d17b19de38cc7714aa19f4e2de2524ca4921192cbe8b48db697b73b8c7548c41086a2f6c6a88ad9226e2cbc69c85b519ce32f45a58eab05d615f445b8cb11e9233945508b8b16a2)) (q (ReplayFast.packedGroup 6 0x339c2da8fc900120d9c84d8a8f1c662a6466d917d23be460e20083ad23063dfa84dcce322f6282c705816f19ce16d48ef833d075a3a1c7028ecb9a8e0d9c00487c90206332c765909b0a063eba702cb61215d317e671917b19ce16d469c8cee97b7338c5ed4df99bf2338e6718b8b878e45ec5c58c5f1c0a16d469c8a4b1aa23f0c6774b8782de2e1a62fcc5f1a1e403c7548c5f16b632c47718cd12196428c7548c5f16b60bac6408ee319a241946fa8a4f22f63b8c6778d390b6a339c62f8b4b1a8234947548b5b0afa3be464688b71a1a2b8c8b882a719fe30f41758c811496354415e8ba3230e313c2bd90531885293e5508319237937d68bd8df51d52317c5ad82eb1a8e3b8c6778cd1149e42745c2917b1dc633bc59b8ea918be2d6c1758d4714963344527909d17c236dc5239061116e34347a58d390b6a339c5248d251a8235445508bf1179a39947348de3091e0a9c50e500f9d52317c5ad88b71a1a0bac640857d1dc633446928d41201e42c48ea907d05ae36946e98e65187a28dc8be5171a2e2398250eca1d057a33fa771ca4b1aa23b8c16c8bd920f12cde5478ee2949f292c6a88a4f20c2419459b8a809a4b34945478ee29a4b45ec6268d4114963544692917b1dc63aa46268d411496354462f8c5316b610d417582011a8e3eec82c8a4b1aa23b8c5f18ea917b20b645398dc11d0639145828c3513ce316c74e8f451bea0b5c527505999de41646a08c5f149e375c7175059a0ca37d482c8bd5179e351282cd0591a7216d46738ce3189a3eec5258d5117c63a0c7218a911de2292c6a8915f130a3512778ce9d1de21fac67f88bd0b96447c675909d0ed244da692cde309c61fb41df8a1d1bea349467f8ce70b6a34e47e18cee943b317c5a58a1d1cba3e6c6af8a4b1aa23b8c5f18ea918be2d2c16c8ea5160a3a0c74e8c67156a264c7fa8eab153237ea72ece5d001232c45c44e5da2f63e6c50e8a4b1aa23b8c5f18ea918be2d2c6778cd11a7216d46738ce319fe33ac72e909d14ea352c59b8a5b13263a0c7558a9505d6427c7aa8c8115a63e7272eca1d1cba292c6a88ee317c6317c7208c0b1bcd39066db87691c8a390c54a8e41156e440459d8c051bcd28768bd8c5f1696292c6a88bc517aa2f64677909d17120bac6a38de69a8b427489bcbe11b6d41665258d5113ce41627ddca4b1aa22f8c6668cd117b20b647dd8e831b6e11b45f0909c949733148bd8a4b226e42746778ee31d52351450e9027199a2e2c64e8d8b1c0a404c8868de318be2bf42c28cff1f4e313c54287eb22022d248a2857d16b52bf66628ea91716292c64e91371b16381457e8d4518be2d6c45b8ce5181e34027d3cfa71d6e31343358b3914ae476c6f95137a2f6317c5a58c13226e2ba45c591dd1c0a16d47548aab184231e489451dd98be3aa46098b5b05d6351c6f35171914645c2886ccc5221a292c62f8c9d171647747028d8b18263aa45a591371e4a44d455551dd95fa443462f8ea916964772607d17b181e44a2886d17b198a12bc5258c9d171638146c58c130b6a34e46778c5f1e0e32bc89b910ca25f2b8c8978b80a21b2d2c8864a4ba2f62e2c5258c53169a313425791cf143635ac70285b51a7233346778b41186e3b8c5f58fa71d6e2f445318a7517ba472c83a8df3174a2ce482b8ee5014640047e781c71fc52d06894917a969b292c89b8c5f16963aa48eed1dd169a2d046588eaaa39f1bec25791ce9497292c6f18cd117a229ec8bc80a320e9292e6f1913718be2e2c52589d11fae4084375906517923ffc69490350e52453a81ac8b7206a33945d087c1185e16f47288d4f19b631346718d9719d611fc7544fff9bc63f5c8108e2f20c93f5e5258de3226e317c5e48fd709b6055c8078bb51ffd3f5e53a8fd6979345ec89b8c5f17162f445e48cef1b6e34e42da8e05067a35c475488b7086a0b5c3e48f6e9497378c5258f54997b11847aa516599ca003a8f1c5471ea92f367d38eb711ca2f346f991e31ea92f364fa8bcd1ea938be52791651c5d2eee85886d91bcd2c068308175147229647aa4d019d52365c72a856318422aaa62fcc5f151e3b8a6fdcdfb05d5317e8bd8c5f1a022c0475484351dc62eec6a88b8b19de334469c85b519ce381465e8aa3192245ec62f8cef1a7216d465e8ce719a234045808ea9086a3b8c5dd8d511d5a0bac2be8cb11a8e42b48bd8ea9086a2c0462f8cef1a7216d475682eb1a8e3b8c65e8aa317562eec51d8a8b20ca3b8484e8fc722f6317c6778d390b6a32f4754843516023ab42be8ce715562d246bc905719fd42b652b90ad20ca2b745d78fc721392b765558d4b169242746bc8cff141a2e8c15e918715ba313c6028fee9923378c6488aa91d6628ec1bf8a8b19fe44046148b491d5615f477c8ff91f7e313c6978d5d16be24144518c869553274452b90ad155237d2770cd5117ba29d459b8ee10212454262fcbbb1f863542680d17b16023aa421a8ee3177635446808de318be32f42da9027143a34e46668fa71d6e33bc7528df3198a16d45f18c9d14e62f646e08fbb05b22a640518cad1fea45e46068a711b162ef47554c5f960234046f18ea9086a3b8c5dd8d5119222a8c62f8a8b1bea440474e8b4922c63aac56682ea98bf45ec6a88c9118be41948808b8d1692352c75582eb1a8e37ec7528cef170a) (ReplayFast.packedGroup 6 0x432467385b51a7233348314cf596c23e545d48c550f8210d467a4ee99c0a2a8c77487291f662a847b58a7b13a23054676917b18aa415c3448bf51a113ba66448aa11f663ba46908b0116f13ba65508f6b1f663ba45e88d4d20f13ba64e88a3b14f62f445318a8315be3bb40ea81091f9d36a660a8da920ae31546848c1f1dd23582551cf6b13a23ecc51d8aa313a22a847d98a3b20d230546cb8e331532336c33581531f0a33147398ba71da1365e67385b51a72333455089d11ed641847ad4aa39c0a2a8c5508bd119ce304c8d48da2998b339c2da868919893e167198cdb0cd630544138169065e3e145d48c551b2d41866ba9060a0d341a469089d119122a847b58a7b1f662f448858a7f17b643245bc4a7f97a22b7c0ea8a7f1ddb2a346348eeca0d33dac8348aa097b735345954f5b98d23d6a7d9cfb30f823e645508f6b14f62f6c3948ced18aa30ba5edcc8916f23ecc5508f6b1c0e37ac5ed8c551882324a5edccdb0ca631a47c78bda9f67339c2da89d11ed62a8460991a91f66333c6e94fb3954229ec5e88fcf014641d2799cf331b462ad47d94dd397a2374c51b8da91b462ad454886d51e663eca7b5cc13202540964408f549d7f2b6c8128ebe9847381c7aa503399ce16d46678dd297eb307c0978bf520660012885d10b16f12d3e5a78c23182a19ac3608f6a9827339c2da8c131a7240ac80f90d119de2a5c5e24c1398262d847c98c5f1fd23e548ef8c5515262a5467385b517ae31845988cc497af339c2da8bd7181644a28efcc1316c23e5462f8ce70b6a3e4c68c91df195e2f8460586b700121b645058f751c16368477f84351bb92cc65f08b3100121b64658919e9fd3304c7024ae58ca6336a864cae521913dae30f8f6a9827304c7c98c5f1fd232a46258a93152a194c66d8b9717ad312e6548c5f1f263fa462a8d211826312c6548c5f1f263fa462a8d21172e39646014c4b99b6312c6728c131bce365474a4de79bce44bc0048f7317dd3396539917b17c2002436c8a0b19ca365c6268b0118060bc40978cbb1a1241ac2038935095637cc71e8f3d1461312e7cc917b1b2a2f82572ca3b15c92f5e6908ce70b6a2eec6018bd714c63c1c8ed8c4b1be630d45d08dc914d23b945ba8bad1ed23cd41b38be09603442c864d1db1be536560048cb11a5139665eb8ce70b6a476c72c8df3189a2e8469c8d95199a3d52654cc5f1f26339c2da8ccf1ba629f46548f931a42339c2da8c5f199e374c8648b011876445476c8df09877304c5dd8c3b1f322e2c3358df0960331047c98ce70b6a317c6678dd31fd22c047c98ce70b6a317c6098bbb1fd2315461d8f9917163c1c3358ce29953336c69c8ccd195228e412e8a591ea932a667385b518262eec7f48c5516223e647838cc5195e2f8400486d9195232c47bf8d03233d445667385b514fa28e469c8ccd222a2b946f98a2f23c63a2a6f8cce70b6a3c1c7f48c5519c539667838ce2960329f467385b51a7233345808e591e661afa7f4cd211fd237c45dc8b971bd6300a6f8ccdb1c6637cc5398df095cb0dfc6e44fe9977234847f48ae519b63f4e5398fd31be237ca572cbb9172e37ac6014b9798263a5418c866b0012282c5cb8ae49fd3339c2da8c1316223e645398d191bd6300c74a8009141632a47058ce5198632bc6568fe9198230d43e48c991b423a1c5ff8bed03b2411a6f5cbd720f12ee66908ce70b6a333c6e98a7d1fd22cac5dc8deb20e206346f94deb9a42339c2da8ccf1ba637ac67385b518262eec6678dd314fa2cac5eb8c0317962c443358caf19c63f245fc85e51982330a6f5ccdb14fa2cac5e58fe91826339c2da818d03ca37cc6578a371f9237ac5db80091a7e29c46589090a0e328dc54c8ed099c7304c6578fc900121b645058ce51b2d32266718c88a03f338c80f9070a2f745ec6718b82a3bf477c8bd5129a25245ea7b4cce31ed23a7c8554cc598b23312649cce31925404e671901319892e2e5c58e9f1f1146ee8dd8cc49e6b3cd46624d09971634227cccce31f312f6e5ed8df91db9339e6718ce699df33bc8bd502b99c640aa69fcb8b1a7d336e6718cda9be737e45ed8df2995b32b46624ff397b63fca835cb8b20d53b6e6fc8bdb1db532be6578cc49e533ca47aa4aa199c645ec67385b51a7233ba7c9d17b19c6339c2da8d3919dd3e6e7cd8f929807338c67385b518062a82654cb4f1951300e69c8ccc98bf317c54b8c029db319ac5bc4f5b9bf22f6c7ad8ed8952f2a5c7618c8519c6331467385b51c05307e6128c1e952f338c4e88a971476339c2da8d39199a30846718ce70b6a274451d8d39199a05bc6098fc900120d9c7658a8f1c662a6466d917d23063832765cce322f605bc6098fc91416382c7654c219c0a2a3c7198a9919b645f4610917b00120d9c8c1912898432f847064ecb9d962e0a6cbce551b2e30846118f090ac63dfa781c0090db232c45f98f02952f338c6628ce70b6a2a5c6718ce70b6a46046058e0ca30305bc7e4800919c632c47cc8c5523012a5e7618c851c072f8462c4ecb867a0eb47658e869807338c67385b518053f4e85d8bb91fa5317e5e28c5e975329cc51d8ba9152e380a5e2cce319ce16d45e28d3919992f165e28faf1d8632146f34faf94e627440b78fc91f5e426c5368a2b1c452f165e290789f5f338c8bd816f13a2))) (q (q (ReplayFast.packedGroup 5 0x27445508c131582417c8f58cdb2026332c3e085bd21963a5c5c350cba19636646588e6d161a2e22560cac1157e2a846098f9923d6336c64586e11e8231ec8094b4b9a42339c2da903316962a8469c8ccd18262f648398a771be6336c82f8ccb1c2644a469f8c0b1776302c5f0918d0db22cc45a34b4b9542304c5ec8ce70b6a3e645a5907918aa44a45c48d6d15f529ce8098ce70b6a2a846098a73162227448f58cdb20be2b0455f8d0f215e3ea47838f7b225230d46578c0b17c2002436c8a0b19623c0470583ad1d0e46447d28bfb168e3c0a665c759107e332a546cf991696339c2da9013151a31545c482eb1a8f351c5f09128951b2a846098bd920f13df6010817f1ef92a066098ce70b6a2a0469c8ccc98d331a45468eda9d2f00246cc8e969efb3df46af4a7794ee3ca263dcf99191631ec5c34c1399ce16d469c8ccd1542304c55190d51b1629ec5e88cbd1bc22d847aa8c23180638147ca8fe718aa2b9467385b5063230441758cb119b233546408b9d1d7e2b6c6068ec1195a2b9c8b48c6f16c9381665e8e049eab2a846738c1321aa3d546c54cbd997a348467385b51a7233346098aa321aa362c5508ddf20c23d526efcd2119ce2a8460990d51b16377c65e8d2119ce16d469c8ccd1542304c55190d51b162f448d48a3b204a300c60a917b14f6298c51d8bd118823f4c6a68a8315be042477681d51f9d3f4e5e89078a2f7336c8bd8fd321763d6c8578c55174e2e9489682b51a1232ec0978c25183e00142968cd51cea00f477d887b1b462a946354ddfa39637ca830d0611bbe432460183191b51377e8e58df2a0c3336c3298fd29eab2f4469090331eaa41cc6f94f55a0c23d52812d0251c0e377a65ecd2119ce16d469c8ccd1542304c55190d51b1632f48198bc315c6339c2da8d39199a32d46018e3319b63e647f98bd120f12b8e8e58df2978734845508ce7182643546c58bc31c0a2a8c5508ce7182643546c585b51a72333465a8c031f3229ec5e88a6323522b8c60a8cdb22f633b48458c3718aa41d4051917919760bc47998a291dd52f0e8e58df29fe7315418c914e9dd745e465d90af151a3bac7f98bc3178e3cb472a8c6b173614b2799ca7b17a241d40518f331f9d2b8e5518d211542339c60990d51b1616d469c8ccd197a40cc7cc8ae319ce16d469c8ccd196a300c18c866b169e330c8948cc120aa45945c04cb594f62f4465a902501463f3265ecbd120e632f48cb8df295472a8c55089d11f663ba47198cdb0b7a33d45518aa113a23ba47198cdb0b7a3ecc8318c150cd62ea462a8f851baa398c7618c0722312ea65d489d0a0c72a847748d211f66) (ReplayFast.packedGroup 3 0x47ac53d8bdd18262f6483a80a31f9e322464f8dd2a06740cc5408a7d1efa0b648574c69a15e31a47be8a5aa3d7304c55091eb1a422d2c6f9901319ce43547528d8aa3d747ac66d4b4b9542304c5a58ce720262b0486a91bb1b152d2e8f58cda95832b04809d013169629cc5464a7d954229f46098bd916553a965508c131d4a476c6658c95180546ee8dd8aa11826417c6658c951542304c8dd905f1996339c2da8c03205244a46058be115de002436c8b311efe2d1c7574c95992a3a545869166a3772a8460991bb19ce16d47cc8d1918aa34a46a382eaa37747ac66d4d199f322a8467385b51bd634648dd8c029583)) (q (ReplayFast.packedGroup 2 0x348655091eb1a4240cc8e58df2a0672a848f58a7b18262f64819905f18d140ce60991eb20662a847cc915108da3df47cd91bd180637ac16c90aea2a32a848f58a7b182645440518fa8a37b0c648de914f001e36443ac8f6ca0672a848f58c132066274455091eb14f6304c5ec8bdd20be31a25eec9d11542) (ReplayFast.packedGroup 0 0x18262a845ec91eb14f6348466d87551fcd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10006040000010000040181011000000000040440000000040400800410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10006040000010000040181011000000000040440000000040400800410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b104 : plus l z d 104 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  exact peel_all [8,28,34,47,58,66,102,106,114,156,160,168,175,176,186,208,234,241,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b78,b80,b84,b87,b88,b93,b104,b117,b120,b121,b128]) rfl
