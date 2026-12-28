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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 466060649233)) (leaf 53778831)) (.fork (leaf 56548065) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 53331750412305)) (leaf 49930502200)) (.fork (leaf 4407711) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 42334217674757)) (leaf 136904298930377)) (.fork (leaf 4276565) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 7129)) (leaf 55433817)) (.fork (leaf 35738356211759) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 56154801)) (leaf 57088803)) (.fork (leaf 1242966761957119472988094644342) (leaf 47245819920))) (.fork (.fork (.fork (leaf 54696447) (leaf 58384705)) (leaf 25839664226311)) (.fork (leaf 30238247673863) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 577)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 693292364427837485998026178580) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4506083) (leaf 440690401997)) (.fork (leaf 4424165) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 50064736314)) (leaf 48934106603603)) (.fork (leaf 4571573) (leaf 55777923))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 69827109511223)) (leaf 132506789159081)) (.fork (leaf 16079734143533146123) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53331750395921)) (leaf 87421443301511)) (.fork (leaf 66526426865689) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 48453926946) (leaf 138003542139035)) (leaf 673482905652448238364382052360)) (.fork (leaf 123709622493385) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4489713)) (leaf 61026049810447)) (.fork (leaf 575) (leaf 4555183))) (.fork (.fork (.fork (leaf 4407727) (leaf 4489631)) (leaf 139104127393965)) (.fork (leaf 4506001) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 48934106112023)) (leaf 134705544077493)) (.fork (leaf 4325697) (leaf 95119232573485))) (.fork (.fork (leaf 139105067245789) (leaf 172)) (.fork (leaf 4407759) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4473337)) (leaf 52229017165851)) (.fork (leaf 130303739125805) (leaf 140204310323415))) (.fork (.fork (.fork (leaf 4538837) (leaf 119311441272983)) (leaf 112713566560333)) (.fork (leaf 1188499817268455153417153937504) (leaf 403910255337)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 469148033815)) (leaf 4588001)) (.fork (leaf 1079557465668652625655670014100) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 980510172086854270676569718796)) (leaf 57269049)) (.fork (leaf 635) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4522453)) (leaf 45501833335)) (.fork (leaf 4473239) (leaf 42414448713))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4358455)) (leaf 52232238784583)) (.fork (leaf 130) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 46734412161093)) (leaf 48933703852103)) (.fork (leaf 57613155) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 136905372803241) (leaf 132507191861423)) (.fork (leaf 66526426767385) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 35736342749209)) (leaf 134705812644067)) (.fork (leaf 123709622509781) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 464584073995)) (leaf 140204444672231)) (.fork (leaf 4211023) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 15971647750865510403)) (leaf 822024830477183337389646970892)) (.fork (leaf 1143928535577249675705230868558) (leaf 4424081))) (.fork (.fork (.fork (leaf 4571561) (leaf 4407779)) (leaf 96218744414255)) (.fork (leaf 4424161) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 58384671)) (leaf 53332690018385)) (.fork (leaf 127008828317795) (leaf 4227345))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 132507057823917)) (leaf 4301323)) (.fork (leaf 85214231748619) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 68726792429613)) (leaf 1109271653573455062324326301760)) (.fork (leaf 128108608643271) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 53565813) (leaf 69825498701855)) (.fork (leaf 127008023044231) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 48722395174)) (leaf 68725718556749)) (.fork (leaf 792339658304644129070137147440) (leaf 4342113))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4268551)) (leaf 599)) (.fork (leaf 76425118900227) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53221707)) (leaf 120407194820635)) (.fork (leaf 411561599739) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 458677773053)) (leaf 110510650499207)) (.fork (leaf 52883652708) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 57990033)) (leaf 4588031)) (.fork (leaf 4391295) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 52480950366)) (leaf 970605442699177659059233914888)) (.fork (leaf 935920755438411884356153589818) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4522395)) (leaf 127005875314855)) (.fork (leaf 1005271995260933923337441165334) (leaf 4276531))) (.fork (.fork (leaf 138003407790235) (leaf 1168690358751333830316596461656)) (.fork (leaf 615) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC false 18 36 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 53332690001999)) (leaf 98)) (.fork (leaf 53205321) (leaf 53746059))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 18144022454287)) (leaf 671)) (.fork (leaf 136901614297269) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 140204578889967)) (leaf 4210999)) (.fork (leaf 56187573) (leaf 4243813))) (.fork (.fork (.fork (leaf 4424185) (leaf 56924943)) (leaf 54335955)) (.fork (leaf 56531679) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 87421577420827)) (leaf 53554823278)) (.fork (leaf 4440475) (leaf 51714195))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 99517815234611)) (leaf 46440415236)) (.fork (leaf 4342047) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 5021876)) (leaf 47601309)) (.fork (leaf 1158785629363652716749034520660) (leaf 4440469))) (.fork (.fork (leaf 118208171532423) (leaf 125907840344261)) (.fork (leaf 58186665) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 139105067032699)) (leaf 464718308107)) (.fork (leaf 51407077454) (leaf 4235779))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 140202699514015)) (leaf 53332287332425)) (.fork (leaf 100617059360903) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 461630923525)) (leaf 121510330736837)) (.fork (leaf 53330676293663) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4440523) (leaf 103916265447477)) (leaf 51533949)) (.fork (leaf 68727329169461) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 66524279136309)) (leaf 53331750412361)) (.fork (leaf 55528894341157) (leaf 53401953))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 112713163448397)) (leaf 4358451)) (.fork (leaf 4243835) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 1049843277800703140339202981928)) (leaf 653)) (.fork (leaf 120406926319643) (leaf 734096635537178628))) (.fork (.fork (leaf 44964896879) (leaf 990414902064898750246649135120)) (.fork (leaf 139100905971885) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 66526963769429)) (leaf 139103322218701)) (.fork (leaf 106115691372719) (leaf 4473289))) (.fork (.fork (.fork (leaf 4243787) (leaf 125909316690019)) (leaf 34637770743823)) (.fork (leaf 101716972740661) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 649)) (leaf 4473241)) (.fork (leaf 58022805) (leaf 4522489))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 841863304062557166928214392852)) (leaf 4522391)) (.fork (leaf 52232775721031) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4342039)) (leaf 439079592649)) (.fork (leaf 1247920940039705221736103870584) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 1188490447982663666200514658400)) (leaf 4309293)) (.fork (leaf 458812007165) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4366867)) (leaf 1049843277800734667185996464168)) (.fork (leaf 110511187435657) (leaf 4334095))) (.fork (.fork (leaf 107211712913411) (leaf 467805692693)) (.fork (leaf 457066963705) (leaf 52451565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC false 30 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1109252612881106658073752371264)) (leaf 827006209981051255601953816590)) (.fork (leaf 876496006111077417330701516834) (leaf 460288582399))) (.fork (.fork (.fork (leaf 54139323) (leaf 124806046703747)) (leaf 4571537)) (.fork (leaf 4506031) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 767577834835439091427274276902)) (leaf 425253479199)) (.fork (leaf 95115071037453) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 50976825) (leaf 70926889590881)) (leaf 767577834835439091427274276886)) (.fork (leaf 1059748007188411278803332268172) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 35738356146207)) (leaf 105015105675311)) (.fork (leaf 58203051) (leaf 58384695))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034913876)) (leaf 31339772813337)) (.fork (leaf 46734143692805) (leaf 128105521160329)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 52271319)) (leaf 931005867666333555936184696888)) (.fork (leaf 53823291506) (leaf 4391245))) (.fork (.fork (leaf 134702591025205) (leaf 136905641074869)) (.fork (leaf 24740152582149) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 85222151577731)) (leaf 128104447402121)) (.fork (leaf 1178595087991454503741959667804) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 99509896421429)) (leaf 136901614280857)) (.fork (leaf 119307280507029) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 127005338443943)) (leaf 866625127531766708720460546126)) (.fork (leaf 4407767) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 52631811)) (leaf 5218911)) (.fork (leaf 1129071441495703231432567619656) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 119311307448473)) (leaf 69827243532351)) (.fork (leaf 1134023806189555049689116655690) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4325659) (leaf 4309255)) (leaf 463241732871)) (.fork (leaf 138003407855771) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4440501)) (leaf 99513654485013)) (.fork (leaf 58384693) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 69827243728991) (leaf 742796666782183246296282071052)) (.fork (leaf 53331750395977) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 26)) (leaf 132507192058031)) (.fork (leaf 4243837) (leaf 475322802985))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 643)) (leaf 4227333)) (.fork (leaf 62127843385361) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4292973)) (leaf 4522491)) (.fork (leaf 4456839) (leaf 44025258081))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 30239724199943)) (leaf 35737416605713)) (.fork (leaf 437603017411) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 53286355050)) (leaf 443509318355)) (.fork (leaf 4522423) (leaf 4522461))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261243017)) (leaf 470758843163)) (.fork (leaf 841863304062539150880236142612) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 55040553)) (leaf 55958169)) (.fork (leaf 136904298930329) (leaf 463107498759))) (.fork (.fork (leaf 136901614280873) (leaf 48185458718)) (.fork (leaf 812149115899509316028228730888) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(monoC true 13 4 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4243717)) (leaf 53332690001951)) (.fork (leaf 1010214688548219814063071363096) (leaf 4440451))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 47380054034)) (leaf 74225826193411)) (.fork (leaf 99517816021045) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 457335431929)) (leaf 123709622509769)) (.fork (leaf 136905775308983) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 140204577906811)) (leaf 1124119076506712518494186946630)) (.fork (leaf 58384647) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4440571)) (leaf 35737953542169)) (.fork (leaf 137997233119323) (leaf 133))) (.fork (.fork (.fork (leaf 4587983) (leaf 4260113)) (leaf 72018749874179)) (.fork (leaf 48933703852101) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 1010224360840251973481320742936)) (leaf 55056939)) (.fork (leaf 95117218521101) (leaf 84122371432583))) (.fork (.fork (leaf 67626206978075) (leaf 139103053717709)) (.fork (leaf 136905372803303) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 990405230067978467210733617168)) (leaf 1168690358493065901385463300184)) (.fork (leaf 54663675) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4506029) (leaf 693292363247137775041065943048)) (leaf 91819355463811)) (.fork (leaf 53331750035473) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 48338679)) (leaf 46843117578)) (.fork (leaf 50601672770) (leaf 4407751))) (.fork (.fork (.fork (leaf 43756789853) (leaf 871577492225609516479219892256)) (leaf 35736342700049)) (.fork (leaf 100615985488007) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4489645)) (leaf 70926620958785)) (.fork (leaf 1124119076801860423673539772486) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4588005) (leaf 118207768879239)) (leaf 4260129)) (.fork (leaf 4424105) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1109271653573455062323789299776)) (leaf 105015105904687)) (.fork (leaf 128106594902153) (leaf 89619526868995))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 52228882915351)) (.fork (leaf 434515632827) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC false 8 2 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 139103322218709)) (leaf 124808194449539)) (.fork (leaf 105014032031895) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140203907735783)) (leaf 54122937)) (.fork (leaf 112711552868493) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 70927023808609)) (leaf 436126442177)) (.fork (leaf 69823216672815) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 58384741) (leaf 4489665)) (leaf 96218610196615)) (.fork (leaf 80814775779332) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 46574649350)) (leaf 1005271996146377638875499642902)) (.fork (leaf 99515801968661) (leaf 4571545))) (.fork (.fork (.fork (leaf 56367819) (leaf 1129071441495734758279226654792)) (leaf 4522465)) (.fork (leaf 48934106505241) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 47961801) (leaf 53332287234073)) (leaf 56892171)) (.fork (leaf 4424133) (leaf 69825364353055))) (.fork (.fork (leaf 42682916941) (leaf 452771472107)) (.fork (leaf 50796579) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC false 21 9 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 688339999733990172990103502854)) (leaf 4391267)) (.fork (leaf 453979579121) (leaf 127008023109831))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 53762445)) (leaf 419212944143)) (.fork (leaf 96218744217647) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 2163392811492445440261135065858036871672676356)) (leaf 47833655336967)) (.fork (leaf 4374789) (leaf 39192829977))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 585)) (leaf 812149115899509319876720771140)) (.fork (leaf 1228113899115955198964373258352) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 438945358537)) (leaf 4555181)) (.fork (leaf 136905641205941) (leaf 4243789))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4292941)) (leaf 89620063739907)) (.fork (leaf 55530505150469) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 72018481422339)) (leaf 53942691)) (.fork (leaf 29138736029701) (leaf 4260217))) (.fork (.fork (leaf 49108821) (leaf 4276563)) (.fork (leaf 96217938911367) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC false 23 46 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 1163730740281207899548793618518)) (leaf 52822711)) (.fork (leaf 113811198697607) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4227393) (leaf 137997098901595)) (leaf 118211393167559)) (.fork (leaf 4210975) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 139104664461493)) (leaf 673482905652376172523805573128)) (.fork (leaf 4489725) (leaf 58384765))) (.fork (.fork (.fork (leaf 49796268086) (leaf 58384767)) (leaf 43488321625)) (.fork (leaf 4210967) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 43435608825863)) (leaf 4530727)) (.fork (leaf 58384725) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 931005867666333557036501762104)) (leaf 1119161876109595754168954421316)) (.fork (leaf 871577492225609516479488393248) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 113810124972175)) (leaf 841863303177095435342177665044)) (.fork (leaf 68727597867061) (leaf 87421577519247))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 26941189365777)) (.fork (leaf 1183547452611514839355532492894) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 47830836387863)) (leaf 4506061)) (.fork (leaf 4374801) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4571533) (leaf 140204310323383)) (leaf 4555235)) (.fork (leaf 4210951) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 625)) (leaf 955748349207967563039883952259)) (.fork (leaf 140204578660475) (leaf 4522487))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1262776220732490710621275799678)) (leaf 41877512257)) (.fork (leaf 473846227747) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 45099130993)) (leaf 4309253)) (.fork (leaf 100617059377319) (leaf 4358465))) (.fork (.fork (.fork (leaf 4489723) (leaf 65427317907527)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4424129) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4563499)) (leaf 1188499817268446144018875940960)) (.fork (leaf 127007083520135) (leaf 64328208916533))) (.fork (.fork (leaf 4538769) (leaf 827006209390692394298373619726)) (.fork (leaf 55401045) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4588003)) (leaf 1247920940039705215139034103928)) (.fork (leaf 623) (leaf 43085619283))) (.fork (.fork (.fork (leaf 42817151055) (leaf 57629541)) (leaf 56138415)) (.fork (leaf 132506789388457) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1242968575382764907675556167798)) (leaf 454248047345)) (.fork (leaf 35737416622125) (leaf 466194883345))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 109410601984131)) (leaf 106115691372703)) (.fork (leaf 80823433846787) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 67626072694811)) (leaf 4587989)) (.fork (leaf 4530727) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 57432909)) (leaf 87421577486363)) (.fork (leaf 101716973494325) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 125908377215173)) (leaf 861672762837928402911926845468)) (.fork (leaf 4309329) (leaf 4243757))) (.fork (.fork (leaf 4440533) (leaf 4325717)) (.fork (leaf 70926621122649) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1049828770395719859609753681960)) (leaf 4587977)) (.fork (leaf 1252872095844639916863203786938) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 414648984323) (leaf 43433863536647)) (leaf 112707257376845)) (.fork (leaf 931005867408065628105368862776) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4292891)) (leaf 58384685)) (.fork (leaf 53332689936415) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 400822870753) (leaf 53975463)) (leaf 1064700371882249584611865968782)) (.fork (leaf 35737953558581) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 69827243663455)) (leaf 87420906365063)) (.fork (leaf 457201197817) (leaf 4325687))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4538845)) (leaf 4456945)) (.fork (leaf 4555177) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 990414902064898750246649167888)) (leaf 136905372803301)) (.fork (leaf 99509359501333) (leaf 139104127590573))) (.fork (.fork (leaf 119307280507017) (leaf 1109271653573446052925511303232)) (.fork (leaf 68726792233005) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 57072417)) (leaf 98416693764227)) (.fork (leaf 4210971) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4309347)) (leaf 473980461859)) (.fork (leaf 473577759523) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 136904835915945)) (leaf 469282267927)) (.fork (leaf 44535523123217) (leaf 451160662759))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4456849)) (leaf 4325657)) (.fork (leaf 54532587) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72019286745091)) (leaf 639)) (.fork (leaf 990414902064898750246514917392) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 54352341) (leaf 56515293)) (leaf 49682331)) (.fork (leaf 4506055) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 812149115899509319876720754696)) (leaf 42336097181701)) (.fork (leaf 118208171548823) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4424177) (leaf 5021748)) (.fork (leaf 54494462076) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 21 6 (by decide))⟩,(monoC false 15 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 55531042054213)) (leaf 99509627953173)) (.fork (leaf 4489697) (leaf 681))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4555261)) (leaf 123709890928845)) (.fork (leaf 4260169) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 394513867473) (leaf 53328528744465)) (leaf 45631544647683)) (.fork (leaf 117111747322053) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288703129)) (leaf 435857973953)) (.fork (leaf 131407143526567) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 76424849481731)) (leaf 123710025179351)) (.fork (leaf 4276505) (leaf 4440517))) (.fork (.fork (.fork (leaf 51809779796) (leaf 135805726941411)) (leaf 53582199)) (.fork (leaf 4497955) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 56875785)) (leaf 58383297)) (.fork (leaf 25840603750407) (leaf 136904298930389))) (.fork (.fork (leaf 57056031) (leaf 4538755)) (.fork (leaf 767577834835439090877182820374) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 7 15 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 40266702889)) (leaf 4440531)) (.fork (leaf 822053845287203943693542834188) (leaf 4424141))) (.fork (.fork (.fork (leaf 4506097) (leaf 4506057)) (leaf 4505997)) (.fork (leaf 655) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 96211495673871)) (leaf 110512261111943)) (.fork (leaf 45636067449) (leaf 48990863402))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 47832447000599)) (leaf 4506063)) (.fork (leaf 4309265) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 14844950634499)) (leaf 4407783)) (.fork (leaf 464852542219) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 4456857) (leaf 89619258433539)) (leaf 792339655980340863884071403552)) (.fork (leaf 105015105871919) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53025075)) (leaf 4571547)) (.fork (leaf 70927023825015) (leaf 55417431))) (.fork (.fork (leaf 55614063) (leaf 117110136316053)) (.fork (leaf 135804250415255) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 119311441764563)) (leaf 46732801122309)) (.fork (leaf 47834058006599) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4456841)) (leaf 70926889394241)) (.fork (leaf 58399683) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 673482905652448238364382052364)) (leaf 51944013910)) (.fork (leaf 57105189) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4538779) (leaf 4243805)) (leaf 4243739)) (.fork (leaf 397601252055) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140202833862863)) (leaf 58006419)) (.fork (leaf 4587981) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 66528305913909)) (leaf 136903762026697)) (.fork (leaf 4555201) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 58384737)) (leaf 111610833232003)) (.fork (leaf 464449839883) (leaf 4456929))) (.fork (.fork (leaf 35738356211743) (leaf 55024167)) (.fork (leaf 5014110) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4522495)) (leaf 965653078595662189055595044870)) (.fork (leaf 70927023349823) (leaf 56711925))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 54843921)) (leaf 4473301)) (.fork (leaf 83022322917507) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 85221748859011)) (leaf 461765157637)) (.fork (leaf 4235779) (leaf 4456873))) (.fork (.fork (.fork (leaf 4571585) (leaf 4473257)) (leaf 55827081)) (.fork (leaf 940910596906454227163330347068) (leaf 4211039))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 51675545682)) (leaf 1138976170883411369896697167948)) (.fork (leaf 1049843277800734667185862017064) (leaf 54483429))) (.fork (.fork (.fork (leaf 476933612333) (leaf 54499815)) (leaf 4268551)) (.fork (leaf 101716973658265) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 69823216607263)) (leaf 250)) (.fork (leaf 437334549187) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 66526963769417)) (.fork (leaf 645) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 881482221023039860632889884708)) (leaf 57645927)) (.fork (leaf 7194383321030331514884) (leaf 44532435656717))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 58039191)) (leaf 452368769771)) (.fork (leaf 123709622509721) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 92919001325703)) (leaf 4292939)) (.fork (leaf 70926889607261) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4374809) (leaf 136904835899561)) (leaf 1178595087991454503742496538716)) (.fork (leaf 61026049810471) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1143928535577249675704961974350)) (leaf 66526426865737)) (.fork (leaf 96214716899367) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 50419701) (leaf 70927023824991)) (leaf 123710025162911)) (.fork (leaf 55073325) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4407755)) (leaf 4407799)) (.fork (leaf 4473319) (leaf 470624609051))) (.fork (.fork (leaf 40132468775) (leaf 38655893521)) (.fork (leaf 4522421) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 134702859460661)) (leaf 58384717)) (.fork (leaf 92918464454791) (leaf 4424073))) (.fork (.fork (.fork (leaf 53598585) (leaf 4465183)) (leaf 871577492225609516479488393296)) (.fork (leaf 458543538941) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58219437)) (leaf 629)) (.fork (leaf 51353703) (leaf 4456897))) (.fork (.fork (.fork (leaf 4342099) (leaf 112705378295877)) (leaf 113811198828687)) (.fork (leaf 132507057627309) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 107212249784323)) (leaf 693292364427837485998026178568)) (.fork (leaf 140203907735727) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 4571567)) (leaf 125909315919971)) (.fork (leaf 6425) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 69825364418639)) (leaf 4596271)) (.fork (leaf 4588027) (leaf 51272843340))) (.fork (.fork (leaf 53017886822) (leaf 18144022437911)) (.fork (leaf 99517413531813) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC false 24 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 841863304062557166928214507588)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1119166711812874212685653246020) (leaf 4522493))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 66524279119897)) (leaf 96218475782191)) (.fork (leaf 4473335) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 16084304263614980227)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53008689) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571523) (leaf 473711993635)) (leaf 119311441764553)) (.fork (leaf 121509793341517) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 55630449)) (leaf 1143928535060736335292688089166)) (.fork (leaf 647) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 435992208065) (leaf 437468783299)) (leaf 67626341195803)) (.fork (leaf 140204713140347) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1247920940039705221737177874552)) (leaf 101717107974313)) (.fork (leaf 4432411) (leaf 4342033))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 127008828055651)) (.fork (leaf 1010224360840251973481320841240) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 131403384938543)) (leaf 40669405231)) (.fork (leaf 673482905652448238364382035976) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4374849)) (leaf 4440493)) (.fork (leaf 583) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4571575)) (leaf 4342043)) (.fork (leaf 124805644050563) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 50042823)) (leaf 15976151900248694787)) (.fork (leaf 72019286728707) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4358445)) (leaf 140202833862815)) (.fork (leaf 4243795) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1105924)) (leaf 4407803)) (.fork (leaf 136905372803273) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 106115557138605)) (leaf 4456953)) (.fork (leaf 631) (leaf 53188935))) (.fork (.fork (leaf 123709622493337) (leaf 53002939)) (.fork (leaf 4407703) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 451026428647)) (leaf 4497955)) (.fork (leaf 58384665) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 118211393151111)) (leaf 18144022437905)) (.fork (leaf 105015642808479) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 822053844696854088489839919116)) (leaf 4260161)) (.fork (leaf 14844279480323) (leaf 55990941))) (.fork (.fork (.fork (leaf 4407775) (leaf 657)) (leaf 122606218076311)) (.fork (leaf 455456154355) (leaf 1005271996146404661023355322390))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 1257824460501553204927940493436)) (leaf 56171187)) (.fork (leaf 132506789404841) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 55450203) (leaf 633)) (leaf 1138976170883411369896696709196)) (.fork (leaf 58384761) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 48319692832)) (leaf 66526426882133)) (.fork (leaf 4588017) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 47415999)) (.fork (leaf 822053845287203943693542785036) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (missingC h 15 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(incC false 3 6 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 52642485)) (leaf 44535388905541)) (.fork (leaf 469013799703) (leaf 399212061403))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 120406926254107)) (leaf 53331750412365)) (.fork (leaf 53959077) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4342041)) (leaf 53330676293649)) (.fork (leaf 443643552467) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 122) (leaf 55531042086981)) (leaf 476799378221)) (.fork (leaf 792339658304644129070137081888) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4538849)) (leaf 1084509830362490931464203714614)) (.fork (leaf 48051224604) (leaf 56498907))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4309321)) (leaf 54680061)) (.fork (leaf 4432411) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4473303)) (leaf 30238650343447)) (.fork (leaf 52212482138) (leaf 41743278143))) (.fork (.fork (leaf 140202833862871) (leaf 14844413698051)) (.fork (leaf 4227353) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(incC false 10 20 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 124807791796355)) (leaf 54876693)) (.fork (leaf 42334217707533) (leaf 4211015))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4440525)) (leaf 85218258313243)) (.fork (leaf 70927023611969) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4538831)) (leaf 131407277777123)) (.fork (leaf 131403384741935) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4227381)) (leaf 56351433)) (.fork (leaf 4538783) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1138976170440675999679115264076)) (leaf 4440573)) (.fork (leaf 57662313) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 57285435) (leaf 1228113899115955198962762645616)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4473315) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 4342101)) (leaf 53332689952847)) (.fork (leaf 47111585806) (leaf 58384657))) (.fork (.fork (leaf 44535523156041) (leaf 1247920940039705221737177612408)) (.fork (leaf 54303183) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 136904835670185)) (leaf 35736342749201)) (.fork (leaf 44535388905489) (leaf 4276579))) (.fork (.fork (.fork (leaf 4563499) (leaf 836910939368709853920291733522)) (leaf 455590388467)) (.fork (leaf 56908557) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4571571)) (leaf 140200686117039)) (.fork (leaf 4211071) (leaf 70925010083873))) (.fork (.fork (leaf 55531042021381) (leaf 85221614641283)) (.fork (leaf 51138609226) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 454113813233)) (leaf 53332555767885)) (.fork (leaf 44) (leaf 405521064685))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 127005338427527)) (leaf 4522389)) (.fork (leaf 665) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 443777786579)) (leaf 4596271)) (.fork (leaf 1228113899115946189564484649072) (leaf 57252663))) (.fork (.fork (leaf 130307497500845) (leaf 4456919)) (.fork (leaf 4505993) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22e42de4bc384ae1c8a5e0c3fb01612efe48a8622977b11cc0914bbb8722012a5dcc94f0ca12ede17b87bc976b129c0a84bb39106160a5d8c2230ddd2ebe1e48084975b039c4154bab8a12071a5d4c99d0d392e9e19b87f0974b23042e34ba384c21cca5d0c4e115d52e7e0ca8aea973b22f45754b9b8b8a2baa5ccc25d15d52e5e3978aea972b19d42be4b938cea085a5c8c6750dc92e3e57583d90bc12a465488aea971b14945754b8b83aa2baa5c4c37b15d52e1e0168aea970b262c5754b838d222baa5c0c32915d52dfe3f58aea96fb135c5754b7b83162baa5bcc29115d52dde575875715d92dd6575882715d92dce57581c515d92dc6575836315d92dbe575899915d92db6575869b15d92dae575833515d92da657587150bc12d9e57583e70bc12d9633a807e96c717ac5754b618cea26425afc6750a912d7633a848306a12d6e3618aec96b30e645764b5780a22bb25aac95b15d92d4e32d8aec96a30bf45764b4f95da00cc13f4b4d95da1a5c13f4b4b922e2bb25a4c79715d92d1e23a8aec968b21645764b438a8a2bb25a0c39315d92cfe575869f15d92cf6575833915d92cee3f98aec96732bb42728aea966f2bb439a8aea966b2bac2058aec96672bb405e8aea96632bb44928aea965f2bb41698aea965b2bb44b48aea96572bb412c827e96532bb4393827e964f2bb41368aea964b106c5764b238c7a2bb2590c2dd15d92c7e33a81cc963b1e441464b1b95d61f041bd880d0c06005458cc34b09712b96572853305892c5657b84dd016e09ba58bc8550c7613b45868555080e2c5c5728aa9160a0bbc20c82c5067e14cc220825f025a2c5258bc2b907060b1258ac4b303cd2c364198aa916192c4e12b8723152a2a6441e4b1195562c3e4198b0d9122079a582cae113022894511824502f61a1c5734b0b95ee27a44f38b0b13ce2c141374b0b926a29ac13785d50d3202da584c54b12ad2c1e4c985c104dd2c1657b832f016e1c9434c854b0baa255c536822916012c0e46085c704e52c064758b01137e2704436848d011210f2580cadd105e03a43ae808910da27142464aff95ee137405b826e95fb18a457bc1f115f71f0c11488eb15f22bec4e089c515ed2bee57d82970dee1f0c17d8229126a0224521848c95f703a421e882f15ba26fc4368a3b147a123449a85f705f61bda57cc9c3138e2bde4bb8add10da2bd63ae882e95e70ae41c1840695df20cc2c888910ec22bba578c3cd09192bbe1c48aa303cd2bae4748aea95db17cc575c70b07b52ba61f98a210e312b9e1f98acd0e312b964838ae3914e2b864c0831a95bf030446287f906ce269256ec6750ad12b6e3f284fa95b305fc27d4ad7915213ea56ac1e109f52b4e10984fa95a313ec14181ae959f13ec40c81ae959b13ec1ab81ae959715842f04ac983fe1782563c6d30bc12b161d385e09587017c2f04ac192e2178255fc38b0e912af602187489577252c3a44ab98c9a1d2255bc2f10e912ad63db87489567127c3a44ab188621d22557c0e10e912ab6357874895571d242eb842895531d241388428954f1d240668428954b1d2449c842895471d243d48428954313ec0e480d6953f13ec1b280d6953b13ec00c80d6953713ec4d080d695331d243a78350952f1d242168350952b1d2406e835095271d2440f8350952323dc2f04a8f870a1782546c5e1006e09fa545c5e10c8e09fa544c5e1042209fa543c5e10dc209fa542c351013e1d22541c351120a1d22540c3510c261d2253fc351056e1d2253ec15d01ad29ee2c780d694f308b406b4a778dfa035a53ac41701ad29ce06b892f102929c606b82d9102929be06b8489102929b606b8869102929ae06b8563102929a606b875306a1299e06b843306a1299606b80e306a1298e06b882506a1298619685e094bf0d4426d80d694bb0d440c880d694b70d4445d80d694b30d442df80d694af14341a84a5593460d42529c6a106a1294619d8350949f1fdc1a84a4d86a204d40004a4b86a2219c0004a4986a215740004a4786a207e40004a4586a21b340004a4386a20e8c0004a4186a2016c0004a3f86a225ac0004a3d86a2199c0004a3b86a20c240004a3988ca06ba51bc853035d28d60f281ae946700f40d74a31928e06ba517c2eb035d28b614381ae945706bc4da84fa945306bc35b84fa944f0d240d74a25835e09d427d4a23835e24f427d4a21835e1eb427d4a1f87a609fa50ec09304fd286e478827e9433067c2144a178852159c3a44a15840a10a2509c1af025e2052508c1af10c62052507c1af0aae2052506c1af03ea2052505c59504fd28262fe827e940f0a8c13f4a0584fe01dc2f04a038bca09fa500c27f050a17824ffc27f036a17824fec27f0d6a17824fdc5cd102927e6208881493ef030c40a49f5925220524f9c637102927c640a870101ad27be40a809101ad27b6300881493d720543b580d693d3205407d80d693cf205428f80d693cb20541b880d693c7205401380d693c32054245800093bf205409d800093bb2054435800093b709fc17a85e093b3220413f49d7843e09fa4eac3c504fd274e00080811029274600085ef1029273e000828f10292736000884b06a1272e000853506a1272600087af06a1271e000887306a12716000857506a1270e00083b706a12706000807306a126fe00088dd06a1) (q (ReplayFast.packedGroup 6 0x2b845ec8ae89a7f2e94090875f0fa5313e0728c4e9a7b2c544104d3b88fa0d8269ccba5150229fc2ec8d3797e6204a69ac7c115e134ce03187ff0b2534c62118b7311ad34a65d98b4d1a5134be3c485e7022934b65e88ac504ce257a695cbd1158a099c4af4d2990622d1c2b54d2796ce204c5f98b029a4b34645fa8b029a472e94504854102dd348643f87509a3f091430a4d1d83121f7c46c4d1b9522174a68cca93152a07ea68bc253116a1a3c08f844f051a167c58b83a89a2b0b5c4d88aac9a272e9c3c74d1182e623fa687cbb3152226b443084f10eca257a686cbb315222012638c34b10212c761778c77040205b4154802b0b76215c58e871f162e31c2579cacd07e62bcc1624d0b87561be41704c3d987a2042684c17119b530665d98a911832130a683cbb3152212fc13384f112be341661d800a95fb115457e85d49a072c644d64d01805217a44b64cc797662a4421c8cc699ff29ac536817119b60d0c4d682d7081e1e844dd8b5d0b5a2bc267ec571050133ee604820a998306246604c5790aa155462b840699bb2ebc66e4cf98e3e047a67bc36f015d315e5688c5699eb2d8c432860298af315c5108719058a2f64679c383048a0ae2678cb59137133be22d83e90b5e1f845744ce790aa2aa467381ca99db2eec0fe4ceb8f3e23d2674cad70b25339e162899703ce248c672c6c7045d2bbe57784ec99c7099c2c94ce1857600245134cdf906613b266dca9119b533763dc879499b72ecc4024cd995262a543674cd797820d5266acaab088231240f34cd3978226e2668c4e70375333e2518750996b2d9c2e88521196a014a666cb0d09d9332e5e987129993167c3b682189903320442a4cc78986306660c85d2998b20843aa84f49987029c1f98ae10c29318e2cf844f0d1e094c03d80ab13121b9c3f488411132318c0a5853b0516103c05c8cb699830b0c02e4cbf962213b265ec45b0e3232ee3f083e89973132c12282b907060b12650c4411942164265bc47b151a04a258ac507162931d663a801c98ef31dc1354ae595ca17e2624cc49096532d660d827a95cf132c5734c9b99362122659c923132e0b1264fcc9f12d932c6001847d0d7132be1468cad8a7e1baa655c34b0a7532a65c486031026329e3e88ca588fa000a651cbcb0d2628c40eb4ca1858a21541c18c80993f104c61f88d8993b1fa41fc4c6b98d602aa64dc7190fc21c5a64cc0c5192f04fc1a94c95977e3152649c4370b4a07b2648c34b0c71323e22d8ae787d216bc3f08ae6991b2eec3684c8b869623ba5b0ca5916c12f7e5ef82c499130abc34c4c5798ae0b12643c4bb089d319e3478c66984b309457d8af10e7d3216131892a99071b1c37f4c81880e155260ecc1d11a931fe5c7884e95e32d9c5784c7d876231ee1b782a498f30abc0a0806b0b512bb65d78aec95d724c44b94a39946a28e4576c3cb0de22bb40988aea98ef26a463ac29b15cb057c624cc4915ca097a631c0ab0fd2318c4204c738d1e1c7a62ecc5d0b5131c634783a918df167c2274c6d987a18e2635c7e909da210431d8709075225cc2cf88990f46113c0a588010d1e010412983a100f531a658788010081319e129807a95c70e0c57180a698cb230c3cd4c638b3e2264227814b0d1e317c129828b00f53186273866c98bf25145bb864898bb01ac41081410eaa13d420f4c5b883e05040354c5986de058262bcacf07e62bce42a8ae115e6155262aca6915322a7c0db4c5381de232a628cb190415313e46a8c4d8e1a033c2b7897a98971d842764c49825a2152623c16106de0d0a622c3bf051226da58ac5db1276083433d83df1629310e4bb886c9883052c03d889907f221043f44c3f89ce06c25fdca6115422a6c5fd4c3d8696218261dc47d025530e60298a8d034930de53081a497f7153c5fd81a4986b2d9c0d54c33847230c641081bd0eaa203a617ca29077530b65b48aa7154a0d0c35382d7124e1e8429b8b5d14b229745474a5389f2294c13d4c2b82de27d411b4c2995fe1154386897b0ade033c46a80e51041309e5f48934984b247426e845518471c34410897b01ca15bc46a80ce984328ec2464c1f8a961c941374c1d81ca20825f9cbf31375303e1a98c0f0349306e604886098330d6c09f886e982f2f442e8895e95e32e244094af993922bc457c4c15865e19642a5872504dd300e5d98c02982716b44094c119482291c5804c0f9186070a606ca6118162fec4694c0b94c22b2c21c879898130d2c4dd4c0794c22a5c54988d317f6217a602c781123d300e0b88804980304ac23e856c97ff0dbc1f04bfd91860d6a5fdc91f0f0226ca5fcc4e70a092fde3c081e297eb18e45f9c34b00292fc61b0847d00152fbe4dd834b13592fb648e854a97d704141978af70e4a137434c854b08aa17540d089e3147e24d45808be992ae08a258ac52d16292f9e51f8a4516012f961f982c515c22f8e15c838297c32f6438c4bdf848a0ae41c184070aaa21525eec45b0b5e0fca5edc1eb01561fa4420870912e624c42768591161a110419f84190752167c227868f0e3e047c1464bd993021a1a570cae102f52b8e57180a095fb1fbc57e4af7816e2bda57dc85d15f52f5e33a889c97ab182c1554bd38ede11425e8c0ff10852f3e29481d8979b0dfc0184bcb931e1a525e4c32b0fd92f1e26c818c978b) (ReplayFast.packedGroup 6 0x2f546be4c2b974a30aa5e0cbcb12f133d65d48cf499e32f046784e3f9782001271ecbc5081938ee5e8895e9c732f4432f4e3797a20e7271acbcb00d138ce5e58310977b2ef41584e31977a115a717cbbd0eed38b65de88469c572ea44864e29974a234a713cba50bb138965d2880c9c4727bc3e34e21974a1f4a5e1cbc300452ebe5d785429c3f2ea43c44e1d97aa131270dcbc1092d38665ea87429c2f2f043d94e1597820512709cbc105d138465e586769c1f2f2c3eb4e0d97520f5a705cba9012d38265e584c29c0f2f2c4bc4e05978603e2701cbb9074938065dc81fa9bff2ee402e4dfd9752180a6fdcbb90abd272e4e5843a9bf32f544be4df7950a02ea6facbaf02a537ce5ea85de9be32f540694def978a17226f6cbcb131937ae5d481149bd32ea41604de79796075a6f2cbcb0a4d378e5e5837c9bc32f040d94ddf97aa0c4a6eecbd50cf9376e5dc80949bb32ee41ea4dd7977223ca6eacbbd0809374e5e586929ba32f2c0174dcf974a08da6e6cbb90b39372e5dc87049b93285c4034dc7974a226a6e2c9cb0f91370e4f787fa9b832e9425e4dbf974a16826decba502dd36ee51587869b732ef42e14db7977a1cb26dacb6900f936ce5dc86ce9b632f440294daf974a06926d6ca2b130536865a68da09af72a446bd4d4f9766353a582cbc11609336e5c28cda99b32ee466c4d199772346268dcbb31a3528e65d78a3895e32eb45784c5f9782317a698cbd51a6131ae5d48d6896cb298c5b24b1f96522c7a617cb4f185d2f665ea8bd89aab2ea46aa4da59782205c59c84fc98072a446014d09970a34226c1cd8307592c365dc83e5034623ca583cbc1141a28445ad880b102d364e5e08a0d14220d1459284fc99cf2a445c28d7a9a2f2f4417f4bdb977a244c43e81df0b852c2e52681a1148235cc5858821055e16a40358141083e13d43aa858117b629bc4108a4d034229041778b0b055e16a40358141083e13d43aa85811a2e01ec0f58ce715f2364c1a387410f560ecc0b988ff160e11e46b98b0d17962e9454a8a930cae18346d285d90e7e00541a5863919b207ec41f8bc5074231ac5918b049b572e9454b8a930c1a30326d4c14b113221026d3c47d0b5536965dc8ba5152a2a4c17c879f0bb22fd40fd4da39752176400a8361069611f425c856d11ea29ec3eb4da19766019c11d856a9af32d8c6bc4d4595f2152c5268d45055e06826cfcaa9199536765d7879498f329845814c15975e11ba5f4cba5053e1762673cce711961e8c4b9870910821fa405581eb0b021d544104d85989e1bac41081eb0a7e16046c28be90eaa08a427a8c15083e31e40d04c1396ce2eb41138c1296232b1442f4cd599aa0cfc31d841909da0bbc62b8b109a2f365468b81ea9b370d2c3904d9986f2094a6cbc845140e34a26a6c49b10821b543844c4396ba0dbc3d049c5977a041a610c5f7052e10f461089c51382310a610cc211a9934463a087ab076634426cac02b1b1b0aa4570c16d1943080463bcc77018e0cfc65082b915c211046c685909b2735442f68820962b2c544104d91867e1062627c821189e2faa6c7c66f0132148c58ec4d51a7b1884656ccad078634f26a8c14f1b17362c6a88d73163936366b982ee9b17315c6a84cad808e1bac1c78cac985330a4375853f14960a3257fcaff1b1530a66148d8b94920682656cae905192fa6608828c939b27346568be8939b291c1464add95ba2bfe22a8afe97d330a456eca4503412bd657a8adc9b1336245f489cd1382361a6c4c9c91b0624d26c3c97716013616526828c95d329345744d839b06361406b889706a136166c288150fce035a6c2c00111620d426c1cd831b0a00042db83509b0b205419080d69b07035c0b483509b032f5413c4af9982208a45258a470cb2255c4448af9126935fe57f8a4d08aa06826becb55054213126bdcbb30ba5354e54b8a931aa535e65e08a99152604cc5cd87b29aef1dcc2d68d37975a2d9c5d28d37101935d62f683469ae728945118bde9ae32ebc4424af795ee09ba6b7cba90469353e5a68101140e0822612ca41051a14fc3758ba9147e06844438c2497d729cc5388a6f17d609ba587ca4d051a2c3c08f8a23144a1c7c6a78bdf1621353e6a7868e9adb2a0453f81d1171613e262acbbf103631526b5cc65038535a63838b7111e9359e4ab858a9acb24243718a029ac701941d6897717ad35865d785849abf1ee41eb4d5d8f4625ca6adcb0b1042313c0824d598e122102571cae30589351e31d83a90b3e113c347871f15a2272c146811f0342160461486eb0a7e02ac3f488410e1225cc49882ef1616351c4104d57977a2a5454b82b09aab119c59a861a9a6b2eb469a4d53958a1e626a8c59108820cfc063820102da0aa401585bb10ae1e4438f828d0d1e2c346a7c44f09da167c31d83a89a9b03a421e882f10da26fc56e4bdf97be352e5798be0961f29345558cd5051a0cfc08f871f0d1e113c2cf83a90c76106427682ef18ae2c3a6a4c6f907552b9e29f821c960b116c5068a11144628945828ae70c2a09f40538b550365351e3aa82af09ea316e62d85a89a8b0cbc392826e9a872a445d9880497c72c145f182c49a8307ac2c04ae998520682584ca911766233260aca7314e20cbc60a888904de2be43928b0912692f660368b370fb12b865688acf048a))) (q (ReplayFast.packedGroup 6 0x12344368641009a2bd26afcba916fe357a7cecb4d17660e042b54d0797a2341a660c4ab177233025fdcba5158a2fea60bcac3182d372659586f9001a37227cdcb2d0ae21b243314c7f945204fc4858c7e9f332cb447c85590cc537de27f88bf1bed3e5e596861900b2198a7cacb2b0af61aa46e44f9394521e0422f8c7e9f231e043988df69f1f2cac0d68dc89f1b28a415e8c7e9f1728a40518c7e9f1328a430b8c7e9ad32ea437a84a11ad135f65a58d7c981f2eb45c58a6116ce2e9432b883f181e09ea68ecb67175a12ac68e4f8794ca2e9c1644d1394ca344a7c2ca65174e04727c1cbd304813e065e981769eff2edc54a824c9efb2f2454e80b29ef72edc08c4c8d94263232676ca1319d93de65068bc709c53dde5e48a0f09493dd65e38a9b0b0d27765d389dd10393dce5d389dd01b53dc65a68bb300cd3dbe5a68bb3075d3db65a68bb304113dae5a68bb30ad53da65e988a29ecf29945d3846c9ecb2a545db85b49ec72ecc54884f09ec32ecc54888cc9ebf2f2454e83fc9ebb2d9c5d68812986b2eb461a4f5b96ce2eb446c4a53975a2d9c5294f59975a2d9c13d4f57975a2d9c27c4c37974a30da7aacbc7153608927a9ca9b178e1bca5ddca9717762a8439c4f51952e2eec5508264977f2efc4f0893e96c3276c23e852b16c13d3e4ed84ff02062d827a6c065091a21b432c8e4296cb2c9c3c086e916c93d2e593857f16c935b65d68d6c97232ed45498b90972b2ed45498b9497272ed45498b929e93281444a87029b6b285c1e08db49e8f285c0a68db49e8b037c280867f0e213d0e00781dd03253d0635588090c5e0e6a56fc4690cd22b7c2424d51904206f46a885ed0d6535d64108d511ae932260d08c890ba92bf657e81a09a2334440d04f3f83420abc1974f3d8342115426e4f3b84de1cfc2e0847895f709bc39f872515f53ce613785c1024d33ce67982c495cf0b1419982d095cb0e240208761100136461c482ef15ca364267cc38900822b943514c4b98960e22629cc53071131d6177804118ea1062650c2ef08823642575caeb05dd363e6c782db05dd2c760a58219163a226407e4c87829632846434ae195c2181410c4d8d851a1b9c6c6837919f13656146807b1b2a22d408f4b15851a1d445738b1498e70a34639811e9e6f00d42ea4f3587e6029c2d7877c9937326c1f94cbb814e1c6465d877c9a3f347c0534c7798ee159424d4f338daa126a6ccc6e700f636346cc4f318dce01ec656898907f13cbe3738989015534f669e83270dcd327603d8c9d1959339642a8ce503cd320e64188549e5b215402b808c9e5722440f34c499892079a794c04108821a8a793c041106620026c5c5cf05bd333e6c58cce942b1be44998a1494071be42bc8a029b8b1be44b28dc4963f1be42218b1e9e4b1be41714f238df225ba790c5710c7e285278fc57101e22c7a78ec5710bb93c6e2b8824a9b5b04fc07a8dac95a704fc3d88ad2955b04fc2818aac951f04fc22e8a8e9e3304fc3304f1788fa07045564f1588fa04345474b5d88fa1cdc5ae4f1388fa1ff2788c47d06e53c3e23e803e9e1b11f41824f0b88fa0ffa784c47d08053c1e1a582c702353c161a5835f15592de61a5808316f13c0e1a580bf16b93c061a583169dff0d2c3fa4efd86961d3277dc34b04a13be61a580b493db032c3e789ec9def032c14e8b1e9deb032c49b4ef38196061a778c0cb04053bbe47c80c914293bb647c887714053bae47c89509dd323e43214ee789fe08845bc4ee589fe1dfc5474a7589fe13ac53a4ee389fe065c5ae4ee189fe22da76fc4ff12cd3b761b780211b593b6e1b7857715a53b661b7846b0235388e1b783011c453b5e1b7873d14e9272e1b7875b13953b561b784c69da70dbc0c74ed186de231a767c36f0d193b361b783f69b77186415f8dba9d9718643d28a149b87186419e8dc29d93186411989ec9d8f18641818dc49d8b18643dd4ec38c320cc2760c6190c3d3afe30c83bc9d7b18642544a278af60d645134b3b8af6005c59d4ebb8af6166c4f64c2f8af608546174eb98af620d458f4eb78af6266a75ac57b0e953ace2bd82769d6315ec32e4eaf8af604e2756c73f080211e2755c73f123a2bea6b3c9350c820e540ab4c21926a19046b38c209d531e0443a8ad29d4f1e040098aac9d4b1e044728b789d471e0429b8a8e9d431e041348a749d3f1e0431a8b5c9d3b1e043df4e9b8f0210aa74cc78103313a5e3c0864a9d2b09246dd4e93937a36ea748c7b5185d3a3e35e8c2e9d1b03645134e8b883a2852744c99f16753a1e1728b3a9d0b124c5014e8386d2370a740c8711b8539fe44989ec9cfb05944f64e7b896e27b273cc3b51b8939de3b18b1e9ceb145458f4e7380e22c7a738c4491b5939be41d8dac9cdb050c5694e6b85ce2b4a734c49515a5399e4118aac9ccb0f1c5bc4e63909a2a3a730c39f1c45397e4b08e229cbb01547114e5b833629d272cc8c914e9395e04389ca9cab0a544e54e538b962d72728c9630dfd393e0e588ca9c9b1fa40554e4b820a0cba724c401024d391e0c283ec9c8b03442b94af5895a2bd2721c88915eb0f3457a4d259772349265acbad1969331e5e58cc69a1f2f446874c0d974a303261ccba517a2174404e8c389c832f445628d0e9a032ee46804ceb975233aa603cba5180d34be5d48d2e9afb) (q (ReplayFast.packedGroup 6 0x33626d9cc991b65424e59089d9207942460ce8d54a11f074481a508d9c72306c81a508b969236847b88be1004a2bca844ca6f210f2bac66290859ab242142c0506f8c760ea46378e4d1ab22bac83c9043114224048378cc8a10b39340f55051949a39246629050a107319471d5081980a1b6a837ca95152e2a6c54e906f0c5617445ff8bbca0ff2a3c3944e6f9876042c737507d8dbe282c4eb81211c4141be54b8a9320dd41ee7058b771be141e66b98c5715d537065268d751a213c6678c889e93ff17447184e03952a2a4c8298e029b7f36fc4ff8dc0a0ef410481d8cb91f4632046628ccd0b0207ac7268d5915d641d65678ad119dd41ce0e88c3ca0e334ac797506f996e3cba5acc40916b23a3a836ca1f1d1d41ae5908206a0d32b44567906799e6417c5f2506595f22934805506395f229346628c5b201541866618d1f20bf28845f0505d93263cea82dca07108a3dba82cc51b063e415e5f08bdca0ab04846df505399323d62647c4cb0a360c7c6474bdf999a146c18f8bdea0a3316c79f504f94963044520904d9ace270c4e389c915e9412e590903ca0933cfc6628c5a9a3331246254fe995523fa2642cc85152a2a4c68c82cd1bf5411e58b83a915d236a47ec5045941204846e35043a0822aa47958f26a0832ba46ae8d591fb140fe54c8a93173e386a81ec4f31ce540ee7278aa919c940e671590379e361e9a81ac2431ead40ce7d88c4d1aa230c462d8581161e3e82818ca6d14d63a7a7b2caa318953e167dd899313d2279c57d8f3714da29ac6c38f3b184d2f0e5918e1e9ed335cc2c84fad97163d5a816c6df14123a143c18dbca05f26546fa4f7d897e3d8a767c8a51ead3b5e4f38c8915ed2c6e1c08f6c9da7333c6624f5f95b638ca68aca8d17121f045818015163229945c487c1151a2c0c00a8c091eb22fe424889b31d3a35dc69382430d6220dc1b588a50a2e2a0468a8a97148e3d7c56185211da62e947a98b6300762c6a769ce33153a3b4c23b8ed69da73b4c5ff8ecf15fe3df27afca47171230247ac8eff16323b547af8ad11dae0744290902f18d60bcc8164f5f952e2ffc54a8a9915262e246048f591dfe324458c8ed51da631ec7678ecd1ebe3eb45378ac31db53eb67d68d6f03a23da454c8a9703a214845e14f5f97fe38c476a8ed318f63b3c7668c6b1c023d7c5378ac31db53d7e7af8f851eca07447b44d15971230247ac8aaf1a292bfe5378edaa05f3b548178b63064a2bfc6f7502f9ade2444816ca7b1f0639c257fc6251c452b765678e589ecb27147b28e0497872d8c1928def17861e147188f5e978727147b28bc29efb382471983071efa3dfc7184d7f9afe2b7457f8e9e987b37c461e8d16a057392c8158c1f1f7d40ae79e8af6a053174471d5027993a356431d8aeb075236146378c66a04b322457b4c419e7a2bda656ccad002213cc62050218c9e05e44438b89203e0c3c8105023861e3672810caf116d60d3467b8d9ca03f16b45c488871eba329c6b7501d9e7e2bea80dccb319053f9e5ac8fe6a0331e7c0fb8da91939405e2f88de2a02b2eec65b5013968e37aa6fccbcd1bf140465408a3f12361aec807cf5d1eae0b345af500d9812398a805cf3f183d402621f9004a00f31bc7268f2f200e3fd46d4500798de393479780111b51401679b8c1ea0073cfc57d50019716304a7ffc9931e713ff64e189c71ff725dc7a64d8f9aba363c6ac8e4d1b093fe64a08a1f0c6212bc7478b371ee13fde5ad8f8e9feb27645928e7299ab18ec66a8d73197d372e7268d5907523ccc6378da919923cbc63388d103be086c6e54ff39dba0ec47074ff1813a38a27f7ca851502042c60a4cef899633ba7f6cfdb1fc23fac6b98aea9fd72aac7f4cc491e513f9e71f8cf108422efa7f2ce4b1fc730746264fbf947e36247df89c3138e3d327f0cf2715563caa7efcaf3190200945714fdd9c9e2aac6724fdb947e35746c78d591ab63f667268d449faf25042658ef517ba347c0128b511d213f565558e4f1f4633927e9cc831f473e8c6594fd19f76264c4f48fd11e763efa7e8cf3f15f53f3e5d080790a1638527d9ca13141a3eac7974afd941a283c6f386bf1bc93ec64f489e71f622bf457b8a6b13d23cf47d88fb295fb3efc57e4d4583d632bc2c08c5d1a893f3657c8fbf1d4d3f067e08be49f972bdc7dd89e913ce3cdc60f8af91f7e31cc6448fc98b0231727dbcc5b18e63eda7e3cfbb13ce27c435d8c09194a00543e88e2714b6183479b8ea115f629965318a651add3f165128a231f87347c6618fc1959a2f827dfca491f65290e6678cc518b63ec46268c1d1a422c3c7d24c219842290c320865902ad290e51e8a4316013ef679b8afa9f7735d43ba8d1118b63ee65878fb78b0233127dac9e9161e2f9c2c08d67198a3ce462d877513253ece6138be69f63392c60f4faf97063d727d6c9111f093eae0ad8a01111d3ea65c1824304723e9e7ae8bef1a853e9679f8c1e97af27ac4f48d830db2081c5eb4fa3944a288c2658c8e9f432bdc4f489e71e7e32245368a6b1b0e307c6134da39796368a64fcbb916ce327a654cbad16ce32a25ebc97700ca2f5a58dcba9163534a62c68ba5141634a468587d29a732eb469c4d27975a349a7cfcbd1196930665e58c1899ff2eb45c18cfe9c870194246886d126a0e547214af580ca) (ReplayFast.packedGroup 6 0x328e5e38dd0a1d72b0c5cb8f9297bf2f7c66690c521d6315c58b83a918de2be4526900b18b63314769858103d6328c1f290ad18cd328e6668af9149a402c62d8cc50b0207ac7268bdf1da643148758c57162e0ea46408cf31972328c8758bdf15f229348058c5b1da62e1c6bd800b1876438c54681d11a2d328e5718e8f15e62f945f08ac319462f1c23f8da9173e31fc7c5811119a2433c81f4ca3a18a22b46668af9149a402c62d8cc50b0207ac7268d59183e320465c88db18ae2c5c6e0899319463744047868b179217c479d8f331e6e339c17981710c1a43b671183429e3b2efc78e848697bf43146668c8119e632e45038bdf21ce43a40808b3717c22bcc318906ca1d733348628c8119721b7c6e089931e72413c4eb8a091142373a874d0c5199a320465c8941140e2f7c7b84dc78f26371a873d0c5199a320465c894117be3dba747c631143e26145a88e8ea1cb183423b8e291c1e2b4e5fc8490a1872a5c54990c3196d42065308d53210238ca845ca072115437601d8da3973e3e2a86fce4d1a8335046624c0b859e05d46668c570ba2305c6ab885b1cd5357e6af8e0d21c30bcc7c150c59fd243146668af9149a402c62d8cc50b0207ac62b8b17075231bc8708c0b1e5d438660590e09db72b1461d81d11a2d302e5308ccd18ae302c3068dab1c521ac40e18a2d1db5302e6668c571496291c54b8a931cb229d47848c3b181634ac7354a2d98ca34aa870cccd15f229348058c5b198a16040f58e4d18ae2c5c1d48c6f190232e406a8aa9154a43846668af9149a402c62d8cc50b0207ac6408cb9128233cc6e08993140e422c5718a2d199a32045038cb9128233cc8458ae315f229348058c5b183e37044c990df199a32045038cb9128233cc8458ae318b6315c6e08a4b148e2e343e08da31cb23cdc69d8c3b21ba2b4a86fcf3b1b2e2d1c79b8da11ed63e745f08bb121be3542870ced321aa05d416789ff1992438c5468e3b1a2e1d945e68f61001634ec5f490e10cd62f1463381df1bae068c68c50e1a1aa0b3c8718a8d1c76333462b82671cd6124457c8a4d2016316c662858103d639346408cb9041e2c5c1d48dc11326382487090d50922383c704817513fe0b3c6668c811972035462b8b171496291c5c38d7b00161a9c69d8ea10c1a11dc2a38e291d522a344168d17179a0ddc6e550e195c643846668c571496291c5c28ce70d4e3a843e08da2a1c33cec5a5882d1b520a845918deaa1c7438c306817121c238a2871cccd18ae292c5238e591cb634ec5fe8e29088a3d82870cbf11ec128b651682d51e75437e133847702163fca86ecbe921b72a3471d4da3974a18346d14a2d978a39346668c57162e0ea46378c81197209f44a08cf3140e429c5a3908b1b422b8c5f086cb09022bcc6d48c67145a2c8c678c8d119e139be4688dd695a733346408cb9128233cc503884521163dac5718b3d168235440e89035187e302416780151c72434614f8e2894672b647074c858f3e0be469250c78f1a346286cc9ff013a05d45fc8e28a18b3fa46e08993218a43647f490c51b82264c57c90c7183e3ce4642904ea18f43146e0899315f23ce479d90c7209d436679c904f141237044c98af9183e43646668c57162e0ea46378cc50b0207ac7978a33158a333462b8a9715262e146738d0700161a9c78490d11d5128ce7698ccd18ae2c5c1d48c6f198a16040f58f2f158a28246408cb912821b7c6798a971526422c57182d51466333462b8b17075231bc7978729180a319436d907115a528ce42f89db1466388286ccf3b199a315c58b83a918de33142c081eb1e5e2a5c54990d9199a33142c081eb18ae2c5c1d48c6f190232e44a08cf31b822d1c8458d971b423dac7ce8ae31e6e2f845d88d511cde41c286cced321aa096c1678cb720e2435e21c8e6aa1ab333462b8a4b148e334453a90d382e23d82737c47704ce39ba636c3771a2e31b46fd50d1887232da569ce0908722b4a867cb711af543362b68e0e990b275c6668cc50b0207ac7268c57162e0ea46378c811972083c36f8dc1141242fc8648f3718ce32145048ccd190232e44a086df168e432a642ced302e23d840058c85178a0e842408da915c62c8c5a58deaa1973dac4558e20a193275c11f8dcea18f275c6668c8119721b7c5048e21146728246668cc50b0207ac7268c811972250462b8b1707522a5454b8ba311561e0c3c98cc90ba238c40ba889f19a231946738e3b1da628145a68f6b16663a12740ca3114663a02862caf9149a316c80550c3a1023822860cb831af542fe50490bd8242388285dc2cf217333446bd4e038a421e7c70150b7994e3d6285acf330c5a2f62859ccc50b0207ac7268d5915d62b3c5689056a1631d646645087998a16040f58e4d1ab22bac5679086a15f2d4470e50ad970642a2855c9e513c6083c8489093040d42a632b9052a10f2b4482c5069a0d2421a670c3a10a16317a7ecc63b07522ba46648fd89ba704f477486091bda374c2f8863119c127fe54a8a97013a27fa853ca07168e3dc2588ca61152e2a4c58850a5a106227a851c2311e6542865629028a13f11fc6694bbd8c760ea454a8a971ab233245758a9d1c5e19e45de5063999e418a84ed079210a331284dcdc113263ce284cccc908b2319a84bc1d1212b3d8c64ccbef2069414e2908cd9a0a6)))) (q (q (ReplayFast.packedGroup 6 0x81c82386a521454336606904ea1872ba46a28a2514462f7c879863b075231bc861843917ba2f848388477187643326e8caf9149a402c62d90770dbe37044c98f39183e2f7c87b90f31496291c54b8a931e6e2b14841904f217e276c42f825b180a29d436d8d8b95362a747194be98f72388a829cc5b167a2d245a08fc51aa2074481a8c1b1a2d43de820903b15f2293465990f720ee316c805508f989a2cf45a48b411a3e423c6184e91943e3a4287bcbdf128243dc820903b196637044c98f39210e414c45083e50a5e413c8778fd911fa27fc0ba8bf917d1414e5ef8af9149a402c62d9041207632cc87b8941210e29bc6e089931e72418c50388db0dbe2a545499053209e362c5629089141e283457e8dd1178a1f2c7e28edb10a235e463690ee9b172be4526900b18b61d1c4a08bdf1b1622ac0c09089141e284c6db90a51fb135e66e0899315f223b428c8f3b1af2411a87acc791ad6345a852d0d90ba227fc54690a49b172be48318a071b82264c7b58b3d168e345479d505393ae373a83ec9e92111421e57c8a4d2016316c60f8bdf20c618ec1d48c6f1b823f2c79b908720b543de820903b196643dc83b8c5b20c92fa632b8e26a1ef43dc820903b19662f7c5f48c5b213a41f48214be995f22934805507d98b62f7c8318a0704fa25046e0899315f2307c79c907d209e2fa4537905315f2307c6e089931e7241f48278be914de316c5ef9063140e25045a68a99152e18346c58dc113262be459e8b471a2a3cea6c5cf6b1f3a02940c088ab021e33146a88d8b0b0243d40f591011c9a35645758a0f1422284c5be82431e322a1c5458f411e863d147228c4521d2391c85481250ba22b7c4a48599054e1472854cfd903be42a487750e990f6044c0a34f1997be43646938fd90cae077c8775101919e223404550f589d203b400d4be9a0c6281c4a08dc115f23cdc4228d971ed6417459e8c931a2b1f0468a8be921ea3d7283ecc5b17be418c50389410dbe2d344eb823f021243bc83e8a6f1fb2321428991011ed633142c081eb1c9a356457589e913d638842a085391e3141f66e08af9183e418c83e8f369e33081c5948e84a20337044c98af9167a2d1c7018f3a990b049454a8a970b4e38bc387889f17fe3a7463283b1182e383c71983a11ea528b65a38f6aa1ef410481d8cb315f2293487b907718b6402a606ca61152e2a4c3068c0d1c521ac40e18a2d15fd43de87b9041207632cc5ef8c85220242748218bdf20c6281c537827d128237044c98af920a62be45ef9063140e29bc3a38427128237044c9860d1e3218345378bdf0f82389c358801517fe32444ff8fd921d243bc63f81eb0b02331278ccf3b168e3dac7ce8bb1030222ac6a88cc50b0207ac7268d5915d6283c5098db71fb2090c86c85d113fe2a1c78c8592990b418c50390ff0dbe413c4eb8dcea0a7414c5308a6f17be32148778dab15d6356472681eb0b023312829cf3b168e3e746a88cc50b0207ac7268d5915d636ac877865716fa414a6d5ca25144628345088a6f1b562f745f084772102142c82388d11b4a2f142238e0f1f863b6c2b64c7f8c760ea46378c7f1c9943a654a8a9321d141a65f19068a2032be45268c5b201543fe6e089931e7143f657c8a4d201543ee3e08d26a1f32e2470150f799262be46e090f71e6e307a87bd063140e250436f8dc113262be46cb8f391e76415482787c11a2a2fa469a90f5906e145c71d8d6b1c4d2fa661f8c09059e00545f48e3aa1e718ec1d48c6f15d23cbc6a250f18ece23446d24d258cae3492874c79f1c01439e3d38f1b1bd1329e6538af0a1df18ec1d48c6f15d2319c6a2503f943e3f5a63fcd5915d6283c4f489eb14263ecc5ed84f3040d380e4aa8e029f8333cc18f851b1f81438e11c8d429623333462b8a4b148e2c44562825b180e183453a508b9e72413a5efcbdf2116420c6668c57162e0ea46378bdf1e5e07ac87150c58ffe38c2868cd171c722a34868508b97be422c66690c518fe320481f8ae321aa096c54b8a9321de32dc5e382cf19e6352c65c88db18ae2c5c1d48af9149a2b146968e3b1cd617442fa90e7199236a426f88391bc5439e72681eb0b02331462d900aa1df315c58b83a918de3cbc0f58581198a316c83250cf952e2a4c562885f04b61ca46688c651e633d843b28e3aa07f2f7c8458c7f218a333462b8b1707522e1c6bd800b187640fc62b8b17075231bc5268f2f1a7a07ac2c08cc518b63cfc724904f0fb624047988cc906ee433a81fcac51c76345c2e88377213207ac2c09051209e1f6c480903ea13331bc84c8e4ca19f174471c508b999a320465c894119e6422c6668c57162e0ea46378bdf219e07ac7978c8119e62b148778c5b1da6281c87390e90702040459e8d5117c2090c13381d11eae306c71d50ef95f22934805508b95c6422c7698c5b20c9433e57c8a4d0b02331462d900aa07f332464e4c7f97be333462b8b17075231bc63f90831e5e07ac8714d4b930a22b46a550e3949a16046628c5b20162be2841cac51622301c394829f210531fe6668c57162e0ea46378bdf18fe16040f58f2f21c6435412d8dc113263ce48278a09158a320465c86df152e2a4c6e789db10bd31fe57c8a4d198a316c80550e3999a320465c86df1b82264c57c8a4d20163ce462d904f1da6282487388ab1b7d) (q (ReplayFast.packedGroup 6 0x2be45258a47199a315c832905d1cb6316c5fe90f317be37044c98f39209e10fc84550f39e6e307a718d09b209e419482e8e3118b62f7c21f9063208240ec65990770dbe28248798ac51616433c67390ef13b6002c6158c3b056633ac71d4e319e6e307a605c2b31b79422e6738ed295d3370457c8ae917be37044c9850f21152ba679b8c1e9cdf1d9c7374ff580223fd2661ccc317be370457c8ae90a1e3cdc60f4ae99b82264c79c904e99331d1c43e8e79048e3752661cdc115f241746618c9921de426c8278dc115f22ba45858f37183d2ba662d9064961742745ef8a4b148e1d7c21f904320c61e7c5c28ce718322ff454d8e5a9933426c8278a091b82410481d8af920ca316c65990770dbe326479b8c1e9987370457c905d19862c2c6618a0913ae33346408cb90dbe370457c823f18563cdc60f4b0b97be370457c8b0b1412275c6668c57162e0ea46408cb90dbe2ba45c28d7b19a2302c7188cc50b0207ac7268cc902121e4c6de4e3193ae32e436f8af917da293462d8c891856042466490f919392ba66668c57162e0ea45ef8dc115f22ba4769843f1e6e307a574cc6f17be2be45f68ae9149a316c644843f1a4207ac87c8c6696173fa43af8f37183d32664eb823f185541ae3c98dbc9987413c6e089931e713036290895519b1414e46885191bad3a063c69101943a3e3a87bc8d1143e10241e750cd892238ca5f8c60d1706195c6018bf11c4d2f7e5ef90cd21ee37044c98af922023a04866860d21ee34240058d3b0f82389a880cf3b2202414c6069041207632cc661907701aa083c5ef8e81218641f484e90f711da2ddc8358bcd17063262606ce8121ee43345ef90f302e218345308e2903862ff45844cc395f2293462d900aa0a73a048668bdf20a6330c84e9043181a2f7c74090cd16163a0487b90cd208240ec659907717be38c40058da713fe3f643a3842714de2ba40ef8c7f1a892c2e585908899872be45268c5b2015414e82990cc96ef23b478c50ab8f823d6264ccc031932354287fca1d1fed3a068668e8120a72f7c8798a6120a53a0686690f717be3a048328c5b213a43fc82183e5215a43ba740d041207632cc740907718b6419278cd04115522a945868f2b18a542ce47d8dc2a1fb36747c15101a15a43ba740caf91b823a045ef90cd21ee44045ef90cd21fa18ec1d48c6f1f964194859800b1b4e27fc7ec89ad1632329469d86a71e3242aa880d0ad21dd3a0679b8c1ea16738c487b50ab97be316c46d90f7219a410481d8cb31b82264c57c8293015a42ac79d8b851bda379c5e38631216631b47408ba722021f045468d6f1eb22ddc0e88f9319853c665fb863b07522a645498bc50a323c6454d8d8518be35e278cca4b148e3a826bccda91c99438e5bd90e2a0d735545a1834120d637aa855c8ed215543f65ef906518b6427482190ffa1ee292c5238e310d4e33442488d8b1d4138c65c18d7aa0df389c6b58e38a2031f0469a85171c4943365ef909b21ee4334880904f12023f6483781710b4e38c2837d0cd22022f7c84d904f179618ec1d48c6f1f9641948378c5b03d616046624e31a1ee2a5454b85d11c6205d46688f60a203440436f8af9149a410481d8cb320ee316c8055101a20243fc8278a0921fa373c5ef8c5b20fa430c4ea82070a8236fa675c5d11fb14406820903b1966370457c909b209e28248328c5b20ee307c36f90551e6d428e5c18521214635ea76dc5211a2d31b62fd88ad1bd9421e3188a1f045543365ef8af9149a433484390ff209e31b487b8edb02e23d845ef90f3152e2a4c00586a71e1230ec8808cb6a19b410c84e8c5b2015421e820903b1966421c83b8c5b20c9421e84390cd18db410481d8cb315f2293463686df20ee316c8054c6d98da2f7c87f904f21fa316c83e90c3141233aa636d041207632cc636909b209e28246e08af90dbe307c82a8f3698db41dc62d9064a20329bc21c8d2d1d51431654a8a970b4e431276dcedb17be2be452681091fb244040928a6f18da35e2880d043213a316c8054c6d958a002c3538cd11876124471d8e330e7610e47544d79a1ee05c47b04edba1ee2f7c54a8a9721e605c40848f611fb2002c2d38da70ba238c25decdf5186133ae6e789d5040e15046df4a7994f233aa851cd051a2d430e4f59088a19b370457c90cd0dbe2f7c84d904f20ca316c84e90432186279c5ef909b209e04248518a9b153a36147198e4d0ada369c5de50a398b62f7c4f38aeb1ab239340f585811989430e8298a090242276c71050cd9e6e307a841c79f1831414e86790f6a1732e0c85c5087a08240ec65990870dbe426c8278bdf21e6275c6e08af9183e42fc79b5087a0ee316c83250db8ba2436a6e8cb3316623a1287bd041207632cc5ef90f721e637044c98af9149a2a5454b900b1e72316c84e907712823744821908720a643dc5ef908321e5414e827905312023f6456285a70ba238c444f8c651c75414e5ef906318b641dc36f90f721e62b144a08a072112414c7b588ab1b7d37466e089931e722f7c87b90f31ba243346e88ae917be2be4526900b18b642246a28e4d1ab227ac83e8a6f20ee09f44a0820f0dbe37044c990f721e6418c503863b158a414c7b588ab21862f148518bc520822aa455281f70f3e411c8778b071e56314a851cf3b1c42404c6aa89d51646) (ReplayFast.packedGroup 6 0x3f343b983a918de31cc2c08cc518b6298476b81711c52070c5fe8b089f9b34845a381591f9a1dcc1d48c6f18e616046628c5b14c239346ac8d5d178a445c1b683d10ece3ccc6d485ad044e35dc7128b7117161ac44d98fc517ee3b5c0f489cb07e232cc7538c831f9e3c9a88bc3a918de445c6334fcda22e319c2d682271aee38945be86b1136600546188ed1180a302461a8bcd1f9a2c841a28d930bc601d47918ef322393f366d48fcd041e035470f8ba71356272c7998bb7156e243c6ec8bbb176a32dc2858c689f9b30144e18fd31e4e142c79a824f1f99450669e8cc10c760ea46378c730b022c844e0910d1c9a356489f91411a422d1c5038ae52026281c59089c114de29c45398beb15ee3ff46268cc51602316c6448845222244ec618501395d63ec46628c4d18b63bc43b990131382331462d8ef10ee63ec46268a0714c235646ae83a9178a0db43b388ed1e6636a41138ed72232089c5be8d76a23330c463f89411fa644647935013a02622bc77482271f3a30c45be8c131812005461b4ae58c760ea46378c73221a39346ac913f2282348466085811642270c4e08d3d18ce2b945378a7114e62a6c54e8a9f15422bdc7fe8cc51602316c631910f19112b965758cc518b6445c7784f35959201e43604cbb899628945118cbb159a3cd25e0ca6117822b4c7145015998a451662d8fa4a2772df489d51178ee6445a8a0cd3d1982298431d83a918de31cc2c089c12282331462d8ef11706089c6bb51419a7a330453089c1221a39346ac8aeb14e229cc7fe8b011706089c6bb4ef19dae29b45358ffd160133ae2d6912498c72f143b98a611c9a35641d48c6f18ce16246d78c630d6226cc00a87e318f630146488f330a9e1e2c5648e051bfe2ad47e64cc18c760ea46378c730b022c8459489c1137e44347268d59227e330431d83a918de31cc2c08b21138244347268d591aba393c69e8b8319d6331462d8fa518422754778888b2282270463791451f9545066338ed714da29ac0b88ffd1a862c04005834319a20f742d68f09194a3c4c7d78a511e5a388c8a08e73176a1ab41a28da9202a35cc6ac8ae51ab945065128a23164235646ae83a91fa63c9c8a08ae708ee3d1464d8da9159610e46d14ef193aa28241d48c6f18e616046628c5b14462c8459489c11c9a3b5c5368a6b1ffa2c045b58c671de21b7c8988e731b9e388459886ad062a1e0c7428f211e913bc62d683dd02e227545128a23141a283c5c18b211ab2357472783a91fa645047a28ef11b523c9c686850b00160d0c6688ca51f5e29447968e2315ce11dc64d8acb1b4533066908b4d168e281c66089c114de2bdc6628c5b2016322461089d51a51330657589e7198a316c7d28c210b1a27546608deb1c5623848a48e2111561e0c516813d05c22c7c5018a191d95452650386710dae3afc7748f9d13b9451e50390cb8dbe25048654cc1940e22bc2d98ee91a92432a680c4ab1a0233047e6501594da04942859014a28b2e0c5368a6b02e23ff46a18b012287002c2d68ca5224945066ae836d11da3ccc79381e922812dae2d681711706449460489ad1a853bc63ed8dcf1bce3bc404d4f45868a364c77b807499d72e0c59089c11ab218ec1d48aeb14de29c45398a9b153e2fac57b8c4d198a316c8058c8918423ff489b89d50a1e2c044ba80611d7216b478d8bb5222630c461991391812366c6558faf224a29448138ceb1e8a2db45b58e1b1b5145062a390eda1da343289fcdc115d6308c5f5513d978a23b47f08d0d19a21244704513b844e29846bb5139935a350a89bca0913aa04842878e20a17b28244ea90bca26b05c460489ad1a8544ce5a183411c5544c636f820f1ce6373c1ba8deaa25f2a0451f8ca51e1644b65af8faea24b2e0c892512b83862ff47b04b0b92fe2c2a894ccb9190140be5a18341205d44968928faea0472a145409022a24f3d74892c2cd1ead448e60d8f56a2432e0c32b8d26a1c72a145408a3f04722dec87189ad1df6366c88fcc151b3a02a47c3511d9c3e37645d38bb71395446e1138b831aed446628585471b5e2b4c70351178b5a29842c48daf002a070c6048c35222b06240148aaca2272d0c2778e2a9a5304844228d28a22320c42779038a21f2d1c6cb90371a5d40e65a390391ed544366578fe29d5b29845814fe597ba009468f4af59ace270c4e38af49f8732bc7e18fbf1fca3ab27e1cfc31d55442e3ed9054a2132c947a24d039a0635ba7c8cb2d1f213b6e5628edaa20f045c11e89ca9fc73f8c72551059846392a881cbed1f873f8c79e4dab910e16b45784adf910e2bc2854cb251c8f0d1473950e996b63bba622c9551f5d390e4bb8e429c8b2d8c0fb8dfc9e8b0d1475c4f43958a345a7a0c1d31cc1302e3c98c0a95170c3c66e4d79830632f263fcb411f3933ae18c8d9c99bb2a145408cdc99ff28fc4438cfe994f221c65350cf980238ea653c4a10b5a329c6354ae59e4e16447958aa315c92c2e16189ca9fbf32046798ae31fbe060c5f050d78c1a29847148bf90922439486b8e08a1173cec7df901c9c972bdc7258f3d183e3efa879c6bf1ed938c637a8b891aed3ff67fe8c2698433ff46104dc198463ec269ec63b075231bc69e8f2f1ab236145758fb1189a32bc60e4cc3995e30727ddcfbb13263cea574cae91986370457c8e311b82))) (q (q (ReplayFast.packedGroup 6 0x3ccc0dc84351b85447e5d3894d1b8610d47994ca996c62ea40fb8ca89e4730144ea89c3138227c45508a9b0c760ea465b8bb5051636a45928eb91cea25d485e8ec8981728246054cc18ebe4092879d10d1c9a356431d83a918de2bac8799140a257443469e912b221a39346ac8fcd0c760ea46378cc118e63c8a83fd07f0a9d3b367668cf7223d349e5308a811a4d44ae7268d591aba3f746598b0f0b023efc89f912b14de2b3c5688cef198a250462d877520ba445c5878581225633147268d59227e3efc6ae8fdd196629bc62d877520ba2b3c5688cef12822a8454e8e011c8229bc7df8b0f0b02331462d877520ba2b3c6ac8d5d20f22b445f58c4d13e22a7454d8bc1204e44f47d88fe1224235ea89ecfbf161e16046628c5b0eea41747ee8cb319de083c871913d1862355427790109c8334846cb8f37183d38067df905d12821b7c5878e01147e29145808a491ffe41347df905d1c82143c8024e41a25e002c5408a3f0c760ea47208a091a861d942228a911c9a29fc541834d18122ffc5628e6313b638843c9900e9c833d748928b5f1df23902700cd211b2e3cdc60f51179706445c690512199a212446c54fb181d64012808cf37183d403e4e28cc8a22f365c57acf37183d44ae8958e4d1ab244fc31d83a915d62bd45878d591f0a2f5c6ae8fd512821b7c53f8a81150628fc6378ba51412150488b8e2113b6403c5d28a7f15062a445c1912f2022002c7518acb1cd212fc686500f9a4228b463f8bb120662df48088ac51d462e3c7e58ea920460d34313900e95eb3ed453083a918de3f2c3068e291366070c6328ce920e23aa2674ca7f15062e3c5658ea297871d9c5e15023950a2a045418c5919ee408c60a8a7719d144ae8958a6f161e16046628c5b0eea3ffc7df905d159e39346ac8d5d1fba32cc5688cef12822fac62689f1153a2a6c4e08a3f148a2c04524913f15ea3efc62d877520ba1b7c89b8f37183d2bd657a8fb114c23efc5878581198a316c3ba905d164235646ae8fdd20f232cc677820f15022e0c89090e3204e30c45a1913d1a5e3cdc60f4fb19a42365c79b8c1e978329845409120a27b2f14476913d1fc211145e0512b9c9a356489f863b15d62c3c2c08e4d1ab235747ea8fbf1f763f746598a8514fe2a0454183a922563efc7dd8b211c9a35646ae8fd51282083c36f8fb1189a2c3c2c08fdd19662a1454083a918de2e9450489d51ce62ed45d691171c4238045048e4d1ab22c3c2c08a8515020ea471088ab0f2628b46648d21170644c48928dfb069a2f1467b8ed69bf72e0c5878581150a2a0451f82cd224a0d3461f8ecd19ee104c6fd853d1e66446c5a18c31186644d47c38d9ca2632e9451f8b5f1df23902700c8ab0f2628b46648d21170644bc7d78255001630fc2098e0113aa2c84587858122622d0c6198d0c9c03319c7008bc51dad38067008c9f0a7a20fc79991431f8944ae7da8a61225634844ee81591b262dbc5628a8f1d46070c2a98b030e8a345a6c9ce4d1ab23fb45a38a61164235747ea827d041e3ec46268b0f0b022a041d48c6f1a4e195c6338d931b52435c5e282311c3e3ccc5d389ab18623f2c3068f992045435e86b8fca9f3338a469d825493bb281c5a38b4d164225041078fb1189a279c59489c3137e37ac715911b145a429c63f8bc5174e3ccc4ee8bb1186221e45be8d9d1f3233dc74381a9167e0f8c7e282b51b0144ae637912b1f95364e3b38d92a25729843068171225638a27daca491f69450e5a5911aa22f2e94587858d1a422e0c897800b1af544be5408ca5224a44ba76bcd551bd62e9c5a18c311866367288dcdeb11c238aa791c58118ba400a793cad1159e33bc6ae8f271966320a879d10d1c9a356431d83a918de31cc2c09015198244fc69e8aeb13820ea46378c730b02331462d8ef11fa243cc4e083a918de31cc2c08cc518b63bc47268f2322360ea46378c730b02331462d8fd1075231bc6398581178a331462d8ed6a23727547a28da918de31cc2c08cc518b63f445b1901f09423f2a791c9c1075231bc6398581198a316c7788fd11c9a35646ae8c671e46446c1d48c6f18e616046628bc5222d446e88d8cc518b63f445c291431af5446e69084af22361e7c43286331e4e36a45928b052035446e6378c730b02331488b4f23938231bc6398581198a316c7788d591aba3c8c5e2879f10ca18cc6d4911b164a27545048a23141a28445948b371662378413e88df0bc633f47e98d49163e3c9c6e78e21037e1a043c18f491dd9446e5c4815513aa31bc6ac8d5d1c9e446c7e98f271e5a35646ae8fd3164a27545048a0d14222b9c65d8b551bc2178c6a48b1f1b9e06fc4808f9f18a53c8e6378c73138216046628c5b1de205544e18b890b5a3d7435d8c3f08263402879cc2114c238c27cec38121e63e727e7ccbb15cd3d165928f44994f32547094ed7994e3b5a6bbcb631c15445e62d8ca71dad3e7e6648ac91f3d446e63991471a4233fc7e54fcd8c760ea4637914115d629c45398d871ffa405463985809ffb3ff44e48c26a2833e8462d8cc518e61602660cd3d1982298431d83a918de31cc2c08b21138244347268d59227e357480a91411f9a29841d48c6f18e616044e08a6f14e229cc57b8ffd198a2c0462d8c891062446c6904fcd95d635cc7d88cc5189a316c7788a3b0ee6) (ReplayFast.packedGroup 6 0x30d46048bbc95a7381c569907e9b7f005483f4e77802239da680cfb31dee1b12731ca1f1dd942ee31d83a918de3f2c5758a7114e641ce7fe8b00a1d33a343188e909ccf00545fc8c09186a062473350f3964227648794ce5996606246724fc798122ef600a907e99532c9c5d08ea4a22f0c7c28d8c9a9e0b2e0c782507f8ee6389a7a3c17916fa449a774ccaf1fc5432627990c91e3e01825bac1550f3e31aa58fcb83224a302489c4ba9975239346ac8fcd163e18ec1d48c6f1f952c7e5d4863b075231bc63985811a7a2bdc6628c5b19122c7c7268d5915d62b3c6778e4d1ab22bac54d89c10c760ea46378c730b0240546108d3d13b244fc5048b75138239346ac863b075231bc6398581202a30845048aeb1aba32cc6418cc518b629cc5388ffd16022fac6268d3d13b244fc33886d712ea01847748ed71b523d1c6ac8aeb14e618ec1d48c6f18e6160480a8a711ffa2c044438ebd17d631344e08c211a7a276483f902709e63c7c5978b35222e1d7c4fb89f31e4e32a45d581791779445e4438b8916c635645f58c4d153e2a6c31d8c930b5a2b7c65486bb069a32947938e9717ee33dc3e89117186230cc3278d9d1dde2db450b8fc69e8f34848078cb518fe2cd46188eb902f22ed4279835d15be319c6298c3f0a422e847a34b75a17a34fc6158d211e4e319c5c28b74963f2bdc2c08cc518b6322480189c10b0240546108b2113b244dc33889751d720d747654f459e8a36a273bc9d9164a39dc58f85e321d238fa5bac79f18313d1e5608f46a0ff221c5c48d1d0fa233d2733c0291ccd34766528d1d14a600a478b4f059a86002c4d68ca51a3a294c0148f049daf27640088b251d7141ae504810920d53f1e5c98e1aa17b10fc85e4cb5941221146e8c43f1ed52fee65791029753392c6268caf183943ce2798b1e9cdb30247364e23995e440a718c4a100c60f745c48e310b5a304c543834d18b2388c56d85929857275c11f8c2aa257287c7424c55804a415a822c43f2089385670d8c551c2944365c18a529a7b34f4886912b21e628fc5408a4514922c3c580858117522a6c5508cc518b61dd47ff8bfb1c9a2ea45c48a0914de2c3c2c08d59198a316c3ba8acf1aba3f7483c8cb315a233bc4a086df13e22a8454e8a9b1f7e29fc541913f0c760ea46e88b89141235646ae8fdd196633bc36f8fbf1502255489386bb187e30142488cb50f3e381a65acfe1196a282467786df0d023f1c5628dcf13b6153a65acac5196a153c66489db0f2624046de4dd1a04e2b146e88fe11dae348460f8f37108a10fc85f8f6b13b62d2483f906116ea0b548394bfba09a2984562854f04b630fc69a50f3a2562e248794dd18fb63f1c82a90049daf2e24890d1211af537ee6fd8e3a9f8f1d7c8024ba99c9a356483c8a81175244fc31d8aeb1f8e2e2476b8b0f075237444ea8e4d1ab235747ea86df150231bc5fd8c67181642ec6644dd19a4227547268d591aba3f5436f8fdd19662a045418c6f1ba212bc7f68e6318ce302c6808cc89ba328246ac8d5d1faa1b7c71091470f261e0c5a48dd119923f145028d6d183640a276bcbd71c9a2a0454183a918de3b5c4ed8dbf0c0e3b7c5048d591aba3f544a08b0f150231bc8938bfb069a348467b8c7f20662a2c7e54edf98ce0acc76f8cc89b7f0ea47268d591aba283c5098fd51dae276c2a087470dbe2a045418c6f1b7e3c8c633913d1dbe33227e3cfb5171234d43e08fc69dbf428416785531dbe33a46994f23961e2a045fd8e631e46348276bc541141239346ac8d5d1faa1b7c5408a8318de348c710830d1fda398c6338c0b1a02332289ec87d1b71340685082cf0aa630ec76f856d1a0210e46994d019c6604947e54d339f963aa42d38d329cc72554893879f187e329424887d11f9631ac53d8e0e9e4712bc7f050bb958a42ec8144bfb988a30244d68d091f9537ee6828f62a1e743cc31d83a918de31cc8958d3d1bf629cc5388581202a3ff458086f50ee62fea6fdd0f3221a39346ac8a6f0c760ea46378c730b0240546628c5b1f9a2704895913f1a7a30846fd910d1c9a356431d83a918de43cc7e68c730b0240544e08c2113aa29cc5388ffd16022a8454e8a9b225634f444385ad15e21aec1a68c09194a30145ff89ad0fa23c8c36f8d43088a1d9465b89c5176a33247398c0b164a398c6334f2394e629c47268d59202a3ff458088870b5a2bc465287d1181226b461f8413069a2ffc35d8c0513aa28244e18aa1153a18ec1d48c6f1e46350c22287651a0227544e189c113e22a8454d8e4d1ab218ec1d4913d1e4e39146d48b251d722ed465b4d0192ea27146648793181636f4633830d1a021e7c7934f2394e629c47fe8b01110e16b4578834d17fe1aec4ea8a0913e22a8454e863b07523c8c8138ed71ab2221c2d68af1194a1f444ea89c3138227c431d83a90ce225d48848da919523c9c75d9117181226b45f58c4d1866343276bce2118162e8c5e08cc89bf7348480789c1184227545048a7314e23ff45808beb189a27c431d83a9110e16b457886bb187e329416787d11e46409c6fd86d712ea3ba48848c7f1b5230c45b1864f1add37ee60590a1199144c614c9024a01f10fc8124e6399ea36a2808c6df217a322457b513d8ebe3aea5e0c5d1138939065628e01882a36c288bcb6302421dc488f8e0b02c6)) (q (ReplayFast.packedGroup 6 0x417483a86df1a7a275c5fd8b0f0b023efc6628c5b0eea42fc79b8c1ea27f3efc89f8f37183d44fe4f189e50db142ce2f890b299eb2fec5878581198942fe28790bea0eb2fec6c78fdd196641d45758d591c9a32bc882514197f6363c7ee8b0f0b02291451f8b011f7e292469e914119ea39346ac913f15d629bc5678ad1196633bc66286df18b61dd47ff905d209a42f47268d59161e16045758cc518b61dd431d83a91b1e3f7483c8cb3159e2b446778ff50dbe2a6c5378fbf1a7e3cdc60f50bd9a42307c85e8f369a7f28245c289d91a7e30ac7f0901918312ea621c8e329dcf3b9c5ee8be10faa1cec6fd4ee795222a1453f8b9f0bea3b9a67accaf2209311e62385929dcf3b9c7c54c45970a31144aa8ca50fa233d28a0cbfb1b1e3f745878581148a28fc5808fbf149245047268d5915d629bc5678ad1196633bc66286df18b61dd47ff8ba9209945066578c1d189a392a5d4d13720092fee31d83a918de2fec5688ba915d645046398581198a316c803901513d63bc46a38c211c623f44590913f195e34f44ec8a13141a3c1473a8bfb15a22ea4575863b075231bc6398581198a27ac80a8c5b1de216b48038d471842089c2298e671c4d39d663384f31e3e39d44ae86fb143a3b2a782cc931a79351e504900717f62b445d48aeb13d618ec1d48c6f228231cc2c09015198a316c778913f195e393469e89d91426279c5078d4707ba018c7828d211c563f4459090c90b1a446c6338e2120d63b0c4558cc9207224643ff8e2d174e369c72e4f05a00e2fec5688ba915d627ac31d83a918de45046398581202a331462d8ef1227e32bc7268d3d13b235747278f2d0faa3c145c18c671a3608fc00586a7135a329458c8a53179a3b7c8258fd10942221c6b78c6b16c62f147a2504b89e62764590904b1d723f3c18583d11bad3e765a08f9ca00f2ea431d83a918de2fec5688aeb18e616044f390069847308c7554ba99ab239346578fe29fcf10247f350c9964216348644bfb97f62ea47268fcd1ab12ea65d48a6b14da2fec6c38ffd195e440a628cc6b18a2381a761cbb7022e3b0c6644bfb9a7a324c5d4863b075231bc639858117f639346ac9015138245246108a6f15d6331462d8a6d14d63ff45808d751a22264c7d98d3d19262ea431d83a918de2fec7268d5914de2bac5098a0d13b22c8477b863b075231bc5d48a6d14d631cc2c090151ffa2c044e091491842089c2d6907f002a070c604911518693bde63384f31dee1b1437d8a1d1d153ece84584a10dea3ecc37a8a0d1422393473b8da910ca35a43e88d3b20fd3ece6338fb3164e407a7d9c4f3144a288c7268d591aba393c4ec8c6f207a3bdc3628f2d1f662b9c0ef8c9b20fe33246b58c169a0705c466d8b851a0545265048ba917f618ec1d48c6f18e616046ba8d11132640548a44d01914212bc6e7514994da29ac7fe8b010c760ea46378c730b0229bc7268d5915d6331462d913f13de34f48a48d3d192618ec1d48c6f18e616045378e4d1ab22bac6628c5b14da29ac7fe8b0113b233fc8458b211a0229b45358ffd16d62c028a4cd21229216b45128a231c9a35646ae8e4f13b226fc6378b21168e16348648c670956432c7968ae71936446c8358e21199222ac81c85211586345c5d3910703e545268458e2b87ba12842d6888715be0d344e58bb71926284c5078e4d13b231bc7618cc9022e319c11f84f31f66257478f8b27203d3b0e084879320d636e47618670a2372d1c0308f1b223645247154d0198ce08fc2798d009f4f05c47d34c2398463cf2793cb211ce52fee6578e4b183a3132864c9d921912ea65d48fcd1ab239344e68c291b0e2fec7fe4dd58436375285dca0718fd2ea631d83a918de31cc2c08ba9202a42ec7938ce50dea2e246098c09002a41fa62ad06116923dc46d08c549dbf261c4598ea6a00f2bdc62e8c8895772aec6d84bbd88c631847054ce58c760ea46378c730b022ea480a89c11842282489f8caf1a7a339436f8bbd1a7a324c31d83a918de31cc2c08ba9202a3c9c85d913f195e33940aa8b890b5a2bc465287d119ea401a5decc6718562bdc6628dbf98b6322288bcc3118993c9e31d83a918de2ea489f8caf1a7a33946398581198a316c801909318ce3c9c80a90bb1282445c2c48ceb1812005483f511f8ab62e6c70951179a42365c8124f278c760ea46378c730b0240544e086df18422bdc6628c5b200644dc6444ba99ab239346578fe29b8f28240848dc699cb33947e68d591c9a27346148bfb1dd33ff46c34bf397e630d27d3c2270b5a2e0c7d34ce58c760ea46378fcb19ca3ba47268d590c760ea46378c730b02405485d8ba91e4e356457586f520fe2fe42488d8a9e4f3ba47268d5915d62bdc31d83a918de31cc2c08cc518b632246ae8e4f1e5a2b9c5678ba9202a42ec672913f1a7a3c9c88b8ba91dd239346ac863b075231bc6398581202a42ec67286f520fe070c5fe8ce6a22f3484898911720b621146ac8aeb0c761dcc09e86f51ab20ea483f86b1002a2ffc58c8bc1199214bc0568dd3223e2f146354bc195422a745e04ce59dd239346ac863b075231bc6398581202a42ec89f8d3d1752339431d83a918de3f2a672caf7198a316c6449003044e33941138b831b7e30246094ce59a42365c17090f318ce35646ae8e4f15d62b3c6778ce50b5a) (ReplayFast.packedGroup 6 0x2e6c7098b7107ea2b1455d8e18a27329847a68aa115362d4c3c69101158a153a5c9cf77142e2ab462b8cbf153e2a6c5398a71172634f462b8aad1eee285c89c85ff0d761c744d98cdf1e562a7c54e8a6f0ee625fc6e28c131d8a089c5be8ab5156e39547028d1297272d74621885105da2e4a58fcf8f140328047395139953e2a6c74b8bf717272e4c62f510b834644027bbcc5715de34f251ccf6306d63d5a763c159214d3b1611385ad1869371637a907e98672a8454d8a610f312ab662b8cbf153e2a6c5398a71155a162469e8c5719be3cac161871b1bfe104c5fc907e955b3a7c5ae8e530aa6214462f88e3155a1c6c20a8e389393315c65f900a9e9b40ec5688acf19de32ca6e0cb871af535165618e3a9b1f3bf46558c9518bd30866c48c20a0a341448274c83994232042c84c479706311c7b14d6393ca278c3b89113165e2c848178d629fc732bc7f14c539aba337c69e8aa518a540ee6ae903b1a7a320c66f4d119f723ffa6bac9931f731dd462d8fb91aea34426aecd5d1ab239346c78d451b81426e84d8d3c938f271c4e1897713923d32760cc81197f293465f8d3c9dd731bc7758ec09ff727346148ee89dd73bac6c48c21141231bc28781211ff63bac6c48c21164244dc4ea89751d7231bc36f91291a7a3f8c6578c670d5a2bba7fdc9771ff606747f18e4b18e634846578c4d0b02319c6198771132a37141f785b31d7a3b147638dc31a9221f424e8a3922163dda6e2d1131aaa2cbc81786531a923714268905498672e0c6188c33048644e477c8c0922593bae6378eeb1d8331cc2c08af71912331462d4eeb977236246108a0918de143c0908eeb18de31cc7608d8918422c84287913700c23c6c8898c6f18e616047258b1f18993b066908fe29dd73fec0ce8fe31c9631cc6908c4d0b022c7c5a18771132a3bac1f785b31d7a3b047638dc31a922bb44a190550aa23dea775cd5522262cbc6fa86531dd63a0c37c80f69d0735246e280491d0642fc82a83b913fa154423881cf146e3dda58fcc311866090c58f4db3858612ac89281891b653ede7db8fa4a28330746398d209beb1dc46fa4cf999f23ca45fdcaa3189134f631d83a91a7a2fec7df914119ea44fc7ed8fbb0c1a2e243e08d389fb744fc4f88fdb1faa236c3a38a3f1ab635147268d591426283c7df8c6f20ea290c7688fbf227e41d45218a3f1ab6351463790f114c2195c6938b6f201943c66338a3f1ab635147268a11141a27c47ed8fd504fa43c46d48d5911b62bf47f6850b21262f5c3a38a13141e2f6c66488fd180629e2768c60d1da22a0432b852117e6389a768cc6721262bf45eb8fed17b6332409285d11da21ac40f990db1c513b465228ed117fe271257ec3e511da2bf2601c125219b2fe4866507593e23f6c7ea8747147e356c6a28e4d1426283c5408a8318de2e0c83a8c670c1a05c4601909300162f5c7868bdb0b261744664513f98de3f2a671c06319c533d667a9141227e2fec67a9141150234d43e08c09002a3ab289fcb891a29401614c900496b3287c5ac4d7989963f9468f8acd1af1277668f8b5517ba3f942048e90a04f3d8c3b28e3899eb33d45378aeb1ab239346578c1d189a392a83cc1df10fa376a53cca611c5133a65c18ce90d4e35ea83acb83224a2fbc6014cf599ea316c3ba8bfb1f7e41748a08cf518b61dd45fd8d8f1f7e2c3c69e907514f232bc7268d5920f22bac8138c5b0eea3efc5878fdd13ba3482813d0271fba34845c1913f1f6244847f0513fa12644fc7258c4d1f7e19141078b0f0b02438c6189133165e40bc60f87711e6d29e67258c1d189927765409125181226b45c186571a1a111469c4fdd9282365c79b8c1e9ae720c457a500d94fe2a04541900c99b724841568e929f6b20c4848508d96fa4232806c521158a403461a4b098c1a05c471481c317fa2c22766cecd03e52c6e5a08b1aa2832fec69e863b075245047da8cdb1ae62c3c2c08cc518b63f447da89d713e23f6c7ea86df1fba32cc51f8d5b1a8a39346ac8fbf150a2a0450489dd170644bc0058d7a9ae7275c4f88fdb1faa1b7c51f8d5b1a8a39346b98fbf150231bc504906b199229e45218d011fc2049467d8a3f1ab6351472689d713e23f6c7ea86df20d633246b98a091a023f840928a4503ee3d440fb8b631712275c8358cc9024a2aac51f850b1c0e15b424886db1e22369c6308e9b17ee383472282f314ee255464a8f7f18be14447174f518b4e1744707856d1e26369c4e24cfb9b523fd45eb8d23047e319c3cf895515e233ec70749c59ea2271253cca3f1ab6351472689d713e23f6c7ea86df20d633246b98a8118de29e45c289d713e23f6c7ea84271fba32cc51f8d5b1a8a39345128a23142628345408c6f1fea36a45b18c4518ce13cc11f84b11f5628147734a7997ae348c450823f1fc229e46334cdb875231bc7e549dd9486163471089dd0a822f5a66ecb850b46337467b834319b529e65c2912712aa302465289ad0fa229e466d5141a28229bc5758d591c9a392c6618c4ca28333d462d877522822fec5228a3f16023efc5878a491a7a41d47ff86df209a275c89f90bd220a32bc72690091ab22bac83c8a9b13ae420c69150099a42282c80485411c41420e5c28d8f114208fc7f09083204d42f65fd8cf518b61dd45228a3f160229247ff904d1f7e))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c6d884151e552bd65298adf170641747698d9715e940463c68e1ca13f40ec7a689411a7a315c2c8909f1e52404462d8cc11da612bc5048acf19662b4482c8f71167a3c0c4308f6f1c0204045f08bdd1ff23d0c6c64cc197063c0c4d690c0a13f282481d909f2022316c62b8d3d19663d344a08ad1159e38046608c571a7a38045c18f03135a218468687651c7133067698c5517163c0c105886119822a7454d84811c6933066ca8cc11b1a3ef65628d16998308fc7a686df13ae373a781cc571a7a380465f8a7314e230245298f02a13f404462d8c57197e29cc538909f0ada12446528b5d19a216b456f8cc11f7229bc7de4cc1a1823b4a84fca9d153638ca7dec58d087e3ef285cd0b90921404662b8d3d197e164454e8a9b14e629c44e489c7184e2c046c38e012022427c80188871caa32942b68cc11e5242a4703501194e627244e38a71184e361c7a68c57197e29bc8084cc198ae32fc5378cc0a13f315c65f8a6f0a1e409289cc2391ec52ef65c68a9f15362d8c5de911e98872a7c54d8b27164a384c6434ffd9e9a315c2c88b9b1732321c6258b25037e39ca560cb99158230f2619cd1114e629c44bb904d1b0d344e5688acf115a261482b50a993aa31cc7a6879f03ee36548548c86955b28244ea8f4d0dbe373a648cc571a7a3244700ccdf049e3caa648cc571a7a324462d8a731392271c5388c271602089c66f8f2b0fbe30d461f8c09059e00543b98daf151a3802648d03b198a16046488c571a7a32cc65f859115a22b3c5398a71155a3c0c05c8d13158a30cc7fe8f2918861b2c89c9060988734f462b8d1314c229c465f8a73155a3c0c05c8ac51866310c1768e9f136632445778a171722059c5814ffda0763ee45388c57197e29cc5568f030172344c5628c33176a29845508a9b0a9e2c047fe8e9f0aa626cc662858118e632cc7a6827d15a22b3c84f8ac51a7a337c7bb8d16a13f418489c8c87213e2c8c82e87c118f144e65da8c9118ae34f42c880790292312c89c8d949a2740ec7dc8a7114e62ab45808ffd18ae32fc74f870f198a16046398c6f19222f1469e8cb31e9a236c2c88ad1159e29bc6c68d1315c22e5462b8a7114e62ab465f8e9f0db62a7454d8e32972b3ca45ca852f1bda41842ad86330cca321c82e8c7708fe3ec44148de6972b40ec7dc8c57198a16046ca8c7314e629c465f8aad1d3e1c3c6898ae11b1a2c047fe85530d4e310c6488d3d1966337c7a68ad1159e29bc1f28b9507ca31bc5e28f4d11b62b445678e191d1e2f745f087591b6a35d47dc83e51e9a236c3a38a6f026e1d646368fb11ba936d66da8de4972b41847bb8b95026641747ee8ed3170e409a6f6cfb90a5e2f147a688db15a22b3c5378e191d1e2f745f087591bda37947d8847f20ba21946434db588fe321a689c09d1781375660f8f3b1e6e058c0568dd518ed2e5669e8cdf1eee0bb462b8591190e2e546898c4b15822e646da4aad998a1604556903b12ee276469e8c570b2243347948b29198a16046398c911966337c7a6827d15a22b3c8958d3d19be315c7bb8f2b082a38e45fa82cea25741848958dc51da6321c8808c571a7a337c5518f2aa203312c5a9835d22023cac3c6897f1b2a05246d94aad955a36327bbcc571eed433681d8977198a16046398c9119663d348668a61149e34ec2b68d8aa19b363486686cb1fea321a866c97713b22ca454e8a9b22563b4c8668e33151a15b42488c3b19a23cc2895cad1159e41845a4912b03062f847f2512b940e2d347a6894115a22b3c6a78f6d17c2043c8958bdc9eef0fd479550cd953a2a6c8668a4e9923315c65f8aa1153629cc5388c911eee33142c08d8d14c22b142a7825b17f2293c7714f779a7a315c2c88f771e5229cc5388c5b1392271c6138b01044e2b4a7bbcc571a7a2bbc6488d3d19be315c5508a9b1e5610547bb8a61158a153c3948c651c753dde6488c571a7a337c79584151eee36145398a711b1a3cbc2c08c87198a316c4e489c7184e2c045ad8d990e362e4c1618db1151a37fa5add03b14e6316c4e489c714e2309c6c38b25037e2c046c48b5b19663d3413e874718ae32fc4f88ad1159e29bc28c8cd319ae1e741278ec5044e2bdc5ee8c3f181232245f082cf002a17c461c8ae108b202b409b8db71baa3c746764d13a0763ee40d18a1d18ae32cc7a6827d084e32fc5688acf14e629c45ad847f0a323fdc1e78cd30f1a2764591906112ee361c74f8ffd0d7641745c690aa992340ec7bb8c571a7a32cc66f8f4d1b0a2b445678aef1e5628746488bcd0e360fd46899060992334f462b8cdf1e5610546488bf5059e38e2648cc57197e29cc5388e9f0aa638e2689cb531f1e442c4d78d1297eb30fc7624dff8b121dcc6ff8bf51b5d2e4e62b8cbf14e629c416788611dc632445c94d13990e319a569ca9d15362b4a72acb891eb137165928011213d38667a68ad1159e22b474790569577424c633509f96aa20e484f4b938b120b0c6ff4f779eee2e4c556cc571a7a337c795824f158a315c69e8cdf1e562ab462b8d3d19be3cac1678c3f0fbe089c61a4aad882a36c2527ce29149e2c0a55acd81156a37c27bbd03b1726315c69e8cdf1eee3cac5568cb3197e2b445678a9f153629cc5388e9f16022d74781855309ee3ff442880b91392317c62d8bb5198a16046ca913920c2) (q (ReplayFast.packedGroup 6 0xea47268cc903be43946ac8c8119e632cc83b8747084e274c4e889cf1716345479d8a35228a3fa436587cd1b712c0e57190c7221631246254d25a00a316c57c908b199a30f44e48c8114c22b147a68ae303a2345c1678bf90c1a38a261ed00518b62be48458cc50b022c440f550e59392401462d8af9211633142c081eb1c9a3564659907701aa2c5c1d48c6f152a2a5c8728f3b17121f0461e8a611a4a2c0c63386b1002a2ffc58c8c091bfa31ac72a8b6305e629ec53b8bcd1b523ccc717817d1992086c6e68b10987b2be48728f3b171234526e6c8d103be3732872ca351392401462d8af9211633346408cf3198a32cc83b8941199e45145a38fe921ca2f845108d4f17ca060c5618ae3171607445cb8c3c946b2be48028c5b211633346408cb32182002c6d38c3b1a762c5c1d48c6f198a16040f590ad18ce2e0c4e48b111c9a33cc83b834f0e8e274c4e8860d13fe38a46648a8d03be345c71d8d07179a07445e78be115c636dc1e88a31146a2f624e4caf913ca3cdc60f4f4da00a316c659907715f2422c8638aa9154a442c6248c4aa2172d4c8854db99b523ccc87b821b15e636e44738be0a1872e2c32b883f19b1422e4f290c3211542167e28cc515d64212608cbdf149630445208f4ca10312447078e0908ee10e47354f4d91163d327eecbdf1496304452084af1e9b3ce48264d5395f22934805503b95f229348054f699e762be26aece1d18922d4c625508b9e6e307a87acac521e9389e5258a470386389c3068e5aa0a70f9482950c795522a948634c7d98fa2c4a641ccf3219e2f945108be11466099c71c4a3390c230ec638856d146634c2867cb97158630f2872c26721ca11dc54690cf1c1d419e537906719053ee65378c829f633ee47d84e6d94de39b27ffcfb91ffd35d66ba908a98d331a46ae504794de411a82ecfb920b931d6537863b18ea3da47944d9194de36427d1cfa3207529d65378a749cb329bc72c4f379f723cda734ca6f1cd139ae5378e6aa17329bc7544e5b94de396a79ccd751e713a865378ea0994329bc6504f3b9aea3cea659ccb320752bae5378aea962f29bc58b4a9b94de130254ecaf9149a3e92802caf9149a3e92588ca6f162e0ea46378b111e5d315e81d8cb320ee316c6c5509f95f229347d24d8b95f229347d2514595f229345ef81591da645126b9cfb917be35cc57c4a6f9b1629ba87fc9af21fd29be6ae8fb914de427c5748c5717be2be45549005213e2a7454d90b91f7229bc84f8ae91aa62be47a68fdd20ba2e2468a50b9a172418a802cc691f62401482e90631a6a32940058ce69aa73ee484f8bdf18ae29bc5748af9153a2a6c5308d5304b630fc69a905d1f6242048214d8b9aba3ee4537909f17be315c57c8aa906d6362c41b851714de427c5748d3b187638a47138a8d084a36c26c5c00b0ada362c6348fb1200a41748318b891a8542e685c8e3299233cac629509f98ae32fc84f8581198a316c5378f4d192227246108a73138e29c46138d87189e30cc690900f21962b3c8018a0b13aa2c0436f8beb189a2a8454d8dcf228e2cd45a08e7318622ed44d38179196e096c61f8adea28f324484f8581198a316c4e48c21189e30cc6908a6f18ae32fc8078a73138e29c46138d8713aa451c7a64acf93aa2d1c8a350cb9922427c2c08cc518b627246108c4f186634845058a6f18ae32fc8078a73138e29c46138d8713aa3d34865903b18ae32cc5678a6f213e16046628c5b192227246108cbf189e30cc690900f15a23d344a08a0b18aa29cc4e38a71184e2c042d68adf194a1f441a68bff17d6313463f8c310c9e221c6c38aad1b0a2f04570863318d5432e8018b47219530ce62b8cbf213e16046628c5b1866400c648909f0b02331462d89c9184229cc4e38a71184e361c7a686df18ae32fc537913719122bda619ca73213e16046628c5b1392271c5388c27160216b456f8ca500164302570cae102120acc6cc4ae195c2319c11f8f2e978308f45e0509fa0763ee4648909f186638044ec8a731a2229c44e18d671602308462b8c731a7a32cc7a6859115a22b3c7fa8c87153e418481e903b1f722b445678c571a7a32cc54f906118e63d347008c91213e30cc7fa8c87184231bc107859114de35841d088650b2e3ca482e8c771f622c848a14d61a0763ee45398d1114e2324484f8c331386359c58084ab15a22b3c6598a9f20c231cc7a68e0113b230844e48c5b18de19145378d6118ae34f47008c91213e30cc1ae8aee9ac339cc5938b2f166a2c8482e8c1f17123cdc6b08c57197e34726b0c7d11c162e9c327894d1aa231dc3958d60a07b36542799093207a417459c8b27166a2e244438d131d02312c5d08af51885344e81d8c5719663d341a78591178a07dc7948d1320222bba6b0c7711ac12a7e7dc8c5718e63d347008c91213e30cc7fa8c8713b229cc6888a711386359c5808c211a7a32fc54f8a9b17163ff46608fb9171627647a68a9f1536424c81e905d164e221c0998af51c2533066ca855b198220fc2ad84ab17162a7c54d8b63177a447c52b8f5b10a1330682e8b211ce62ed462f8d1d10a13d6e6528f5a95eb21442318ca518c2382c52b8ade9c033ee462b8a731a2229c4648909f1866270c6b38b010b5a30844e48c5b1a7a3d344a08a6f1c022bd462b8d8d158a34f47008cdf187e) (ReplayFast.packedGroup 6 0x33348778cb315522fb464890849cf30d0473c4e6f96fa40d24fac2cf1a2e38e456182671cd535665e6852103a22fb46a08c5b1b15417686f8c5b1b15437e58b83a91992437a5f6cc5720ca2be45f68a4d03be41746ac80d520ca27d48498e6f153a32cc83290791b4a0f447e28aea953b2a745eb8c5b15d63b4c87290b50a8e08c470749f59f762be26accd591c9a07ac2c08d8b198a316a82ed05d212627d46df8d731da5417682e8af893eb41940ef89c917be278c4fa89f313f232641034c93a0ca2c5c1d48c6f15f242b4860800b17fa334461d8da710de27fc649858103d639346338cc903be4374649858103d639346ac8b17075231bc8568c6720ca43040058da713fe33240ef8c3b1a762e0c4e48af904ce341c71c8a8d179a07447148ba31b4a2bac50789e914263e8c7dd913d2096394466f8d3d20823cb4727513d8e8e44f410350dd9cd62b0c86e8d171b522f345238c5b196641dc06a8e6f1e7536968328aa9154a33348948c8115c6442c6248c4a9927291c6628c5a948f2be4526900aa1bb20b486e8e08a0cb2a5c58b83a918de3cbc0f58581198a316c8324c0b9816332254bca97158a324c5234ff593923fd413e88d11b4a278410380d51dde12746ec4eef84fa43fc4688da514222efc77781a69a832c5c1d48c6f18ce3502872cb17075236a486f4cf1881233c2634caa918d12a5e5748a971526439462d8ac513a230345c48d0915d2439462d8ac513a230347998e0305e6151c1838b1318f60ec48514e039712380c6599069190233348779089210934267698d091a0e002c35390b91e1210e46498cb69e672e240e882d51a2e433c2a98a33217142266669089196641dc58b8a93198a16040f58e4d1ab23ccc823801f04fa2aa45838f2b18a5411e823850b03ee363c1058a251446383c70484770872415a648c78d192141a65c48e0320d2274c85a82f30a8e0c1c63e90a293a72e244e950a38a8e0c1c7074c0d93a2439462d8ae9181a2b145c18c071a0e1a9c4d68bfd19a2428c85c8eff10de420421c90dd1c6643ac2258e3c981b3b4c857cbdf15f23ce479d858d209d42d658b83a918de3334662858103d6319c6408ae3218e2d247268d59196641dc1a78f33003e42d48578af2a16b32cc83b834f162e0ea46378ccd190233146798ae30b022f840f581831c9a319c6ac90c7216942be01290ae93a3439462d8aa913a2439462d8ac5196641dc1a78ae9162e0ea46378b89181a410c6668fe9190233147ee8cf30b02333c0f58d0902e2435463389ad059e366c7b48d16a087439462d8c0d158a32cc83b80d50dbe2ba45ef8a971526426c84e90ef209e410c2578ed31a12002c7848c3b1a2e40a45e681d11fb242142fd8f1910be276c60549d1982231a66348fe921393da65e681d115c617ec6a58bd917a635747b48d509abb17ec5548aa51ab9439657c8a4d2015274e0e882d51905301e5c181711a85291e5308a4b148e2a5c549885f180e096c3068a74a0fb2be44f18a9d183e3cdc83e8c5a9ed3090c3dc8bae982330447b44fb197be2be47d8905ca1172d247b64e5592aa3952802c9d720d63f624e4c9c9162e0ea48028c5b15f2422c662858103d639344e98cc921ca27447ee8fe9024a451454a8a970b4e38bc44f8c65214127468028c5b1da62c5c1d4900518b633142c081eb1c9a274c66491452182002c61d90a093a7451479c90e5209e401462d8af9198a16040f58b17075231bc5ef89d30566319c5628c0d1e76428c2c68cce93a745144e48f3921ca413c57c900518b6422c65990770e8e274c4e88bdf158a273c445858d1fd23b4c5c190d51a0e05c42488e6b1bf610e45e78e33179236da4e7d14515f2401462d908b199a2b144e48f3921ca413c6408cf3196641dc3a386df13a627444e78f3b171236f45058ed31a0e05c46848be11bf61a9c5fe8bcf217221bc6db8bc90eb22ea47f44c0d971230328a2cf3921ca413c8028c5b198a16040f58e4d196641dc36f89cf162e0ea46378f2f228a41ac6645145a00a316c57c908b198a16040f58b17075231bc79789c91e72439482791451fd2421c11f8c8518cd421e8028c5b1e7243948278a09196641dc36f89d1139e36f28a2d00518b62be48458ccd198a16040f58b17075231bc79789c91e7243948278c81196641dc21389d3139e2f7c7ee830d228a421c7698be502e217445618dfa9abb2d146ae50e5a00a316c57c908b199a33142c081eb190233cc6599077162e0ea463790e51606319c32b90c315c62fc45f08af316a22c448028c5b15f2422c6668c8119e62fc45f08af3162e0ea46378cc50b0207ac5818c6721862b8c01290ad1da52c465888bc5200a316c57c8cc50b0207ac7268d59196641dc1a78b1707521e7c1d084b51e7636a47998b4b1afa37745e6872b19b22df46a84b119fd23a3c5884bf1962e0ea48028c5b15f2422c6668cc50b0207ac7268c8121ca31bc5818c6721862b8c32b8bc5139235646599077069e2fc48a2852119b12fc67f4879f074212d479d8da91e662d2c5f88b550c5a333c0c18ddca28b2be45c18b89228a3cea581cb03187a401462d8af92116333464090d913fe1744546889f18ca36c40e88f4d15c52c0e61e900518b62be48458ccd190232cc83b8aa9154a2c0c8028c5b15f2422c6668cc50b0207ac61e8d25162e))) (q (q (ReplayFast.packedGroup 6 0x2d865b08a8314fe3c527ffcc2120163ffc5f3ca3f149241345f34ca198922f8c6504c5d98ba402a7fdca41195e440c7fd4a2b945633bc6594d4594822b1421c8f8918763c5c68b8ab31a8932267d28af7191240965368a6b20e53ba67d28ee920492efe62d8f3f15f52eee62d8f3f15f53e6e65c83f51901445e88b8f3c9bef1f0487a49c799723b044e34b3b96522c8459d4ab5972e2e3416a8ab4954732e45518c809de3290465c8fa31f720ea46378ec11f6e3622774ca6d14d63ba24e3cfa5138d3d967548f651901415e5668cbd1965289638d84ab0fbe3b6c511cc1b1869419e8338a23144a415a7e2cac31a2d406e5208b7114c6294c74f4cdf99be406c5718fc51f71390e20a90b9158638da6e9c9e71ba534565c48d149fcf288c7f34e8196a6068c7404f9d940e3e72855cb892155360e6c18e4293d727ac7df8ef0965b2cb46fb49df93be3e6a7cbc9df1f2d3e465338f9094bf297c5dd4a1194222efa640ccdf19023caa754cc810b212b062698ac0a0470c3c8114a6f94de3aa2567c58d159d371e4eb8dc695172dfc5454fef97023fba58dca0716353c9e4ea8f269fbf3f7c65f509f946638e26c8c2d508ee15b47074bfb99422fec6c84cdf99be34f669e8a419482427c5748af91aa630448578c5b1da631a45c18c0702e21a9c4d6834317fa3bec4378f0b213e2ba457c8d5318b642bc7698c071bde002a785d0b904ce11dc76e8f0b0486145c8768f6707d6383a785d09f15d22be46a98c5b215e3b4c603800b1e1632945c18a41224e44b257ccaf918b6427c574909b18d23f747698c07001637bc4fa81d1179a2be462d903b1a82427c5748a97213631a47ee8ed3180e26b47808d9b0d4e3a745fb834302e241dc06a8f552172099c5f4826713ea074481d909f15d22be462d909b18d23f747698c07135a3bfc7808b1919a22ff40b88b8914fa341c5448c47084a090c7d48e7097d33b745f48b8920ca2aa454c8a9314ee145c82990e516c6317c70d816316da43f24fad09f15d22be462d909b18d23f747698c0719a227d281dd09f15d22be462d909b18d23f747698c070016329481d4af995f22934805503b8a42395283bccb320ee316c81d509ba13644a4666909f15d241f44f789c90dbe19c47d18ec8a137419484f9129199a426c8278ae9200a04942e88d571b4e292a5f4cbe900c626b41a18bfd1e02315c76e5129990233cc89489410dbe43e457c8a4d213e2ba48819065162e0ea463789d315c629ec64089d319e62e2484f8ae9155237bc5f28a2117c2099c23b806318d62d8c0fb8e0f1fe612441058c611e02357a635d09f152e43e48948c8113a62b8c6f78be515d231ac6038cf314422f841338da7218a30ec71c8bcd1ea62ba4031847712a63a746d686db169e383a7a9cf53152e320461d8cf31bde2f945108be104ce38ec5448e39179a369c84f8ae9218a018c23b8c6b180e3c3465289d315c644a406a90f9162e38cc105886f1e02322c6d68b4f15e21094828906513ae1b7c58b83a920d6332458e8c9d0812111c7fa50518b26414453b85811626372c0f54af195522bc4628824321c129ee0058c0714f62b345f08a4b024a2b546678d2120a207ac4eb8e4d1816319a56acb490306353a525d09f15d229ec5618b8f0ada2e245b38a4b1c1e38cc56a8bd915d22a5c5b382cf0aa6319461f8f4f1d4613342d8831d1e822bc25ecce3b106e0a7c3b28e5d0f72074c1928af11cca3e4435d4a7b8ada195454b8a7b1cd12d3e5e98b5120ca287c5a7834f15f229348818a97178a2f646ef80251666333c690905103d6275c570902c9bdf2a5c84f8b6118762d9c5c78ac31a8a1a2478a4c6b97fa21bc3538e9d152e42e453dc4771c1e38cc0fb8f52a13f427c5c48a971a2939c662b8e7114f618946f78c6a9f5343040058ca515e220dc4d68f010d4e292c7d48f9119a205c45488b8916ce2aa45b18d0316f229ec1798b9f1f0639c485c4c5795522b648708e60a13f427c62d8c5718d22f7c76990ad1a8243040058ca51b4e27fc86f9063199a32045c18cb320ee03547d88171161a425c81a8ae3179a17ec5524b0d98ae427c62d8c6917be3b4c8568d412182002c6528da713fe437c8318ccd190233446599077069e35445868ccd190233cc6a590c71ab92c3657181d113e92a968328aa9154a2c3468c5063a0fa2f7c8318b83213a3eec659907720ca424c06a89c916ee081c5e6891310fa39bc7ab8d51175639e25efcbdf15f2324e0ac8f3a9f773eec57c4c579966315c8328aa9192615b469d8c3b21a22f3429081d11b16316c6a0908520ca324c2b68d3b187643442908bcd03a2362c62d8d4118ae2aa45528c81213a2b8c8858c4918954216666908522163cac6294c939b16316c64990a520ba356462b8427128241944e48af913ea3b4c61f8bf91cde35448688c6521de33142c081eb190233cc50389f5187e39bc6a88b1b20ca2c5c1d48c6f0aa621846328f0118e2389c32b8c6703be2fb4662858103d639346408a97140e27d45fc8c3f20ca2c5c1d4826715e642346a88b1b004a2b8c5c58c831eae1b2c28b8da91c52276c87b4beda1722f845f68cf317c2281c6a88b1b03062b8c5c58b970f9a367c6f94bed83062b8c5c590cea1df389c666865721de2fb45c58f57175641f479d9093040e244c43e8e7897db) (ReplayFast.packedGroup 6 0x3bae5cf882d1f2535fe5a981a31f29339e65c8ec119ce002c3538ca514a635fa520ca411dd53ede5208fb69ac729046b14fe394823f8a69eccf91a79450652091409dbf290476f4fc394823f0a661ca41198540c652090309b1b29046c64f299e5234f27f5cfeb1a7931ce5208c729d4f29047534f1794823c5a729ca411ca5312e6258d3c96bb29045ae4d959482365274fca411d3d32be5208cae962b290458a4daf989a392a54dcacb1f25388e7118b83148234f454d8e231b5e32e465f83a918de31cc2c08cc518b63aa47608adf1e52343467f888b201627ba67fca41197233fc7608cbf075231bc6398581198a316c79f8afa93df3e9c6104d0d9a7a2904686800b194a32e47548adf1e5233fc54d8daf1d8232fc1d48c6f18e616046628c5b1e7e32cc2658a531eea347c57d89ef1b5e25dc4e18ef11f462c840478b4b1bd63b241f74d0d9c462a6c0b88d4295bf290465c8ec115be388c54d81711a1a002c7878ca519a236bc1ee8cbf075231bc65c8cb31e5e16b45298f5d19d62944876847719de2b2c21c8f8b173a2e7c6408b9115662be45438c4695bf32bc60e8c4d188133fe5208e23153633fc6d74a9b948232fc1d48c6f1c4636bc65c8ec118e616046628c5b170616b454d8ca518262b7c8018a411972388c5d98cbf075231bc6398581198a316c760900b1dd52a6e00590c11c453a967c88ea49a5f32e438d8c809bbb20e46ee4e23948232e47608cbf075231bc7119141189a3102755c4ab1869445e88b8eaa9c47388c4f78d2f153632cc8538e2313de132c6598d2f1a3e36bc4bb89c31de23e8c56a8ec90279429e65e8063214d2a6e5be8a9b148232cc6bc8cbf075231bc6398581163630c4626902a953736bc4bb89c31de23e8c764813ca14f429c1a68cf7197236bc2d689ef12ee270c7788fa319022a6c764813c953729042658cb31a3e35e46d78cbf075231bc639858116362b5465e902b189a30c41c68a9aa14f36bc65c8a53049e320254dc903175d34be7118daf1eea2e2c529834d18b216b41ee8cb31a5e2a245618ce319dd34be6d78f751716294c61f82cf197238dc20a8c809d3b1e345744e41a19e33ba711ca411b5e28f451d8cb9197e0ea46378fe31c9639647978c4d187645047118e411901388e5208daf147628f465c8e59194a32fc1d48c6f1d823f8c6398581198a316c4bb89c319663bc47d184cb1c461e9c78d85ad1eea3a7456f8d1f18ce400c5a483d1164234bc54d4e23948236bc65c8cbf075231bc63985811c9631347608fe31e5e28ec51e8e591876388c58d8c31063232946628c5b16fa2b7c60990031ffe16348534daf948232fc1d48c6f1b5e42648a08c4d1c954266659909919de12fc65f83a918de27347978f61001630ec6954c2d96d230b284cc9cd1972320465f83a918de3cbc1278b83159642648918f62a133426400551238eca0dac8918e369eeb32e44598c80a1332b1465c8c3b1c6e10546404d0584ce3df46828e36985b1a9c6168ff194c6299c752508f9d9e306c71b4af99e121b026d7ccbf075231bc4e68f2f197236bc61f82cf15f2319c74e8e4119012fe65208cb91d8232fc1d48c6f18e616046628c5b200536be6d78cbf075231bc4e68f2f17f20b3c57c8c671d3a39026d7ccb919012fe652089cd197e0ea46378af918ce3a747378a071e5e32e47608c730b02331462d8cb317f236bc65a9055211e3b3c59e8b8b171235e47b8813d0f4e3af478d8e4b189a30c48018d631911423e65c8c80a0ab290465c8cbf075231bc6398581198a316c760843f191136be32b8a611b5e145c61a4cb5948232fc1d48c6f18e616046628c5b1ffd3a7665c818919012be665c905b14822be465c8e9d1d8232fc1d48c6f18e616046628c5b191210fc50389cd1e5e392c65a82e11a92415472682b3199242841678c3f1e7e1e9c78d813d1d7a31347378c8118623b3c6b18b8915f5416e1278c80996b290421f8cbf075231bc63985811966132c65a905b1c460b3c61f908e985314c46774e23996635e45628f9b1a2d3a765208cbf075231bc6398581198a316c7ff4e978532416a57cca41197e0ea463789cd1e5e29845dc8c730b0232e46598ec109962b1457c82cf0aa630ec61f8bf91dc63a5c74c8c051d3a35fc8478e231852273457c82cf17f2154c74c8c05197e0ea46378f2f158a29847f88cbf075231bc4e68f2f2132142c57c85531d2e2ee45518b909fe3217c7f88a5e985330a452f885f0a9e12647ba5099948234f465c8cb3139a2ee457c8c3b059e2fe47608ee30aa63a5c74c8c05099635fc65f83a918de31cc2c08c3f211e388c6778bdd0ada3cbc5628a611d521b042a78bb514be216c71a8bc521323cd43658c4b1a3e35e45a98a1b0f1a44c470e509995462e42898cf950db9388e69e8cbf075231bc7978ac514c232e475490571c46290465f83a918de3cbc5628a611c9a32e46398581198a316c6598ec1191e44c46a78ef5013630a4664909914be1d64651854e9c473ca421c8f890d822e745cf8b90985329847f84af995f227365208cb91d8227346148e2320e52be665c8cbf075231bc7978ac51c7610546404ee3948229b45358ee297f72f8c5fd4f659eca34f25f1cd3d17c63d92574cd3d19722a8c7548c4a997f32e47d18fb89e573cfc57d510393c63222826ca412281)) (q (ReplayFast.packedGroup 6 0x35347e18b2310062d1c6cb883121cd32c66588a0521e939067cd8b8d1c81342e75b8ef1138e27b47d18ebb1c46342c88b82e121e63dd288bcef1138e27b47d18ebb19723e6c65f83a918de31cc2c08cc51d822c6c6cb91171c822eea7bacf7517f13ade65c8f9b1de2271c4f68fa31d763b0465f83a918de31cc2c08cc518b63cfc7248ffb1b062e2c75b8b8b19723b047fd8e4d1f3627b46598e230996120450f848117163e6c8674a1f99de2f7450f8c2f1be21ae461d8e3e9d6f319c75b90cf178a0b547958d97206e3ed275bcb8b19723b047fd8e4d13da3ad46598e23099633bc5ee8a1f185e33c47eb4d0b908a281c4eb823f087e41146858f6e99e332e47608ffb1c9a32fc1d48c6f18e616046628c5b1c462f1416a86cb1e5636a45918cf09faf3e6c65c8df10d7230ec71c892d1901271e65f83a918de31cc2c08cc518b6271a73dce231cf628745744e7b9c8a0b8477a84cb197232cc68f8ea91e52388c73d8fd70f4e3c6c5a48cb913da3adc7608cbf075231bc6398581198a316c79f8e491de228845158ce715862eb45e88f79154627b476b8e2295473fec6c18c671a5e345c1678c3f1caa2bec418819d16460a846f44bd197a22a8c6738a2b108a0b847928d49027a3af45a48cb91d523ca44f68eb11d5e281c5a68e231de232046258b2b16a6334c4bb89d906ba35947ca8bcd144620c489b8b3b1f2e24842778aed0072370c3768c8d00de12c2511cac3197e0ea463787df1446319c7e18c231849334e65c8ea918962d4c6408ac3197e0ea46378c730b02331462d8ec11c4627347268c67049e345c1678553187e3bac6d489af19a62c8c72a8f2a9faf415c65e8fd713ba2f1c7468dc9178e3f8c65f83a918de39346338da9074232d2746ccb91d8232fc1d48c6f1ff639346d48e8d13da388c74e8d7f15d13a366338d2f074238fc61d856d1c1139ee4f68ef11f463aea65acd2f1c7e30ec2b68e089c7f099c71c4a118ba24232511c4ab1446345a669ceb31d6a334c2678a111c7d2ad65618cb91902093c20a8e369c8b27b45038ef11f4639144228eba9eeb3dd455a86b9194a42ac65a4cb1996230be65f83a91966388c2658b3f17362e5c6d48bdd081230ba658cb8b090237c435c8ca5196a195c7ac4ab599722ad464049ed93da3e6c65849ed997232fc1d48c6f18e616046628c5b138e123c5038ec11c463bc47d18e45108a3ba44f68e7b165227647465117997e0ea46378c730b0232e47608b8d1702445a87accb3219e345c5198cee996332c465c8cbf075231bc6398581198a316c4e3848f140e2d347548ec11c463bc47d190f5168e365c7748c41191227b473f8e7b1cfa3b2459489d9164231344ef90f3183a30c45be8a531d1232bc6528b3f18ce1ae47468a2d1c8a056473150f5997232fc1d48c6f18e616046628c5b138e281c5a68cb31d82388c7788fa3099643d44eb8cf90202211482b8ee91cf62f745948a1f021e3bb267cccf919723aa46b78b371e52123c5038f6b1c8a2cf48744e639be212047944e8d940e2d347118fa30202043c7318e8ca1d30b5465990e905aa099c84f50e9a19e33ba67cccb91d8232fc1d48c6f18e616046628c5b1e7e2bea87accb91d5235bc59b8f29197e0ea46378c730b0233142478a071d8243d44228f6b1c8a2cf45dd8e4185aa32cc67c8e40a1eb32e465f83a918de31cc2c08cc518b63b047d28c89203a308437a90f51a292cde65f83a918de31cc2c08cc518b6271c2478a071966388c7788fa3191e3a5c7b88f6f13da2cdc08090e89adf32c42478cb9197e0ea46378c730b02331462d8ea919663b046b78cb120aa32e42a6848f140e2f2c02788451c8a32046598c29157e2b0c6774d6f9e52323c74b8c41191240746268a3b147a30c45c48a53194a408472c4e459966132c68f8d792115415665c8cbf075231bc6398581198a316c4e38ea91d82388c7788fa313ae415421f84af12ee310473f901d1e5231346188b8914a6221c3278ca50fa239146b78b75195a2c9c78f4cb1891e32cc58d8f9d1af232c45618cef1f8e30a2658ccb91d52123c7ce8f2919662c6c6bc90bb197e0ea46378c730b02331462d8ec11f8e2e2c6408abf20aa40746588ab4985332e47608cbf075231bc6398581198a3aa47948cf9177532c66588a52957f32e47608cbf075231bc6398581198a3aa47948c5b17762ad435c8ca5187638dc55f8d351ffd3f1e24790bb197232cc58d8d79197e0ea46378c730b02331462d8ec11b2e16347d28c8918422e2c52982271f8d2ad616a8cb3156a30a46984cf985aa3e6c65c8a331c7224b46404e0d97163b3a596cb871ef9329e74d8bf7194d372671184f3099632cc673905717ba2d4450f8e9d1b922ba25bcc3231a2d339e5158ac315d2388c0d18b531d3a28747ca848f15aa1b7465c8c81145636bc6738b79145d339e65c8cbf075231bc6398581198a316c7608b3d16962d14795824f19ce313461884c914cf3d5c611cc3f059e093c20a8e369aff28746bf4daf997e0ea463791411b5d28be70e8a2f1bbd2de665c8ea90bf63ca400f844707a22f145618ec1197e0ea45bc8c23195e39346d4882d1dd61b6c65c8ea90bf63ca45e28e0896f32d9c5618b8916f239347f14b79971e32fc1d48da91a9a2e7c4168eeb16c63e2c7c6816b16f2299c59680451c19) (ReplayFast.packedGroup 6 0x2c3c2c0800b135a30ec8508cc90eb204dc7808cdb18613c067808d9b16f636726a7cdfb19aa0ea46378d4f22822e0c7608cb915c63a3c5f28ac31bf633541d48c6f1a9e450478a8b6119e62b345f08c1d195e39347be8b0f0b0229245228a81150635ec00586a7135a3c347508d9b1e0218340b88d9d0b2630c45e785d112420ab48588e9296c32e3c5248a4516c2002c8698adc9e2b3b046fd8cd5075231bc6a7914119e632e45718e8f17ca2b345f08ac3183a32bc7268f7d069e2c3c2c08f151af62dc47c58b3d16f636a461889211bb93e2e5c78a7f15062e7c2fa8f8b1f1a3b9477e8cab12b238526eecb551bb93c565418ec119722b8c7478be5158629fc5c7800b1e2a30ec3538dfb183a32bc7268cd507522aac55383971f263f145cf8bcd1b5243fc7ef4d4f9d8232e45718e8f17ca3b045718b491efa32e44a08cf3159a353c5f04cc79692282c7b84dfb989a392a7efcc49189541b65a8906c9efb3df47ef8cd5075231bc6fd9141149229146638ea10d4e43027becec11bf630746578fdf19aa0ea4637914115c63df45618cb915562a045538f2f1a1e319c7408c49189533a65c18d7a998f3df47608ae319e62b345f088ad1fd610e47ef8cd5075231bc6fd9141158632e41a78b0f0b022a045c190c1198e33a400586a7178a2984652912f1f263d5c66e8b3f179a28bc6184d0f970644946048d0e9bf731347254a2f968a28ba7becec117ca2b8c4c28feb14423f7c66a83a918de45046268e4a94433b046798be514422f8425f826714922aac5228b831efa37ec00586a7135a0d0c5fe8a8d1d423c04811886f161211dc8978edd21463e0a6ceca8515562a0411c8c151b3a02a47c04c95979a2f1470e4ca7965a2e1c4d68c711be127de4fb8f709edb2e340998df093ef27dc7b64e9b97ee3a6c6538c950932385a54dc5f51535425611c909495732ae455b89ca955f2abc6164d2393ae08fc6914d979b5e25046cb4b5d9702042c6f94a6d94da29ac5ae4ea394ba296475149e797aa279c5828f3705422bea7b0c4bf1ec130065c1912506d63d8a7e4cbd5196633545828447054236547e4901c964728ec51e8e58994332846404b05960a2c945918f849a5734ac6008e34997f32fc5fd8e8119bd42ee6d7894121752d065a081db1ba136be6d78c3b1a3e3e6c6598e391f8a099c6774daf9a3e002c6d78b871af536be74b8dae9a3f132c6598d1f1de23a5c6d78cb319de32e4640824f139b2e0c7be8bef1d9d308e5618c22a11f10548474ef199722b0c77889cd162a32043ef824f14cd2c5674b8b8316293bc6778905719ce32fc1d48c6f18ce34bc4e38fc5059e33446bd4ef19d2e2e0c6d749c79d2e36ba4f6c00b1af53a5e74b89ed138e3bc47d18ebb1dea2f746598e7b191e27b47118fa3144e39ec14c884501362f747228f9b1966323c51590170be22b0c5e28e951c8a28ac5cb8f9b179e38e44308c71171637c274ace9517a634c435c8c3b1a2d289e5138e9116ae2ba274bccb31cf6323c4f689c71de23e8c74b8eba97bb39147cd8cb31cf6323c4f689c71c463bc47d184cb178e18c43e28bdd144e3aec56190eb020217c474b82991ba6154c27b813d178a34c45e98dbb179e38da722ccb31cf6323c4f68a07169a271c7118ef11f46132c68f8e45169204f475e8ebf1d76211414c90b3137e2ca44ec8f1b1bd218c43e28a271ba617c43458f949bd339ec6598c8f0996347c4e38e4516920a6478d8e2313b22ca44df88451dea026c09e8ebf1d7a27b45038b4d1bd2405c2f8868b1f2942ce73d8ef1138e27b47d18ebb053232e46598c8f1c8a04f42658d1f1d8232fc1d48c6f18e616046628c5b1e7e39247118d83059642cc65c8ec11ff6393465f83a91cf632cc64789c71c8a3bd477889ed1f463aec4ee8da918de31cc2c08cc518b63cfc7248d8305960a6409e84cb1a3e388c5b190b70c621f145138dd319ce2e9a85bccb3138e39144f68e231f4642dc65c8ec11ff6393465f83a91cf632cc64789c71c8a3bd477889ed1f463aec4ee8da916c631bc6398581198a316c79f8e491b060b2c14c809b027a132c68f8ce7174e405a859cf2b033a023c8598dd320ae289c3e2903e9f2b2ba450e8b5306ba3e546b28eb90c1e2cbc6dd838708c235c47b990b29bd332cc7118fa3216d3c6e77a809b0f4e3c6c7118b21011e37a46e989fb0f8a378a85bd057207e289a5d3d0b318ce2f145d38d2f12aa2e2485b8e0a93bb0a6404d84cb1966347c6478e2308fe277441c901720ad39ee65c8ea91e5227b44e38cbf075231bc6398581198a32cc7608e231de23e8c75d8e7b1af239047598ab5193a2eec6cb90f305c12ad66598d791f36132c55a8cb31af23e6c5148cef1466099c71c4ab597ba2e5c5c58df10d7230ec55a4e7b9de2271c4f68fa31d76211465c8ea91e52281c65f83a918de31cc2c08cc51d8239ec7cd8eb71a1610fc7b782e11a9244dc5c590e9177d342e4f68d0b1f3632fc1d48c6f1fc639346338481171632c2759ccb9196635e4720884513da3acc75a89c71d8232fc1d48c6f18e616046628c5b1e7e39247548e231de23e8c7fd8d8317163cac72682cb1b2e20c40ce813d1b8628c465e8a271fae27b475a8cbf19e232727ebcfd715822e6c6258da9135e2c8c7f34c9d875231bc5e284810d961f346338c9d1b52)))) (q (q (ReplayFast.packedGroup 6 0x30247678b8918ee2f546b68fb91f92113463a8b7316e239bc6e08f13114a30d43c68b5318e636346438d450a16419c77c8bc51a563a6a77ccef91772377c5e98f07176e29546ec8b5f176a29843604fd18b02331462d8fa1163e3f4266accaf19aa316c7844d2b83de34aa63bcca717f632844528db1181230d47678b891cde37047898ef90f1a2d4c20a8bb9183a45046908ed3199e31bc6c68c5b18623c246ef8bd30e5638dc7838c770aa62edc52a861d1d3230146ec8b5f14be2ed4530885e9e130f447954db1994210544308db09e27329c5a48b45199e30c2536ca6d0b5a0f747898f09097e246456d8a5f188e2a1c544885e9cb728ec51e8e5a955f2ac45574d4f9a9e3cfa52ecb83114a449a6a7cd4f18b5296652c8a5d16ce30fc7728b6f224d296e5488a5b1cd9329e6268e4a9a9f353c6624dc1970639346508ecf139a1aec721cc3f059e390a665c7dd09ee37c46f9876919953b7e76f910c96d32e645b48dc1001632943538b871522261c3e08e6f194e3a943658b649f4f28f451d8b831f4e304c64b8e5a985b2e646164df5998a316a889c3f5194139361278ca0968306246504a01895636542c08cc518b6089c7d28c20961712ac5854ff79b2e3ba26b6ccdf196600946b64f57849e3d5a793cf27184132be7698b1b1aa12aee55d8cae964b36bc5928a011fed2c3e5878b40a04b27546d74aab961e2aaa663cb0f198d27de58789f6a08b4094822508b961e422a536cfbf14d9348e8128d2296372c3c58d4d459f7e351280dcfbf203535366a68e4c9dc73efc77151039f7e440a644cfbf19113ba67df8ee895ab2c3c56a4f2b9f7e3caa740ce811b5d3b1e5878ec694833efc5204b439b5e13bc5a1820f0c8a444c5978df49fd73fac7238fbf1ac541267df9048959f2b3c6d74edf9f7e3b7a7cecb0f1f39403e7df900ea26f409489b4c2ba04a30aa801cfbf20053c9e7938dae9f4b3efc7d24dc7a04a371a516cb0f145940be7f5902ea127424c6d74bc39c8e2f0a818cfbf2061424672390909ce739cc6d74f8f9f1e36ba6d4cda91c993e867df8fa09e5f3cbc6574d999b3232ba753cfbf1d4d3c5e7df8f169ca73efc7294cc9999239326edcc67195d3a7e7df8e9e9e7f3efc79f4e1d9f7e402a80ecfbf20393a167428dae95db3fac5764e21a04a388270fce471c3d335666a8e1c9aab391c6aa4deb9c8e37aa6efccd51bbd3b067608dda9bb33b046ec4a8b951627aa65cccb91426283472c4e578942221c72b4af795862bfa58fcdaf16a62c84356878d163d39367268caf9f7e32bc60e8c4d1e7a2bda545cfbf1f492aee6d78abb1e5d2f866b68be098bb3efc62e4c158ef6305272cc9d906ba1bea522cb971be529265c58ecf187e0b3c20a8e3899ab0d3c6d74cb9884e36ba760c0d51b5d2c3e4a08dae9fd719146d74e47841e36ba812c6df1b5d3aae2d68eaa94b7329400586bb172e3d8c11c8ea4981f3efc5c5883f181e3d6452d8e9f0d753e9e7d39024a24b32948924b4194162d024eacb2513aa391a5c2cb851af52aae7df8b49141627dc6444cc79f7e3b8c7ff900f198d389652c8a5b1c4932ce6d7894119e62b8c56a8be09a9f31cc2c04d6d959a2f927dfcfbf194a35b46a749e793ce32ca833d06719653efe6a7800b1f7e2e346bd8aab189a392a555caab1fd62c3c2c08ec11972250466a83a918de45047ce8c311f7e09545248a45151639627dfcaab1fd6095466a83a918de3efc51f8fef2282324c7b74a3f989a392a7f7c00b1a9e2e1c6bd4aab8016353c5558b871af52aae6a786b90d0615b412a8aab1fde28fc5668b97150a2e3454582d51b02428c6654a85947e353c5cb8b8f150a29fc5618f89105a3d2c5c58e64947f3fbc6a782550b723efc5878a3f1cd211dc6c88e0f0f9a2dec0318f671cba18348158d211e762c3c2c08e4b1e7231345f38dfb1861383e7f78e6908ee15b47074dfb8b1a42ea815cc1d189a40aa7f7ca49148a39627b7cd4f1d8232e44a08cf3161e160485d8a071f8230c47b78bb102023fbc5f04b7b9a9e19cc7f7513996f644e26a7cec11a9e3fac6fd8cd5075231bc5ac914119d2002c61d89ad0d4e30746578e4d1efa2b8c65c834f19e62c3c2c08a21159a2b0c7758be11e0236a46188b55168a24846fc8fc496b33b045718cb9128233cc5ac8ad517c12d667608dfb1efa2c3c2c08cb912822d647608acd17ca2b8c5a48dfb183a32bc7be8cb9128233541d48c6f1f7e41c47978a0720da27dc5e38f3716fa3b045718acd17ca2d446a78feb1efa32e41a78a8108ee408c1a683b11eae32547084f379e6e307a5accb1b186141c67608ae31efa32e44a08a0721162ec45be8d4f1fd62b147608acd17ca37ec60e8caf1c9a3df45718cb919aa0ea45428a81147e41c48368b59178e36a47708f5f1c66382471d847703ee3b32838cdfb183a32bc66a83a918de29245229071059e07cc8118a749dc32a14540856d092230ec7708e3b15ae30526a7cec11bf630746578f7d15c62c3c2c08cb9128233541d48c6f1f7e2a046a78f2f1ee237ec60e8caf19aa0ea46378d4f1e5e42846a78dfb183a32bc66a83a918de3cbc7b0800b187634b2850d0a121813dc68a08b4916363b1c5038c311e723cec7b88b7f095e2f9c53090faa1433b046798be11bf630746578e4d1efa2b8c65c8cd50752) (q (ReplayFast.packedGroup 6 0x2e0c5718bcd19023b3c652800b218136c65c38db11af52d966378bcd18e616045b29025180237d46378ddb165a2f946378b67170e3fc45488b9719963a8c5638acb1d4e39547068b85194a3b7c35c8df115752f967b28cf320be2f92812cbcd1eda409255dcabb2205332e35d8e0d19952cb66378b8715222cb44e6800b0d4e26b478b8ca518e230b48558d311e5e3b7c5e29093220530065c38a911802303c5cd8b2c96cb2d9469e8b67170e3fc45e68a911af6002c3538cd1194a38347ac8f1716d239aa5b2cbcd1eda40926f9cb231be62d9479488b31b624302794cb65142e39548604df395c6416c6f94ea99d523ca26f9cb8315c632047678ca5001643026d8ca171bb139560058ca51c1a3c5a5b2cb651eda22cc4c38c4918952d965b288b3130e39525b2cf39170e409460090c118de27046c48ddb1e5e002c35389ad194a31c470690ab1dbe2aec6c18b651b622e646988df3178a1da4760849d1a992d966248c4a9cab31246254c01a04a2e1c32b8f59194a002c8604df1973e2f140798df09cd72e647358ac71d45409663789c11b122e1c84a8f2f16ce3ce46398581209231745488c21204a2e1c84a8a911802001c8608b6700161a9c6528e0d1caa3c5c6988b990ab62d9475250259bb640946918d829bb33c5c0054edf98de31cc2c08edf1bb1303e5b38b870cae3d646078a6314b52e6e0058c2d194a383478b4df19be22e6c6d45025973e40948498da916c62bea7b6cf6d170e2a446528fad1c1a0dac7b18c2d1e2d3db600590c0985b2b246164b6397362d8c7b68ea509ed3b7e6628c5a9a6337c46988b97173242e42988f1696473e9c6378bb318e616045918b8302e23d8c0058edf194a2b8c82d910c96472c8c6528dab1482331462d4d95801643027d3cc6f18e6160462e8fa6a0072c8c6528daa948331bc5cf8c730b02317452090029dbf002c3538ca51dbd270663789c09b133624637cc6f173f36c41d44a9b973e2a6a665c6a7170e44e45968cca9683365c6445021a042396e64b8e5a9b63329c6d88b411b2a16046628c5b1846307469091131c9a3ef41678c3f1cde30c485d8ee3194e444c7268fbd059e30fc6d88b411b2a16046628c5b1846307469089770b5a36ac61a8a01159e4072771cee3182a403c6fb8dd8a11f143c6444b419682423c8898edb1d5639544f38cdf158a3ef416785531dc62fdc65088a514b23a7c5348fcb194e3b6c4f38b411942229461a86571d5639bc6118fb91da6316c5b68fff1912365c2878ccf1fd630c2769ced31ada32ba4f3cb411c1a328276dcc3f059e3b6a7e5cfcb13ce321c1458ce0a11f36c4726908f1b2a3e745958c3f059e3b6a7cecdb1211e36547268f9d1d5630fc1678eda9f3b329c6118f9d1da6316c66789c31f6e36c48478d951c9a31d47ff8e491b62423c6ca8e4d1cde30fc1678eda9c9330c47248b6d1b62423c6ca8c3f059e3b6a724cf3f1c92222c5a18d83226e32225a1c995168632227cecdb1211e36547268c751f3a3b1c62d8d511cde30fc1678eda9d8f36c48478d951d8e30fc1678eda9d8f36c48478d951c9a31d45b68eab1d8e2a2c7e08fb89db73b6c889508f994e31d46119113183a16046908f9d18622df4562908e9657195c61a88a519413fc681886a71af53a8e7518ff11d41308e6508e4d184530066688c3f18012db672a8dd8982b329c60e85811a4233146cb8c5b1911444e8898cdf194230545b68b2b13ca316c6118ed317ae30546508415187e0b3c71c4bd79cde32bc6b68fb917ae3e147698b491cde3544657899506820e048178aed165e1de470f49e5994e2cac65088a516da305420a8c1d1b6227944f18f3f1e5639246c18fa118463fdc6908d951c720b3c61f8c350cae3ffc4eb8a090a8238842878ee89f43329c5958fa11f723054650911319be30746c68dc1159a34844e69066984727345c1906718463b3a595cca71942229460a84152226337c60e8db11656316c6cc8b2b18b62db45fd89d906ba39ca6cccd991b1a38e41678c3f186a3aac52e8657151634848488cc69ce739cc5908dd8965730545fd8b2b194210548898db1198a16046ca8d8d143a276471c8cb9059e3ee461f8b4d14ba3b4a566cca71b1a36c46cc8c15194210548898c1d159a2b0c6598e371a420b3c61f8a5c969b337c5a68a071ada3a14087908a96db2db460ac24f19412db665084151c720b3c61f8d1597123b3a889d113194234541678c3f1c1934566508415222638e265fcc1d194d27064e18c730b01270e4f18cc518b5278e4f189c31dd13ede4f28cc518b536266c48fbf1f6d27964e089e49b6336c465f8ca1116634546d88cbf194222cc61f8e0c9a2b0b3c68a8c2320ce24b471c4d1591663832848cd6d1f71440e79f8e4912ee440c4f28d831dd203ac848508f9c9a423c6504df79ffe37dc68a4dd99e7e2bea4f2c9e51dd13b06760842f1bb1345668a8ffe97031a145ae8b810ce62db460a4db19b62337c8898a49194136c66538bfb194230745a9878d1b6228145628ac31f1e363483386ad0b0233147268c5b1b8227346904db19942093c6d84dc19692281c5ea8fa11f7235b44fb8ee89b632fec3c68b53194236c46048e6f1d9e37047898b8919aa31dc5fd8ca11b6230247678b8917aa35b47dc8fd117f6285c65084151c6e154c6028bb91b62) (ReplayFast.packedGroup 5 0x30c45b6913716863622847c521147227347534b43a11e2d0a5b6c02916da329400590c0a26f44dc6444ac9938232fc6908ac9139a312462549cd9706093c4e68f571c8628e27abc8a51ead2d2e5908b4a95930c8c7978ac917063fc45488b6714723a8c5ce8d0514dd28e65c186bb0d4e28e289cca91170644e45579094a24b44e412191250015449e5c1912696972d2c6f54d9592ee28f451d89c10b0233148a08d4f18b643046ca8fa70b5a1a9c1a18bfd194a3a846758dab1f5e05c41ee8ddb14a2398460f8f2f176a0d145368da915362bfa60fcc1f1e4e35d26f5c3d11bd534d669a87c1194a302464b87d1002a3892893c5ad12ee36ac8938afb1bb52b3e56790211b552b3e5678fa5184137ce6f989c120de32fc6908b9915c607444e08581198a316c5c58df3197e34846cb8edf0f8242ac6528c09192e1f4400a8e2495c72b8c82d89c10b02331462d8e53194a302464b87d1002a365c76f8b890f823892729d0ab1b2e3b7a516ca65145a076c6444a6590623222712ce2514ca394a6cbcd9719112e665cc8ae320b627042c08cc51be641bc81889c10b02331462d8df31e5e2c3c7378c3f059e3ef25ccd06f173131764e0858118ba30825ccc9c11be632fc690858117323ffc41f8ddb148a331462d4fff938232fc6908581198a316c7ff8b0f13ae04245088cc8973337cc0e889c10b0233145cc8c5b161d40c64e08cbf1a42316c7ff8b0f1cde1aec61f9031059e403c6e38cc90ba238e24ebc9d7208a3222522cfff047e275c8228c8897333cbc5c58b671cde1aec1a68ca519ee1ae45cc8ea70ef62e045224b99a0622e645648b5d1d462e3c85c4b0f938232fc69085811ffe30c45878c88948b291485c506fa0de38748248b8d200541264bb8df313821604824506f8ee641bc8008c09002a089c83f506f95c6089c640905b082a41ba70ec5ad147628f470e8dab0d763a8464b83dd1cae128461f82cf069a31644438ae319022ae455e8e369c3b37cc4e08581198a316c70e8f3f18412bee8498afa9e7f450479f8acf12ed38764e08581198a316c70e4e379c6e2a246718af6971b12845c688871b5632943e886b920f635dc7df89769aef36a40998d76a0f72e34319883f20f5412662e9049194e3084567cacf15f52e168558bef1709353e6378d4e9f7f31bc7df8daf18e616046628c5b1c96402c6268c21198627546334ca7994e31bc826514198de45046534da9973e36a2797cc6f1e5d27066378c7299932e7c6644ddb98de376a6c4cd891382360a618cc31194d39f66c489c11cf930ae6158c889be737cc7678df316462f345b28b871b62383465289ec9d9f))) (q (q (ReplayFast.packedGroup 4 0x406c6ed8b7314aa1e343568d45164a3b6485c8da917a618446ef8bc51d353a067978e811bb63aac60d8e3895573a046ed4d4f997e353c5558c5c9a9f353c65f4a07940e32fa5d2c9c10b0233146188c5b174a37cc79c8a6516960f446c483411aa933ce012818319e52e9676f8ba520b637da58dc9c10b022c6c6188cc516fa090c62d8b411a6a3b7a69bc2271382160458d8c3116fa05e469b8f5d08a6396a503cdf3140e2d245f18df315aa00946798f6497c727dc5f14ac5958a1aec61f82cf16f23ef471d8ab31d4d353e4bb89c10b022c6c6628c311a9e316c5674aab9be627042c08aab198a316a5f1cbe3142a39f251ec5ad095628f451d8a071be62f544e0858121162c6c5d88c3116fa3d1c35d834d18123a8467b8ed507ba0e345d78b0b1396397c56c878b1f0132fe65f9141142e2e0c6bd89cd1bb133ce5f08cf2997f270465f91411b2a353c5c18a3d1476449c35d8ca51d42002c0b88d42997f32fc6908ac91896423c4e08581198a316c6ed8a0918ba2a445c1913918622d145578d7a968b37cc5a2913915222e0c5b38f39170a28e476f8f9121260f446c483411786387c6548da89897312c4e68c4894132824615508f9706423c32b85211eb2329461f800b059e3d8c3b28e38a11f31748478f39138216046628c5b224a) (ReplayFast.packedGroup 2 0x3cbe7978a3d1555353e5038df3197e2d246a7844d19e63aa4640905b1d0231745d98415141627042c08ac5211a345476f8cc51862316c5164bb3997e37cc5a48a071a9e33cc2268ea91902416c7408bb3138216047978cc520613a0620a8e81082a1f7c4bb8a3b16a6285c7de8ac5144a154c0f98f57186a)) (q (ReplayFast.packedGroup 1 0xb3c61f8c350cae2e946ed4b1b940e353c58d8cbe940f281c6f98cbf16923cbc2268cf31d52320482d8e809e5f281c65f8df31e5e353c65f8a611a6d) (ReplayFast.packedGroup 0 0x37cc65f8b1b19e6320482d8d4f140e229420a8e39211a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10006040000010000040182011000000000040440000000040400800410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10006040000010000040182011000000000040440000000040400800410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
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
  exact peel_all [8,28,34,47,58,66,102,106,114,156,160,169,175,176,186,208,234,241,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b78,b80,b84,b87,b88,b93,b104,b117,b120,b121,b128]) rfl
