import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 35736342749209)) (leaf 57645927)) (.fork (leaf 792339658304644129070137147440) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4440525)) (leaf 452368769771)) (.fork (leaf 76425118900227) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 53332287348821)) (leaf 46843117578)) (.fork (leaf 117111747322053) (leaf 4456897))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 62129722695761)) (leaf 435857973953)) (.fork (leaf 61026049810471) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 46574649350)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4334095) (leaf 4325687))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 141303419248833)) (leaf 52232238784583)) (.fork (leaf 935920755438411884356153589818) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4440501)) (leaf 58383297)) (.fork (leaf 122609976598687) (leaf 4260119))) (.fork (.fork (leaf 136905372803241) (leaf 52228882915351)) (.fork (leaf 434515632827) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4522453)) (leaf 124808194449539)) (.fork (leaf 53205321) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 836910939368709853920291733522)) (leaf 1143928535577245169356555534414)) (.fork (leaf 112711552868493) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4563499)) (leaf 110512261111943)) (.fork (leaf 443643552467) (leaf 470624609051))) (.fork (.fork (leaf 47832447049751) (leaf 476799378221)) (.fork (leaf 80814775779332) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53328528744465)) (leaf 140202833862815)) (.fork (leaf 140203907735727) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 54352341) (leaf 53332287348761)) (leaf 4522465)) (.fork (leaf 4342047) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 443777786579)) (leaf 4571547)) (.fork (leaf 70927023825015) (leaf 26941055115281))) (.fork (.fork (leaf 4227361) (leaf 69825498701855)) (.fork (leaf 99517413531813) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 136904835670185)) (leaf 46732801122309)) (.fork (leaf 4276503) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4325665) (leaf 120406926254107)) (leaf 53332287332425)) (.fork (leaf 4473335) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 457335431929)) (leaf 121510330736837)) (.fork (leaf 57105189) (leaf 4522489))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 140204577906811)) (leaf 56351433)) (.fork (leaf 68727329169461) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 43435608825863)) (leaf 69827243532351)) (.fork (leaf 55528894341157) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4260113)) (leaf 44535523156043)) (.fork (leaf 4243835) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 812149115899509319876720754696)) (leaf 653)) (.fork (leaf 120406926319643) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 69827243728991) (leaf 4276563)) (.fork (leaf 1010224360840251973481320841240) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 438945358537)) (leaf 4309253)) (.fork (leaf 106115691372719) (leaf 4358465))) (.fork (.fork (.fork (leaf 58384681) (leaf 4358455)) (leaf 455590388467)) (.fork (leaf 4210975) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1049843277800703140339202981928)) (leaf 4473241)) (.fork (leaf 127007083520135) (leaf 4342033))) (.fork (.fork (leaf 4325685) (leaf 43488321625)) (.fork (leaf 1119166712108040132263515553860) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4424089)) (leaf 99509896388659)) (.fork (leaf 137997233119323) (leaf 44025258081))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 30239724199943)) (leaf 4325655)) (.fork (leaf 458812007165) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 693292363247137775041065943048)) (leaf 1049843277800734667185996464168)) (.fork (leaf 437334549187) (leaf 4456911))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 698225385127853240133640929290)) (.fork (leaf 4407703) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 66526963769429)) (leaf 4587977)) (.fork (leaf 58384665) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 42817151055) (leaf 99509896421429)) (leaf 91819355463811)) (.fork (leaf 53331750035473) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 70927023808609)) (leaf 4407719)) (.fork (leaf 53332689936415) (leaf 4424081))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4489665)) (leaf 1064700371882249584611865968782)) (.fork (leaf 455456154355) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 72019286745091)) (leaf 4555181)) (.fork (leaf 4473239) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1129071441495734758279226654792)) (leaf 4358451)) (.fork (leaf 130) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332287234073)) (leaf 48933703852103)) (.fork (leaf 99509359501333) (leaf 4440549))) (.fork (.fork (leaf 44535523156041) (leaf 48185458718)) (.fork (leaf 35737416605737) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 118209782145159)) (leaf 965653078595662189055595044870)) (.fork (leaf 4210971) (leaf 56711925))) (.fork (.fork (.fork (leaf 4227393) (leaf 135805726941411)) (leaf 4440493)) (.fork (leaf 99517816021045) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 56875785)) (leaf 141304224555201)) (.fork (leaf 58022805) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4506083) (leaf 15976151900248694787)) (.fork (leaf 72019286728707) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 141304224686305)) (leaf 4325749)) (.fork (leaf 64328477483107) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 476933612333) (leaf 106115288703129)) (leaf 72018749874179)) (.fork (leaf 48934106505241) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 58039191)) (leaf 42336097181701)) (.fork (leaf 95117218521101) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 467805692693)) (.fork (leaf 127008023044231) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 1143928535577249675704961974350)) (leaf 58384717)) (.fork (leaf 42334217707533) (leaf 4424141))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4374849)) (leaf 56138415)) (.fork (leaf 70927023611969) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 30239724216359)) (leaf 454248047345)) (.fork (leaf 35737416622125) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4571561) (leaf 54335955)) (.fork (leaf 1129071441495703231432567619656) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 625)) (leaf 1084509830362490931464203714614)) (.fork (leaf 575) (leaf 4227345))) (.fork (.fork (.fork (leaf 4456857) (leaf 732911281978543932467369508872)) (leaf 14844816416771)) (.fork (leaf 4506001) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4366867)) (leaf 134705544077493)) (.fork (leaf 4325697) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 55614063) (leaf 18144022437911)) (.fork (leaf 54303183) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 119311307448473)) (leaf 4260193)) (.fork (leaf 4489679) (leaf 4440517))) (.fork (.fork (.fork (leaf 51809779796) (leaf 66528305913909)) (leaf 123710025162911)) (.fork (leaf 4424129) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587987)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 1005271995260933923337441165334) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 136905641074869)) (.fork (leaf 4522421) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4538831)) (leaf 120407194820635)) (.fork (leaf 4276565) (leaf 39192829977))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4227381)) (leaf 41877512257)) (.fork (leaf 35738356211759) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 475054334761) (leaf 66524279119897)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4210951) (leaf 96210421866511))) (.fork (.fork (leaf 4374801) (leaf 4342113)) (.fork (leaf 53778831) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4243717)) (leaf 99509627953173)) (.fork (leaf 732911281978543932467369525284) (leaf 4235779))) (.fork (.fork (.fork (leaf 455724622579) (leaf 57629541)) (leaf 4358453)) (.fork (leaf 4538777) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 96211495673871)) (leaf 4588001)) (.fork (leaf 14844279480323) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4440523) (leaf 56924943)) (leaf 122606218076311)) (.fork (leaf 52883652708) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4227369)) (leaf 136905775440087)) (.fork (leaf 4276505) (leaf 53401953))) (.fork (.fork (.fork (leaf 435992208065) (leaf 119311441666201)) (leaf 470758843163)) (.fork (leaf 4424105) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53025075)) (leaf 66526426882133)) (.fork (leaf 4588017) (leaf 51272843340))) (.fork (.fork (leaf 136901614280873) (leaf 56859399)) (.fork (leaf 66526426767385) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 127007486189767)) (leaf 53332690001951)) (.fork (leaf 141304224751841) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 65427317907527)) (leaf 473980461859)) (.fork (leaf 4211023) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4407755)) (leaf 53330676293649)) (.fork (leaf 44535523123217) (leaf 136904298930389))) (.fork (.fork (leaf 49796268086) (leaf 141304358985919)) (.fork (leaf 4424161) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 141303419347177)) (leaf 4342049)) (.fork (leaf 464852542219) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 136904835899561)) (leaf 732911280207620468745741565960)) (.fork (leaf 37934560485379) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 140204310323383)) (leaf 30238650343447)) (.fork (leaf 52212482138) (leaf 120406925860891))) (.fork (.fork (leaf 4424177) (leaf 4473223)) (.fork (leaf 141304358985975) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 45099130993)) (leaf 54876693)) (.fork (leaf 51407077454) (leaf 4424073))) (.fork (.fork (.fork (leaf 4506097) (leaf 4309347)) (leaf 85218258313243)) (.fork (leaf 58399683) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 649)) (leaf 47833655336967)) (.fork (leaf 131403384741935) (leaf 58384765))) (.fork (.fork (.fork (leaf 58384741) (leaf 4473257)) (leaf 5218911)) (.fork (leaf 123709622493385) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 454113813233)) (leaf 127008023060679)) (.fork (leaf 136905641205941) (leaf 4571545))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 1188490447982663666200514658400)) (leaf 87421577486363)) (.fork (leaf 55530505150469) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 56302275)) (leaf 53942691)) (.fork (leaf 29138736029701) (leaf 53188935))) (.fork (.fork (leaf 135805190037703) (leaf 4325717)) (.fork (leaf 5014110) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4489713)) (leaf 66526426865737)) (.fork (leaf 113811198697607) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4325757) (leaf 437468783299)) (leaf 1084509830362490931463398277174)) (.fork (leaf 56908557) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 72018481422339)) (leaf 673482905652376172523805573128)) (.fork (leaf 53823291506) (leaf 4456929))) (.fork (.fork (leaf 109411004637315) (leaf 440690401997)) (.fork (leaf 55401045) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 2163392811492445440261135065858036871672676356)) (leaf 955748349207967563039883952259)) (.fork (leaf 58384725) (leaf 442032743119))) (.fork (.fork (.fork (leaf 55941783) (leaf 473711993635)) (leaf 4506085)) (.fork (leaf 871577492225609516479488393248) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 43433863536647)) (leaf 841863303177095435342177665044)) (.fork (leaf 4227405) (leaf 476665144109))) (.fork (.fork (leaf 130307497500845) (leaf 460288582399)) (.fork (leaf 645) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 70926621089889)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1252872095844639916863203786938) (leaf 55777923))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 18144022454287)) (leaf 4227333)) (.fork (leaf 931005867408065628105368862776) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 15971647750865510403)) (leaf 4522491)) (.fork (leaf 53008689) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4407779)) (leaf 119311441764553)) (.fork (leaf 35737953558581) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4358445)) (leaf 61026049810447)) (.fork (leaf 4522423) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4407727) (leaf 132507057823917)) (leaf 89620063739907)) (.fork (leaf 841863304062539150880236142612) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4473303)) (leaf 101717107974313)) (.fork (leaf 4432411) (leaf 69825364353055))) (.fork (.fork (leaf 96210421899303) (leaf 990414902064898750246649135120)) (.fork (leaf 68726792233005) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 66524279136309)) (leaf 35736342749201)) (.fork (leaf 1010214688548219814063071363096) (leaf 4276579))) (.fork (.fork (.fork (leaf 54696447) (leaf 455321920243)) (leaf 69827243728959)) (.fork (leaf 101716972740661) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 990414902064898750246649167888)) (leaf 4342043)) (.fork (leaf 4211071) (leaf 139104127590573))) (.fork (.fork (leaf 55220799) (leaf 55827081)) (.fork (leaf 940910596906454227163330347068) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4292973)) (leaf 53332555767885)) (.fork (leaf 127008828317795) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 657)) (leaf 4309293)) (.fork (leaf 85214231748619) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4211031)) (leaf 55056939)) (.fork (leaf 4276535) (leaf 5014111))) (.fork (.fork (leaf 123709622493337) (leaf 26941189365777)) (.fork (leaf 54494462076) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 76424849481731)) (leaf 95111849811981)) (.fork (leaf 1178595087991454503741959667804) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 54843921)) (leaf 871577492225609516479488393296)) (.fork (leaf 458543538941) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 577)) (leaf 629)) (.fork (leaf 56187573) (leaf 4391245))) (.fork (.fork (leaf 95111044505613) (leaf 1242968575382764907674482425974)) (.fork (leaf 56531679) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 92919001325703)) (leaf 639)) (.fork (leaf 4530727) (leaf 54483429))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 127005338427527)) (leaf 46440415236)) (.fork (leaf 101716973494325) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 69823216607263)) (leaf 99513654485013)) (.fork (leaf 58384693) (leaf 57252663))) (.fork (.fork (leaf 31339772813353) (leaf 117110136316053)) (.fork (leaf 53331750395977) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 87421577420827)) (leaf 87420906365063)) (.fork (leaf 100617059377319) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 55450203) (leaf 4489631)) (leaf 53582199)) (.fork (leaf 46734143692805) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 125908377215173)) (leaf 931005867666333555936184696888)) (.fork (leaf 25840603750407) (leaf 95119232573485))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 99513654550581)) (.fork (leaf 767577834835439090877182820374) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 127005338443943)) (leaf 45631544647683)) (.fork (leaf 95115071037453) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 109410601984131)) (leaf 1178595087991454503742496538716)) (.fork (leaf 473846227747) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4456841)) (leaf 4555235)) (.fork (leaf 141303956250817) (leaf 66527500509225))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 96217938927759)) (.fork (leaf 4506061) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 57072417)) (leaf 68725718556749)) (.fork (leaf 54663675) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 69827109511223)) (leaf 599)) (.fork (leaf 4260169) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 140204578889967)) (leaf 4260161)) (.fork (leaf 50601672770) (leaf 4243813))) (.fork (.fork (.fork (leaf 4571523) (leaf 112705378295877)) (leaf 35736342700049)) (.fork (leaf 4424149) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4538849)) (leaf 53331750412361)) (.fork (leaf 141304358985951) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 99517815234611)) (leaf 4456945)) (.fork (leaf 4497955) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 5021876)) (leaf 4399639)) (.fork (leaf 128106594902153) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 56122029) (leaf 132507191861423)) (.fork (leaf 822053845287203943693542785036) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 69827243663455)) (leaf 98416693764227)) (.fork (leaf 469013799703) (leaf 4440451))) (.fork (.fork (.fork (leaf 56679153) (leaf 58384705)) (leaf 53331750412365)) (.fork (leaf 53959077) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 34636696870927)) (leaf 436126442177)) (.fork (leaf 1143928535577249675705230868558) (leaf 4276531))) (.fork (.fork (leaf 4391269) (leaf 96218744414255)) (.fork (leaf 792339658304644129070137081888) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 822053844696854088489839919116)) (leaf 439079592649)) (.fork (leaf 4440475) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4587983) (leaf 70926889590881)) (leaf 54680061)) (.fork (leaf 57039645) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 53331750412305)) (leaf 56892171)) (.fork (leaf 4424133) (leaf 4587991))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 5021748)) (.fork (leaf 58186665) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 56154801)) (leaf 4391267)) (.fork (leaf 1119166711812874212685653246020) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 464584073995)) (leaf 70926889394241)) (.fork (leaf 100617059360903) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4571575)) (leaf 51944013910)) (.fork (leaf 4374789) (leaf 4456873))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 841863304062557166928214392852)) (leaf 673482905652448238364382052360)) (.fork (leaf 4243763) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4555237)) (leaf 693292364427837485998026178568)) (.fork (leaf 4587981) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4325659) (leaf 1105924)) (leaf 139104127393965)) (.fork (leaf 4555201) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1010224360840251973481320742936)) (leaf 111610833232003)) (.fork (leaf 464449839883) (leaf 84122371432583))) (.fork (.fork (leaf 53017886822) (leaf 172)) (.fork (leaf 139100905971885) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1138976170440675999679115264076)) (leaf 105015105675311)) (.fork (leaf 70927023349823) (leaf 58384695))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 110512261243017)) (leaf 25839664226311)) (.fork (leaf 59928820162629) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 58384737)) (leaf 461765157637)) (.fork (leaf 66527500738601) (leaf 734096635537178628))) (.fork (.fork (leaf 138003407790235) (leaf 85221614641283)) (.fork (leaf 4424165) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 461630923525)) (leaf 136904298930377)) (.fork (leaf 1049843277800734667185862017064) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 926053502972490749277473914966)) (leaf 1119161876109595754168954421316)) (.fork (leaf 101716973658265) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 118211393151111)) (leaf 250)) (.fork (leaf 68727597867061) (leaf 125906229502117))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 1010224360840251973481186525208)) (.fork (leaf 457066963705) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1163730740281207899548793618518)) (leaf 132507192058031)) (.fork (leaf 130303739125805) (leaf 4211015))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4465183)) (leaf 18144022437905)) (.fork (leaf 105015642808479) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4342041)) (leaf 58384685)) (.fork (leaf 4456839) (leaf 451160662759))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 55531042086981)) (leaf 35737416605713)) (.fork (leaf 635) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4440571)) (leaf 846815667870933741150711365654)) (.fork (leaf 457201197817) (leaf 470356140827))) (.fork (.fork (.fork (leaf 57285435) (leaf 4309321)) (leaf 136903762026697)) (.fork (leaf 4555177) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 141304358904033)) (leaf 55958169)) (.fork (leaf 136904298930329) (leaf 55417431))) (.fork (.fork (leaf 4588021) (leaf 127008828055651)) (.fork (leaf 4538839) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 55630449)) (leaf 52822711)) (.fork (leaf 4227437) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4563499) (leaf 118207768879239)) (leaf 4473301)) (.fork (leaf 583) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 46734412161093)) (leaf 123709622509769)) (.fork (leaf 4235779) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4538769) (leaf 136904835915977)) (.fork (leaf 52232775721031) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 128107668906181)) (leaf 4530727)) (.fork (leaf 48051224604) (leaf 55990941))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 871577492225609516479219892256)) (leaf 4407803)) (.fork (leaf 4432411) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 4268551)) (leaf 990414901474535384244131266576)) (.fork (leaf 631) (leaf 56335047))) (.fork (.fork (leaf 4325683) (leaf 66526963769417)) (.fork (leaf 62129453998121) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 57990033)) (leaf 98)) (.fork (leaf 623) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 125909316690019)) (leaf 136901614280857)) (.fork (leaf 16079734143533146123) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 69826975031351)) (leaf 866625127531766708720460546126)) (.fork (leaf 4407767) (leaf 64328208916533))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4506063)) (.fork (leaf 132507057627309) (leaf 4211039))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 767577834835439091427274276902)) (leaf 53332690018385)) (.fork (leaf 99509896388629) (leaf 133))) (.fork (.fork (.fork (leaf 56367819) (leaf 931005867666333557036501762104)) (leaf 125909315919971)) (.fork (leaf 55204413) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 46173003905)) (leaf 473443525411)) (.fork (leaf 4358441) (leaf 87421577519247))) (.fork (.fork (leaf 42682916941) (leaf 125907840344261)) (.fork (leaf 4407759) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 107212249784323)) (leaf 45501833335)) (.fork (leaf 44535388905489) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4588005) (leaf 4292941)) (leaf 970605442699177659059233914888)) (.fork (leaf 48856629288) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 48934106112023)) (leaf 445254361817)) (.fork (leaf 55761537) (leaf 58384657))) (.fork (.fork (leaf 66526426882073) (leaf 38655893521)) (.fork (leaf 615) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53331750395921)) (leaf 464315605771)) (.fork (leaf 140204578660475) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4407775) (leaf 138003542139035)) (leaf 767577834835439091427274276886)) (.fork (leaf 4260215) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 140202699514015)) (leaf 4596271)) (.fork (leaf 4506031) (leaf 4260121))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 681)) (.fork (leaf 29140078370853) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 131403384938543)) (leaf 4497955)) (.fork (leaf 4276601) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4588033)) (leaf 123709890928845)) (.fork (leaf 56482521) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 135804116164807)) (leaf 4276521)) (.fork (leaf 1079557465668652625655670014100) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4538779) (leaf 47832447000599)) (leaf 57269049)) (.fork (leaf 100615985488007) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 141303956299993)) (leaf 58006419)) (.fork (leaf 132506789404841) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 89619258433539)) (leaf 67626341195803)) (.fork (leaf 58384761) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 57219891)) (leaf 135804116164759)) (.fork (leaf 57613155) (leaf 4342085))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 57731139264581)) (.fork (leaf 141304358772929) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53286355050)) (leaf 40669405231)) (.fork (leaf 123709622509781) (leaf 4473289))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1158785629363652716749034913876)) (leaf 74225826193411)) (.fork (leaf 473577759523) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4522395)) (leaf 469282267927)) (.fork (leaf 124805644050563) (leaf 89619526868995))) (.fork (.fork (leaf 55531042021381) (leaf 4325657)) (.fork (leaf 54532587) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 469148033815)) (leaf 1138976170883411369896697167948)) (.fork (leaf 99515801968661) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 458677773053)) (leaf 4301323)) (.fork (leaf 105015105871919) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 124806046703747)) (leaf 64328209031237)) (.fork (leaf 128108608643271) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 67626206978075) (leaf 53002939)) (.fork (leaf 4227353) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 35738356146207)) (leaf 128104447402121)) (.fork (leaf 47834058006599) (leaf 53746059))) (.fork (.fork (.fork (leaf 470893077275) (leaf 47380054034)) (leaf 132506789159081)) (.fork (leaf 96218744217647) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 85221748859011)) (leaf 87421443301511)) (.fork (leaf 141304358969569) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 122) (leaf 58384767)) (leaf 113811198828687)) (.fork (leaf 80823433846787) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 42334217674757)) (leaf 4407783)) (.fork (leaf 57662313) (leaf 56498907))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 54499815)) (leaf 463241732871)) (.fork (leaf 4473315) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 106115557138605)) (leaf 926053502972486242928262037558)) (.fork (leaf 4243811) (leaf 4334095))) (.fork (.fork (leaf 118208171532423) (leaf 742796666782183246296282071052)) (.fork (leaf 96217938911367) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 67626072694811)) (leaf 56171187)) (.fork (leaf 444985893593) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 713101823203226734181224775704)) (leaf 31339772813337)) (.fork (leaf 30238247673863) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4342101)) (leaf 140200686117039)) (.fork (leaf 4473319) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 57056031) (leaf 827006209390692394298373619726)) (.fork (leaf 24740152582149) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 445120127705)) (leaf 4292939)) (.fork (leaf 44) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 585)) (leaf 55433817)) (.fork (leaf 665) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 643)) (leaf 95115071070253)) (.fork (leaf 4407711) (leaf 141304358985967))) (.fork (.fork (leaf 56548065) (leaf 44532435656717)) (.fork (leaf 4505993) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 57730333745221)) (leaf 464718308107)) (.fork (leaf 4292909) (leaf 43085619283))) (.fork (.fork (.fork (leaf 53598585) (leaf 4506057)) (leaf 96218475782191)) (.fork (leaf 62127843385361) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136904835915945)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53330676293663) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4456849)) (leaf 4243739)) (.fork (leaf 437603017411) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4342039)) (leaf 4587989)) (.fork (leaf 647) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 56515293)) (leaf 1129071441495734758279361364040)) (.fork (leaf 140204713140347) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 68726792429613)) (leaf 53332287299617)) (.fork (leaf 4456905) (leaf 41743278143))) (.fork (.fork (leaf 4440533) (leaf 55024167)) (.fork (leaf 812149115899509316028228730888) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 970595771292620742025836265480)) (leaf 57088803)) (.fork (leaf 673482905652448238364382035976) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4260137) (leaf 633)) (leaf 118211393167559)) (.fork (leaf 83022322917507) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 55040553)) (leaf 4358509)) (.fork (leaf 693292364427837485998026178580) (leaf 463107498759))) (.fork (.fork (leaf 40132468775) (leaf 4555191)) (.fork (leaf 4210967) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 16084304263614980227)) (leaf 4456961)) (.fork (leaf 990414902064898750246514917392) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4374809) (leaf 53975463)) (leaf 4268551)) (.fork (leaf 48933703852101) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 135804250415303)) (leaf 4456953)) (.fork (leaf 110511187435657) (leaf 54319569))) (.fork (.fork (leaf 107211712913411) (leaf 4456919)) (.fork (leaf 136905372803303) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4489645)) (leaf 4440531)) (.fork (leaf 92918464454791) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 137997098901595)) (leaf 54122937)) (.fork (leaf 655) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 141303956119769)) (leaf 4210999)) (.fork (leaf 45636067449) (leaf 4571551))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 96218610196615)) (.fork (leaf 4309265) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53221707)) (leaf 35737953542169)) (.fork (leaf 1134023806189555049689116655690) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 7129)) (leaf 792339655980340863884071403552)) (.fork (leaf 138003407855771) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 113810124972175)) (leaf 4596271)) (.fork (leaf 1158785629363652716749034520660) (leaf 141304224751857))) (.fork (.fork (leaf 53565813) (leaf 452771472107)) (.fork (leaf 135805189939383) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 14844950634499)) (leaf 443509318355)) (.fork (leaf 58203051) (leaf 42414448713))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4309255)) (leaf 1138976170883411369896696709196)) (.fork (leaf 55073325) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243781)) (leaf 4407799)) (.fork (leaf 31339638497305) (leaf 4243757))) (.fork (.fork (leaf 57729796874309) (leaf 4538755)) (.fork (leaf 4571527) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 58219437)) (leaf 4407743)) (.fork (leaf 4522451) (leaf 466194883345))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4292895)) (leaf 110510650499207)) (.fork (leaf 1059748007188411278803332268172) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 53762445)) (leaf 4571537)) (.fork (leaf 123709622509721) (leaf 54628696190))) (.fork (.fork (leaf 7194383321030331514884) (leaf 66528440295513)) (.fork (leaf 827006209981051255601953816590) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e7e1dd8078973b03643fc4b9b8a0606ba5ccc9770cf12e5e19587ce972b22742dd4b9384b21c5a5c8c4d915ad2e3e0c08ad6971b16e456b4b8b84aa2b5a5c4c65b0ae52e1e32d8212970b196c3614b838cb60ec25c0cad707a6174a53eca7d15ad2dfe28d8ad696fb071456b4b7b86e62b5a5bcc02515ad2dde4b48ad696eb19b456b4b738f8e2b5a5b8c4cd15ad2dbe0bb8ad696db0a1c56b4b6b95ae1ce456c4b6995ae0d7456c4b6795ae004456c4b6595ae19dc56c4b6395ae0ca456c4b6195ae1bcc2e94b5f95ae0f842e94b5d8bba2b5a5adc65b105d2d6632d853a96af196c23a834896ab1a6c56c4b5387222b625a8c93915b12d3e3248ad8969b0bcc56c4b4b95b200ac13b4b4995b219cc13b4b4791f22b625a2c61115b12d0e15f8ad896831dd456c4b3f88be2b6259ec10b15b12cee4168ad8967314dc56c4b3783ba2b6259ac38d15b12cce56b867b15b12cc656b832d15b12cbe3e88ad8965b2b6426e8ad696572b642de8ad696532b6412d8ad6964f2b6438c8ad6964b2b5c2028ad896472b640598ad696432b644848ad6963f2b6430f8ad6963b2b641648ad696372b642388ad696332b644a18ad6962f2b641288276962b2b64387827693b3276456c4b1395b2099c56b4b1188222b62587c62b15b12c3616a8ad89617196c0dc4b0995ae2b642fd840509ba0a7c389865e960f1dbc1414b05801e2c0e1a184b095a32b4429282b495ff2b9426a80af04d52c06413862909c62be42a2840116022b4454a8af305ca103c15a83350a4a10bc12b811715fd2c06154837d05692bfe25381d295f3200c54a8af895fb2a5c57dc80315f3219c0e94af3959a257c50a8a13047e05a43328ad295ef2b944e289c315ee270c579826a95ef245c52e826b0b9219d40574af58a7a24d2579cae5064602bc38686750a7a172449a8a5f04422bba578c89d0b7609ba577c8c515de26644cd8841090201ec2154aef95961ffc06d873f00f621044cf848095db2b9426a80af04d52bae30b8ae583be2ba63d18221118a2b9c574899b133e2b92574cae9051a1b543d182f10442245c03d8a3109012ba606d842b0ffe2b2c4cc8841145228ac24089170bce0bc436a4ae7933a2684572c95315962104571c73f0ffd2b86154837d08012b7e100873295b7200c2c388670e862b6a56ec3c109012b6e1c28a8f03a52b5e4618ad695b3178c56bc6ed07a92b561f68a110dfd2b4e1f68ab10dfd2b464748acf90fe2b364af83149597196c2ae4ac98f7e13ca563c16b09e52b1644184f2958716942794ac1848613ca55fc6f709e52af61f284f2957700cc2794ab98c6a13ca55bc20d09e52ad6279827b032d2ace27987eb032d2ac6279834f032d2abe2a985d2955b07d42e94aab8d5a174a554c39b0ba52a9e02985d2954b25342e94aa383aa1caa550c9290e552a7e31d872a953b0b9c3954a9b8f2e1caa54cc6870e552a5e39585cb08352a56395826d08352a4e39580c308352a46395891b08352a3e395878908352a3627981b301912a2e279835f01912a26279801501912a1e279897b01912a16395873106912a0e395842106912a0639580d1069129fe39587ef069129f646b85d294f70dfc2e94a798ba600c413b4a778ba6082c13b4a758ba61af413b4a738692024c3954a718692239c3954a6f869218043954a6d86920a9c3954a6b8b0a0322534c6db0191299e20680c894cb032448887e694c7032416887e694c3032423c87e694bf032441e87e694bb03242aa87e694b7032439a834894b30324211834894af032406a834894ab03243fa834894a70c842e94a518692134c0644a4f869205f40644a4d8692225c0644a4b869216cc0644a498ffa0d22523c509069129160da8348948725f41a44a418cfa0d2251fc32f069128f63e9834894770d2408f800094730d2441d8000946f0d242a68000946b0d240f7800094670d24353800094630d241cb8000945f0d240268000945b0d244a3800094570d24329800094530d241808000944f11440cb4a259046065a511c52d032d28860e88196943f0b840cb4a1d8e5e065a50dc197132213ca50cc1970d1e13ca50bc341032d28560cb827109e5284e0cb891f09e528460cb878f09e5283e1e68276941b021413b4a0b919e09da504c4e70835281e0c5841a940b171c20d4a0384d2106a500c721083527fe20d855b0e5527f60fe841a93f7065c08c87e693f3065c41b87e693ef065c2a387e693eb065c0f387e693e7162c13b49f18dc209da4f7c3c904ed27b62f6827693d70a6413b49e98e9a09da4f3c27700da174a4f2c5d704ed278e13b827d0ba5278613b841d0ba5277e13b84f70ba5277613b819d0ba5276e13b868d0ba527661fd827693af228c3f349d58b821f9a4e9c0b70fcd274648687e6939f18943f349cd8fce1b9406449cb8fce020c06449c98be21f9a4e3c7e70e9e03224e2c7e701d203224e1c7e70a2a03224e0c7e706da03224dfc7e7003e03224dec7e708fa00024ddc7e7024a00024dcc7e7107e00024dbc7e70ab200024dac27705d2174a4d9c85704ed26c610c8276935f0edc13b49ad80020a143f349ab86ca00024d4c0190001269e000881d0691269600085270691268e00087910691268600088490691267e00085690691267600083a90691266e00080690691266600088b50691) (q (ReplayFast.packedGroup 6 0x19ac21b8591073a18a420784e305ca30c457d4cff8dae0e7a569c9ff173a2c544ac812f11d620143418b0b165a1f7a579c44713ea27e45098a1515e62b4c3018275013e2d440cd4cfd8e6e0a842768c35986a166267dcba91292290c2a74cf986461c341354bc994fa2e8c3ee4bd195e62f4415a4af5981a06325feca6514c60c8c5fe885f04d62b743868af5122d2b560308b270f692b3655a8ab3047e2b345e48ad499ef2e5408387410f6130b606b8c2c9847308c3f84cf588d60d62679cb9514de29b42e68cf197c61f92677c7a115cd33ae5d18b4919d533b63b385d901f933ae4008b3f0abd33a65af87e517c62bc2673cb9513da14cc0ae4ce590aa1cca671c23f0c0533860b987b91161337e53e81270fb9337653f8a8103e1336e166898d153133665cb876c99af05844704c47974629f43ee4b0785ca31340fb815b053a008c2d6882b160e1c145808c4695c32ac41f68ae1056933561cf86d705b1334e1b582f699a3057c6574aeb887e2bac2e44ccf96062622666c0210bb62522665ca5d14be057c657833913120b342038781132a2d5c2cf8ae69993159c13c4c9782e6325a618c8270a8a30c42004c4f882a313c19d4cb1973e32c2663c705020933164388cc386d602a2618cab5186133065ae88390be530c66188a110dfe0ad45e48cbf86fa08fc1544cbd888e0f8c2d087bb15a932ee5d581f299731dfc4694ac5958a162265bc6a104452b6e56d84e2996b0aac0038a169967200c2714caf94fa32ba658c7990ee532be5d187dc995b29fc54086a899572ec41a64c1d8bb63072654ca97085e309c0e94ca79762264a652c4990e6530065af85c30a2e30040214ca395f2138a650c5910ea2085262acc55104d327e3f8873709d9327604f83ed159a180a60ecb8b0cd2307264dc591086e19ac1258071014a259c36287c5102621cc61e81390a560a0420380b1191532662ed8a8d1512322c480890b0d6a255264bc2b1009d325629583430161324e57e84e29923111c37f8c8f8f760f8a646c4c1047e0aa41be82b498f710bc63d85869917119c53c8112984714046114c4b9896005a5ebc23717ad3136626826495a32b442f44c27984e129a600cc0104e52b4e2608ad298e731cc40d4c89920a25d415a4c7998f22522643c283190b14c43654c83868614aa640cb7b0be61f9463fc7af18fb11ac0014c77814a1f1440986eb129e1e0c45481b700fa2acc63b83ed056a209c36e85a1008e200c16384e30fb60c9c31480350ebe0e7404f859108e610dc6204c7b856a209c1be8c5498f3102460f88b098ef2acc1f682b5104e1684350844712ea241263ac7c507e531ce37f8c718f761bd2637c0b918db04ac1a54a5b975e296a635c4270b2a076a634c3430c4d319e2238ad387c616843dd8ad2983b2d8460e4c6597561aaa62dc8bd18b5318e1a188cc979b2f3415a4c61854219d262fc13900e212cc12584370cd530c661882b498bb12cc21b4c5b96c22e443e18c1c988319ac6204c5984ba243a62bc6a10db9315620085449807300c4574ae796be2b9a629c36b05353146150812d00be1662627c12d00be21da56ccb9f15b12b5e489894e944f28845138ad9877a1b4456c811b15ad31364c28c4b85222b460a58c27984e2b4412b4c3d814a1f1461e8812989319ac3824c37986e1662623c66b073a31162c8843698872bec3ed80349883092c0384acf86fa2b3c04f4c3f91421de261ec59110e610dc09c866b16d6092c14080709877137c32a4b6b924e2dac31b4c398e4a1e2a61bc05f0fe204b439b84ed082930d620a812d00bd30ce1b5814c98632acc1f68ae1904e2b34570854494b7296c5428a8b033d30be06f88a8985b22bc615c6ef018a158c4ab4c298e86138a613c117104d30760398949183a1b22612c07506b6308e2e7891d040619741ec8bd69843254c4204c1f89be066260ec761059d30565298a8d150e305260dc46b022930660218a790321305e5298190982b14fc5f5819098272d7c0c94c118462303e3f881a50e6e1f8a50cca19075929062788a4104e527460ae89d1045d3036576843f0dde255c2b180c5115e035c3f84c0b97b2245a604c6ef0fe2255c06b8563115e0312603ca290901301629e870d04d5300e06b87f097c72f8c4ca4c0197ee20d25ffc3530256210a573cb7b0fc92b764d18add15cd2ff619186450a7a1c341354bf197462fc25fdc59f0fc92fe65178a3515dd2fde1a1899497eb294c5418a7f115a2fac4194bf38ec224025f8c15f0fb92fbe1b583da97db22841a94beb92021d844c74be989be13fa5f3c761039d2f963138be38686003a5f0c35908d600225efc995068626225eec8ff0a792f6e079832315ca1c3426a86750a7a10fc2e4818d137e28b448b8aef17b324d41104bd78a3e2bfa5eaca2d14662bba5e9c3ed056a2b345e8c2a906f92f3e5e486fe979b08fc154837d080215144134bcb888e16841f64bc992be1992566cacd02d12b3e567809495d71f2c5754ae5815e2b92574c83115d12f1e32d8874978b023c46d4bc38bf60a7a5e0c75308752efe0778814977b0ddc0144bbb92da19c25dcc31f0f912ede2688178976b22542d84bb3849e1c225d8c3f501552ebe47b860e975b11740844bab871600ea5d4c92f0c7d2e9e175879c974b127409f4ba390b215e25d0c21b0d9d) (ReplayFast.packedGroup 6 0x188c5ab4e1f8ec21e7a70ec761083d386e3b081849c331d8431c4e17813235a270ac9971ad128663ca8a189c2704d450c4e118d2a2862707c0cd142d383620989fc9c1706c45974e0992f22cba703c2dd165d381610789e49c07122c4f24e0192fe35c26ffc3611ae137f60a989c89bf712b44e44df9809235ca6fbc745161537d62868b0a9be7019c5854df1891a2ada6f7c0a1020537b63f98a989bd70ee45b64de9903e29ea6f3c93d1b7d37960228dbe9bc7061c5334de1914e299a6efc28b134937762df8b569bb706dc4544dd98f8a02926ebc0f3064537561fc810e97af255c5eb4ae389462b8a569c85f15c70f045714d2d977e34b268ecd1d15a530065ce8c0098ef31dc69d4d53973a354a60ccb95177e170c0488c18999b2ea46664cb9973232e25facb9517e930765d489ff155a3072676cb9919d927465ca89d09ba72eec4aa4cc1973233025d9cbb308952ec65d880049ba32f140f44bad975a0a8a6e7cbad088137365d6875a9b972eb440c4dc9973223c26e3cb9509d537165ca88ac9b872e542e64dc1972a1f826dfc9cb0f4d36f65ca87b0973f2e7c29a4dbb97321d9a6dccbc3097936de5d8848e9b6b2f0c3934db3976204ca6d8cbb105bd36be5cc83d09b5b2e640444dab977625526d4cbb31015369e5d980e69b4b2ea41cc4da3975225226d0cba903e1367e5d4804e9b3b2e642f94d9b9752153a4d2c9a5085136665e1895a9b2f2e7c0a04d95977625aa6c9cb9901f936465cc82ae9b1f2eec0e34d8d977614726c5cbbb06e936265d8819a9b0f2f0c1864d859786197a6c1cba9079d36065d488d09aff2ccc3e64d7d975a0ffa6bdcbbb0cdd35e65dd80269aef2e541174d7593fe1f7a6b9c9a50f5135c64e587d49adf2e5425a4d6d972a164a6b5cb9502b935a650d87649acf2eb42db4d65975a1c525b0cb6100e5358e5d486a89ac32efc0214cd3972a06426a6cb491a9933464e5849716ee0f5c0af8cd10f4e334c19c4d5f95122ee43854d039746340a579cbb115e5342e5ce8d0a995f2ddc6574cad975232b266ecba919b9337e5d18cde944f2e7c5134ae7973a2b9a5b5cbb116d52d2e5cc8d2096172c545854a199696286256acbc315a9341e5cc8d069abb2ec43f48b2d09e92fc653e8bf09ab72ddc6684d399a720e826accba907ba063c4684d57976227d44fc833d162213d26aacbad11ea21440e485b69aa727645a189589aa304e443988129a9f11ac2cd4d4d97460174119855e97d72fac6454cf995ba14f451d8cf905420632628cb9f0ee52ff65298af097b32e7c22c4d3b985a1b2c3f881d90a6215dc69d8bd90e6e08842768bfd082a31440c64bfb96be2e7410f8bfa95fb2aa44194ca999520cd4314840f09c60b946188afc9a970d0c3834d4986e2092a6a3c81713d633aa603c49310261abc3754c2196ae0dac3c0499f975a03d2680c5e7051a10ac680899f13363082680cc071a01335e392878b074e335a6a2c02315ef0a74566c15b18f707dc626cc4d017a0cd463d82a9159a10bc57b85869a870cd42074c2d8fe230b45ed4c85990a192c4134c85918e3212612c657160f022c28c84cb184718346a0cd41076a308a57cc13d15ff2bfc57c8d29160d2bde69482e495ff30c457c4c8586c6171464281230cae022c28c84cb0c1a2bfc5168d41076a06b445780c50ac6255c37780f315ed3216091865701161464265860d1a820ed40d688af018a158c4ab86ef17b60b94091865701161464265860d006e1b2c6428c25057605d40e188d508f60c1a612c92d18492bfe0c68d41076a06b445780c50ac6255c377843f15fd350601b86cb07123212606cc0d0d9614c451c828295db2bb46a04c0d981a350651b818c990b2bd41414bd997f20a0a4d3c9a7190a2f624d3ca3505052b2e5658aed887e2bb25eccc0d159728cc0c64ae395c62b2a69fcd3f17b2269c4cd8d3c9a7f268c69c89169a7b254c5774d3b94760a0a57aca3b15e934e669c8d3b019221bc1a44d3b9a761f9c3e080c89a77000444683489a7334e469d80010b520d2269dc7e70636032269cc0c902ae0d2269bc5a704821e3469ac9e9173a276444c8b370ac92b765fc8221147228d4322893510be2b7448b4d3395da28ec21f818c9a0b2a0c53f8d049a632eb42904d2f8eae167c678cb9d16be2e5467887e09a5b2e5400788350b9a0a540214d2b8bbe0cfa694ca1514262f32693cb9f10b52b96572826a9a4b2e641164d1d93fe2c545938d1c9a072d2407889eb04012f6e5328a6314c22f6c1354afb94760a0c57d8105142628543828d03179a2bf2681cd030cd5348e61f81aa9a431ba45b488d29a3f24d42c04d1d8fbe2c940d18b0b09860a4a68dc8eb0d7e279268cc05b0742254c5e34d178ace121a68ac4870ace1e1a689cb9f0af534463c1894e9a1f2bdc3f88c2d01e53436375881295bf21543998b4915bd342e4ec8204959f2b3c15a4cfd8c520e742c884370cd61c1455a89a5050604140c68577181a1b2c29880a50f8a204c375894f12260b9457b8cfd0fe134265d68a8115060a8a683c453164a181a677cb9d19dd3416554877695f3161c2178335017a07dc0ad829d004616b4415876f0e0a0a0c3358af91a0710dc27185910c520e72680c0db08561ffc420899915952f365e68ae1179d2bee51d8a9719520a0c19a81050e0a))) (q (q (ReplayFast.packedGroup 6 0x3c4465b4f418ed236a279fcc571e233c446444f3d9e5225bc4e28f3d1d6a3cb279eceb915d13c7e5c8806f0a0e36ca78cc9fb13ea3c646a04aeb93ea27dc6c786971b193c764e289c31e3a2bac5728a5d138a3adc78e8f1e95d73cb45754f3b83b2321c2bb8c3719f13ce656e8f2d1c4d3cbe7978bd29e6f2b9479489c513863ac46028add1e5a31246308577186d3c9661a8c491e493cd679489c3139a1a4c5fb8c7d001e1ebc6e18a4d0bfa3ac47118ae91e67295452b8d249e6328545098ce3193a3cbe5588bce9e5b28dc78f4a3195fe327c61a8f1d1856300c6728afb1e2534066808a310c5e19140a24a31945628c45774f2b9d622ba2794cd2b0eb2335c61a8f2795f63c962bb8c9e9e47271457d8bd50aee347c64f8c85186a1d644b74f21887a125c6e08b051a493c7e6058bd49e3b375c6024f1b96ea3b5a78cc14913c6218a78bcb75047a08c478aced717be2f22789ceb918092f1e4e389c51a721acc0ff8bc69e23285450984c118cd3c3e57289c513863ae46308a5f14ba34f46028c0a98f32ea45af8c7899332a1c64c4c81973a2d7c6404bc792a6016c5e34ceb8b062e544f98ceb19aa1ec2679cb9d19e533a65ce8ce89e1b2efc6004ccb973a2dd46654c5b93fe2a9462d4ad380b612044208917071e2b4a571c05b09022104317803d15c53c2e5a48ba306f2157a64bc4a11752325a60acb951552305258ccb190ace1a8c3274f09963223642a4864e9e0f2c64302804b0c9d35d658b856f0d0635d2782cb190ade0e4c3274f03962e06546ba4f01963207ac3274d7f839635fa690cb990da6125c6904ce196be2e742508ce09dff295c5cb82b899b3295c66c4efd9782167277dcbc102c93be64ec8b9d0d6d3bde4ec8b9d12b13bd65d381009de72e940694c6593f6319265dc9fb19753bc65e089729ddf2f0426b4eed977227dc24d4eeb976e2a1c2be49b9972e26e43f64ee9972e26e40674ee796922e8c02e4ee596922e8c1d14ee393b22e744ac4ee193b22e742b24edf96922e8c1004edd96922e8c2af4edb94de2e6c35c4baf975e2a2c27c4ed9974207ea76bcb5f173a1f92609cb9d18253b565af8b9d116129065ce8b5f14813b4e5ce8b5f04e53b465ce8b5f09e1305e5ca8c169d9f2edc543821c97572a0c5d58a8d0e393b365418bab151a097a4decbaf137a2482765c05b090221043228ad2970b2e9453f8b8497132e9453f8b8897072e9453f8b82970f2e9453f8b869d93279c46c84af0dcd3b1e4f3886d0dcd3b164f3822b0dcd3b0e599846903c52d864ff812b10a62d82760c9ff08d615d45b04ebf93fe1d843648b609d7b27fc1d98b609d7727fc09d8b6095f31fc40d28af90bbe1a2a695c7f115f234aa61cc33b18720e9c25d4bd786762f5c062856298c3063463085c895d72bac0c64cd799ae063275cc18d05420c8a75bc18d087e135275ac26b0e4616d42314ae984d61c8c3868ae8990b09ac2da810e98e30ad41f6809f0dfe31c464280f909b532163bd8c84997f32fc15a4eb3856a0c9c1634ad1870a00d43a187da9a870e141728ad11a8530a66148384985f30bc1c24b0785ca124c583891300a9312e17280351896103a663c2e5085e350a56bcad705c9309661282d305c9317609c8c7b18b92b3656685f504292bde14186c515ee0dc46634d45850601c46a28891020931261418c4902093ac601685c89d5f0fb404f85a10ebd31ce63983ec991f027c37f8c8f0ebd338e671809e989b31342ab84929d5b1abc2494d498d8a01c457b8d489a831b144b380a49847308c18e86c498eb01c463a8d40996f209c65b81d298af315c4134eab904e011c03e4ea990ce074a613cc2703a53a9e01a842f0cfd329601a88030fb52bfe57f8ca493fb1b5c48a89fc93cb1b5c2b689e49ae71b5c49f8d7296171b5c2188b0a9d4b1b5c0204ea38dae252a750c6d70f193a7e2b3862d13f93a762b380e116153a6e2b382069d33159c2e84e978ace0bb274ac56704893a4e2b38210956f04ac3c98ab6953304ac27e8a9894f704ac2248a7a9d2304ac2d74e8f88d606a454c4b5788d61c6c5ab4e8d88d61f5a745c46b05f53a2623583f69d0f11ac1fe4e8586860adc0814e8386860d5c54c49a5868617944d24e81868602d45ab4e7f86860c4273ec343049139ee1a180ac939303043d689c89cf303041498b0a9cef030448c4e75818205ba739c0c103f139c646c80bf13f92cbe46c8505165d39be46c884d13c939b646c89309cd723643184e6991b20b6a6dfc4fb0d3e36fa533c4fb09c2299a733c4fb077e2692732c4fb03062d5a731c4fb112539861b5856b156d397e1b58457020539761b582f71b7d396e1b5871f14cd39661b5873d1349395e1b584be9cab0dac0bd4e5386d6032a728c36b1149393e1b5847e9c9b0dac2444e4b86d60fc26b4c605055a35a2724c6050f0a27f26b8c605066235c2723c60504522722722c60505f235ca721c605005d3906302879a9c7f18144764e3d8c0a0c9271dc6050c1538e630283ae9c6f181424f4a178ade0d4450b4e358ade0b5c4fe4e338ade004c5974e318ade163c4e44e2f8ade20145854e2d8ade1cb2715c56f117d347e48b862f071e0512680c9170c5e347c6804e298ec2212c55b4e278ec2003454c4b6d8ec223045b64e258ec214a453d4e238ec2098c5334e218ec2) (ReplayFast.packedGroup 6 0x417449190631f9e3f2c644900712de2b7451d8f79190a30d4810902b1af221ec1ee85231fba417c7a388df20ba2b7451d8f79186a41dc6958d6f02c6405c5f489c7208d35e67e78fcb1912418c491902b15ba28ec7bc8c351166417480b89f713ea2f146bc5077938a405a815cadd14763de461a8c0520ba3fbc314839d188a401c79b8eb120563faa83acff91d69411e49181311fde401c4b78add1b86411c3218eb51ff230e2839cb3f1db9418e7e78fcb19122b7451d9063200630d47bc506f919621a465e5063a0c63f3c7e58c8920ba41bc8108fd120ba298464f857703b237646868ad714262854838c8cb10d23f9a830ca8114fe4182837cadd147630d47bc506d97c63b5a835cc3b089d41a6803896f1909419e56e8a3b1ef141963d08ce89b4b2dec6d2506395ba401c8318eb11809418e7f78923178a3faa57ac629073a311457a8d411e7541863bf8da098ff31fc573505f8c520e746228af518823cea7a2ca0f1e8936964998da49e5f32fc18c85131e5d41766518c552092417253dcb6714f5412665f814f01022842570c231179141766518c55191a248c65f905d186a2bb44f58ae120922b3c078874b179d417656e8a3b1ef1416e39d8bcea0b30a246bc50578e76365280ecc45203a376282acbb71af1414e72e8338a0a326f474cce9908ed3f7e3fb8eaca09341246518c55191a248c7ef8ee4a09f18745078963169a3842826cbe909092b864f58ae0a097412c65f5039a072303a824cf531946315456e8a3b1ef230d4820904915d9412e43488cb142141265e28ca318aa32344918cbf13d62b847728acf01e20a5c5e7504793d61e8461c9045967a410e7c180971db9410665f83c70952284281fcedd110a36f281ec9b1047635da81dcc591b4140e669a8c4ea06f27b481ac1071b79369628b877f1b4940ce63f8ed2a063327c2bb81d91bb2343456b8ab3156a3f9a815cc9f0aee07646ec8d0d15ae2acc815502f969a36e2816c081029e0bf464e4cad96ea190c656502b956a3fa27a3c629073a2bd46508f46a05304a473585f91b2a35ec2f0861d196935be5408a83012235ba813c9eb167e3b9a57eca53150629fc57e5025829e38a2811c46d194d3fbe57f8feea043402480a8c9ea03f401c4b78c84a03b32842218c409fc32f7c7e24cad8a2e3f846564c6f98de358a80dcb0d13663f3280cc1c11f892b865a08d4d1dce2f3c00e8ae0a02f298456b8c9f202b343480a85769fff18a41ce8c451bb2343456b90091fa221ec4718fff194140566ec81d8a02731040ec5011992a2daa7ffca8115062a1c5448fff0c32170c5f78baca01f24cc600500d94f61c42805cb251be53ffe5418a7f1ffd40266948c3115ad401e51d8d2b19ad40166ec8ad71a1935be2e18dce9b4b2a0453f8fe11b4935b66b689dd1add400e7e78fcb191a3c4462a8c9f194615dc0ec8dd91a1a2b5c800cab3156a32f27ffcc8b1a813ff62018ffb96a638427fccb4302623f3c54a8a9113d23b840bf8ea903fe30bc58689b306aa37ca7fbcb0d03fd3fd677389ef193e313a7f9ccbf142328445e94ff195ba28ec7bc4fef95ba28ec64f8c351ef1327664e8ce3142328445e74fed92de3ad27f5c9eb102e3b927f4c51306323f9e5e78bca9fcb041c6b64fe393ee27d46bc4fe198de3b4a633c4c10a260c646334fdf9946144c18c8bcc9fbb28e45fc8a2f1fb7347c4ce89a113462b8a7eccb0d1f993f5e75c8c9f18693f566138c289ea72a547a94fd396020e7457a8d511e8d3f467e78a951d5232927e7caf51a2234347a34fcd89d237ca7e5cddb152a32da7e4cdc91f8f3a543c34fc5847a3b427e1cf1d18562be46078c350aee2bec7874fc194be29747104fbf951e30a27decf2912de27144e18ae91d62297c52e8d3d1d6a302a7ddcd290b0d3ee64b88d969f6f17f46e04fb590fa3b427d9c9c318c22b927d8cb3116ee2dcc5768af91f5f27ac7d6c3791dbd2bb657f8c9e95971e8453c8af1001e2dec5fb88651da539865308e609a6734cc5658aed1c413eae6eb8fab180a3cb27d5ceb715c93ea62e18d6098eb31d4686862915ae0e7469d8c4518813e9e6308ae49f4b141c1408da116d61da452d4c5f9d6e2b9263dcc7b034e1a1462f4fa391de3bea7cfc63d02ce21745bd8f9b06163e7a7d0c30b18a13e7e5738b63068a3e766618c509f37167c5bd885d1dae31fc6924f999d722ba27cbcb3d1dc13e1e7c38ae69f2b322462b4f9399fe3e4677086f91b793e3e67f8dbc9f1b17846c54f8b9756322a7c4cb3f1b253e1e72c83449f0b36f437c8f83967a3b827c0cc7f1b393dfe0bf8ee09efb29bc51688fd0d263dee76b8ed105862d627bcceb918093dde2168f709eeb31146ec8d411ee63d7c6a84f73988a37646a0800b1aa13dc67588c049edf3ae45744f6d96fa29027b5cb7d17f53da64b78c849ecf26744d08f6592a63b2a612cd11184a34346ec8d3a9ec7300c5eb4f6196aa3c0a7afc9b31ebb2c446f94ca98c5232a46948c929eb702446e24cbd898232f27accea9185d3d5e7a48f4d1eaa34a456b4f55952e3d4e6138ea69ea33c747888c4f026234d27a7cc0318553cb65168d3f1e5a26744d08eca9e9b329454b8ea89e97376c54b8cb69e9328b46888c251a1a343c7a3cdd91e753d1649184c11cee2f2c671801d169a28627a1ca971bb6)) (q (ReplayFast.packedGroup 6 0x20042728fc8a19f1da466989a5001d3f1e59f8d471f8e33b27e4cb3f1f923b72866c1311dc5432e6438f4ea1932cf44f48d351a2a3c2a863ca5315e233d45bb8009179143165e5801d19c52b8e68f899d13422b8a861cbab0a7d43068608b4a96c32ab42ed8b60a18329246cf50bf9492368285ec7b71fc942ee31e9098a1732c4485050b796ee08c431e8bc9216b333c69250b381fe08d472c50b19dc628045684f4f9e9e375a857cc091bad2f765ee8f4f1d6d42b642e859f15cd42ae42e8ae6a1532c44853c33d1be542965aa8e70a14724cc78d4ad392a62b4a6cecb5d03da3672850c33d1c5d41e63b89078a13f27b47c28885012e36f47cb8d1700ad32c61858cb0a13b05b4648509b966a3c2a84cc31318a132c65398a6f1961425e771909587d618247248ec4999728b442e8cca9f0b26bc59e89ed1dba0b647508cff1f09424e41c80eb175620cc6458aaf1dd531fe42e84970b3e31fc5a55091854a085c6b34ad1994a161c7548a8f15a1423e4f48f8317363aa4846c2b11cb1422e75a8f2d1f31375e5728dd71d6e30147964edb9dba2fae34b8ede9fc31b4c5bd8d2e9fef3b8c6acc6091c9142265988b3d17f6313a820cf67181534067b38d009fff302478e4c238c520e746228c231a82343469d8ad71e3a30ac6438c02a0c7321c6014f299e5225bc75a4a8596ba2a12803d00715ba418c8038add1fe230d47ff8ca318aa4174803896f190a3f74216874120813ffe7588c04a0c7407c7ee8ff120c630d482e842d1fde40843a089411fa1418e7588c04a0f30a946b5504195da41047a94f5f80163d7a67ccbb51aa22d446dc4fcf8ee235aa840c76b1c9b28347815085915641ae507840307852a165428a7f03da36748358b6a93b327640988e03039a3b825f0c5fd1ab62f846e2505da0ba421472690811f9e3f2c823907719f2322480190211a5641e4831900712de2b747ff908520c6356c19c8081029e39827ffceb51ff23ffc8448e4d1f9e3f2c64490812006031c104905d210a411c83b8cf9204234ac8318ff91192356461c8ff7177a2dd47f04e4da10a2984831907920ba2a545178af502be17f45298bf51b8a29dc5578689131e33d47148e4d18662fac5ba8b6f157e3b6c2c4508195ba28ec61a8f78a113417484490211fa22504831508995ba28ec61a8f78a0cf2d8c6284cad96ee356c6678cc09ab323246ac50258f423b4a7f0cbf11fc22be253dcfcf152a2a443048f58a10b41e4842905d15ea294c8318a7d15fa2aa43888e87029e2fd45f5831714f52fae004905d15ea294c8318a8314fe337c5e484331be237145438beaa10b41e47e78fcb1912418c82e900715ba42147f88d2b186a408480190251fa20f7482f8cad1872419c82e90851fe230d481090251fa20f7482f87a50c520e746228f3715ba401c844907905de418c5bb8fcf1f96322480188b320ba18a41ce8bc5205a413c64f90310aee3e340ec8bb51012376466e8d5121021022844ceb11809419e7f68c051d6226fc4e08ff8a10330ec66050859f9e3f2c6449085200630d47f850879d42169a6accfcf152a2a446ac8ea9185d420e46e8d709fff417c6568c38a10b2b74803908520ba3fc461a90210c520e746228f371a562b748038fff116641e4831896f137e2704841800918b2353c6b78f470512421c82e90791ffe18a41ce8c451e6e3fc484180091a9e35bc7a386812102419a843d05f195a30e48438ff905de3ad2843ccdd176a2f146ca50859d623012841cc3520ba22cc83190791f9e3f2c644900712de2b745e2902d209e40c42f08d9520f62ed403f905f1d6a2ddc1778bc919ba10cc2048be91b85419e4598289178a365268ec6091a3942065f38629073a2a1453f8bb50a2242045438d3b16d6419a840ca39146a388a833cd511bb12b865b78ae0a0d326cc7014ff79a0e2ce419b8ff71b253ffe82e8ff1186a40847e890259282418a5ddc0a70d9a04846be507d968a1bf47715079a0ba407c83c907d1fba238c7a38bbb14c2165c8124bbba0f241f482e901f1fba2eec314839d188a3cdc7f88fff186a07642bb8c9ea04b418c5408a830b86373c3788081204941f683e86bb15ba28ec7e78fcb1912400c61a8f78a0fb41f48348fdd13da419c6bb905d186a41dc82389af03fe14cc6b6507f80fe364a83ecfcf1f9632248038add203e3f744f68ff1186a400c60286bb1fca3ac283dc5eb1112365283cd0791fa231548249062a0f325048314fe3895238a2815cd97181d411e4e3901696472c8c5908e029ff732347fd8bd2a0c73f3c7e58c8920ba418c57a8fef13d6401c4b78add14762a045418f79190a30d481090031246411c7e8902b1a563f8c7e78fcb19122b7451d8f79186a400c491906320ba40848238fd1205634ac57a8fef13d6401c4b785fd14a62f148138ee71d6a2cc459a8b3d15f241e461c4fe39fba3f8c3db88e320be3d1c55485970b86373c43c8c3f1f52145c5e2907b18713f8e82e8c35200622cc80b8bc51fc541ee59e8ee6a0f308f43d08cf0a08f411c56e8a3b1ef230d4801892320ba3fbc4f58bc51dce2d0480b87ab1e61411e56e8a3b1ef230d48018923200e30147f78eb1178a3faa6bcc4611cb9418e7e78fcb15ba28ec6449063200630d47bc501998562cc45a08b35167a338c6079019189d28665078a18a0c7) (ReplayFast.packedGroup 6 0x4454314839d188a31242bb8b0d1336432c6ec8d0d1a22376c61190d716ea2ebc64f8c351e2634044d78c6310c23a1c4cd8c4522263cda743cc411f66297c52e815f20822f24577800906720f5c2cf8e8718fa3a3478d8a3f1d56397474f8df3174a1a1419e8d511f1634a46868ad11a213a7e50a8a131a1a344479f8ca51d6611842548c7298c726bc4f6839d188a31242bb8c9f186a284c5868b15133637647d98a5f14ba410457791111882318c35d90f91be635dc6de8b210d0a0c3c3b18e031d3e3b1a631c59f07ae057c4d78a15142627d44fb8b751a1a34446ed8f3f18c6443c6528c4700120ce463e8f1b147e3aac72e8eb308c212a463950d78c520e746228c490aee2c344cd90cb1bb234346888c2321ae2b5c5098a151e3a327c6158c35189e27a45a1910b16d22de45b78c0f1a6a22640988845025e39a479f8e371c861ac44458f131a0226bc717910910c232947d98a5f14ba057c8208aef07ae414c85086851aa230bc2838f8f176a0da478f8ead16560e0a7c7cdbb130e3ab4113853916560e946e9510993363c4c6808b0d1bb234341ce8dc91b262e5c4c38ead22123e3c0af8bb51c5628545868b15133637646868d11188a31047c78a5f14ba3de48208d0115de26bc1eb8e2f1b7a22143b8876319420b046df8ef0a2170e746228c490aee327c78e8c4f21ae442c0af8f36a2170e746228c490aee327c61a910b168627a4586899b1bb22f243408ceb1de63f047bc8d01135e218471f86bb026237cc7708ee30df206fc6b54e3f87ae2f2419c8b431e3a30ac4fc89f7161a34346888f3f194a2cac75683691c7e2f2419c8681130e303c2548ec49c7f36ec1f3888b0b4e38fc7348b0b176605c47714ceb873a31146248577193e30d48858bc9001231643408b4313d2284c4fa89f9161a266c6208ceb1f823de468089af10c238d47c983e71116169c7348b0b1dc628147244ceb873a311479b511599ca2d2459f89eb222a266c5308ae5193e30d47bc8c611a0226bc675511595ae270c64f8c351e2634042c189af222a364c6e488bb223236f4442876320e604a416c8b0b13ca281c724511993d619643588e391cd63c2c4dc511793d640fe35d8923207d44564f5888b0b4e39ac67f903e999b12846668c971e713e2e52f810d0a0e3e2a889cb7514be29740af904117922bbc004859f18fa3b42631cd1106d223247568ca503ae318a888c59f02be2dd47688bf713122f22887c7b71aee363c739808ca21b0cf46ab8c719cf201aa5d7cb75161a266c6868629073a2b5c5308a6314ca2a1c5458bdb15ca30ac64f8c351ef231846809041220226bc2858aef12a2015c717859f1d2a2e9486a8c0f1822440c5fb8d4b19063c6c7688a3f18ea42648508b6516c636dc6a850539bb234341ce8c451882414c1ce8c45188237646868bb5175e3ab40dd83c7095231c2829cdbb130e3ab42558baf83ae14e46dfca5d165636fc1d288b90dc636ac7a08507175d3e3e6228f369de7311479b4e35935e27a40988df31c6a3b8c5028ef31ce21b1a7c9c3d717920ce43408f1d185637646868d111e7e32945958ead187a36ec4c38c0f09523b12595c1d70a72397261ecbb517ce38746ec8d0d073a3ab452d87bd1aa2141c61e4ec587ae0e1c72e84611c5138d64d789e9026209d46f98ee11dc62e940d381cd177a38d47628b2b19f62ed46c4510b9bb20e74622910b02be3cda885cb4313d2270c4cd910b14be29747bc90411a022bbc4d783d71f2626bc5a189e9161a2664686839d1b92364c5cb88bb1d5a3e3c73486b11b7a1dc465082c120a5442e1ce8c451e6d44264d78d7706de38ba631c53920a52c6e5a189e9161a2c544ce8999041204c46e48d931dc634d445d89b9109e1b047388f091406281471989e11be5414e8298c469f27222c2d38e691f253bc6652807f01c63bcc5038ef11a362c6c69350d7961a266c6ec8d0d073a31145308a6314ca2a245458bdb15ca30ac64f8c35189e31847bc89e9168641046808aef220226bc28586b112a2015c8698e691c5e3a546078c1121ae33b46e48b6f18822ed445d8b9722063ab46318f4098133ffc56b8c0917b5441e46483c51e9a193464e5105843e294c697510393122f22880c9ed135e041c2858dbca06b27b44d79034a0db294c321906d19a543fe4f58b3f1f92372404b888b1cd23b8287ec15f17ee26245e450fb96720cdc6e450f98d7608246f98d7706de364a87bca6f145a31f47448b5996b23c6a768cb751da143d653e8689131e33d46198e250b122abc55f8df0a08727a40978483208543ce7828e32a11b257484650f194a615fc3b48dc517ca3682877cc8d18a943b64f48b431efd3ee659c83371f713b467688f1a9f4329cc5378fa0a1d73b5c768c2c31da143a65ba864319d139f65398a6f145a08c45b78ae1131239f46a58bd918a2028c77f50e79b76360c5cb8ba71cb13e961ca8fa4a1cb313c871c21f16ea34ba870c5070a72334c86fd04d1b5543762cf8a530afe334c00781ab17ee43646094a039dc6280c71a50db9b26372445d89b8a1b305cc0108a989d8b26bc4f68b15025e25447708ee30df228146b58e9f1c9238144c08ec49f1f27b469a8ee113721be47c78570a1af2d0c771880f19d9435659c84e51b9133ae083881719d5434e5a18d3509ca39a44458dc8a1a3)))) (q (q (ReplayFast.packedGroup 6 0x15dc64f8c351e3a294c6ec8d0d1a222ed461e8369078a1d247568d5121e227ac59f8b49161a2c544ce8ec306f234d468b8787178a3b7a761c757193e30d478e8c2b1426294c6078ec302623cfc6528dc50d123ecc1858b2aa1e3313c2cf821f1a5e37045b48b7d0d12263c7988be71f66075c72c83e91912389c62b8f1f194930f65da89eb167e1d5c78e839d188a31242bb8c9f13ea27e45298b0d1bb234346888c410afe43746e28c4f0d12263c0078c69187a1da48788d9f174a176c1408bbd1aa23b8c098812f1e7e38b46178b55176130f61ce8c4518822ed46948dd91a1a34447568c3d0f7a32946a88f3f050204c46d08a49211d430e8618b3f0eae3c741ce8c45189215dc64f8a53161a34342bf90dd1b8a313c344898f001e06ac6348ec50eae294c6e2800f18d2263c5f386891ca615fc78e8c2b13ea27e46868d1121ca303c69a8131025e3cfc7168ca51f4a12ac6a890f1174a3572762cead1d8a34d44c38e69111636ea762cbe717e6394c64f8c351e3a30ac6948d0d1a22303c1898ec51ca22cfc5a48a2913ea27e45868b15133a3a8c0988845025e39a47508f3f1e0e38b44458e0b1aba36ec5aa8ba5172e30bc8598aad175620ca751c9eb167e34a44fa89f91dc63a8c59f89eb1dc62ef410482751b7635746c48b9714122ccc8478b61185d3a8e6ed8eab1d662ef46ed8f111e7e32dc6528a8f056230bc6cf82b308e6323a762cd511f4a3ecc65283871e7e04c484750c39882430c4f58b3f193e30d478e8c2b161a3434688839d026204bc7348d171e7e38b44458787194a355c6dd8d51172e141c7d98ec5181e0de45e28edea187430c5098b15133a34d483e8ee31d8618246ab89fd0ba9430e627859f043e34bc6e08b710d12263c0078c0f1ca22fcc5fb8c13177a430c586833d1aae17540358ea31cea439a861cd51218608240638dbb172e261c72c8ead174e2a744798d8317562e9464585071885430e5f9899d1e7e329428390c3048e3ce2746cc23222a18a41ce8c45189215dc586899b219637646868c091d1a339459f89eb1e023e244f58b3f16922c3458a899d133629845318a6517b62b948208c2b193e2bbc61a8c611a8e205c16c84830f0e43447508b19181e38cc50191049f132b5c78e8c9f185630d463187571f12266c64f8c3518c61d5c78e8c2b138627ac5298d0d1a220e745da83690e9223247568d5121c227ac59f8b49161a2c544ce89992192410c87f8f05137238cc700884ea1c3313c10f8fb321c2087c5b88d2ea1c3303c84d89231e7e43846524f899f12444c4458c4f1cd6087c7858c0f16e22fec5fb800f182d3c06314839d188a31248658dd91a1a30247468ce513d62cfc5a491150aee2c3458a899d1336308c6208f0114c2298c5328a8715122a2c5468ae52082327c5778c3518a63f1c6304f0195ae3c7464f8c2b186a318c86e8c4f2192410c780857f0eae294c86490ff181e2e5c45d8313219e3ab2780cf051f1238cc700888aa1872ab403786989d8b1d5c5298dc5131e2fcc3448e5114520c2c7628e5d155e043486150e58eae0c4c8724ec39dc618244fe8e491d863c0470450e58afe294c41490ce991f130450a8a13191e2ac47574e87978a36326acc1e11ab211926d4ce25155a389a5d7c39d188a31242bb8c9f17b6294c8718c4f0eae2ad45598a89150e34346888bb506d21d245d78ead1aa232946d48d35026232f47ca4baf94a6374c8268dc4a10f421c67649e1993e2cbe61a8f12a20b313c5b891049c0339a450150dd8eae4372746cc23222a294c314839d188a31242bb899b219637647468f1d193e30d46318e01073a31146248577193e3c745298b0d162a26743ab857f19a6003c5fb90d7189e27a45a18b2f1a1a0e746228c490aee327c78e875714a615fc669800f17ee435c6278b4303562fb4634898f0d1230ac5868bb513c22dbc6078d351cd2222c6e48b97117642347568e270ed22eba4f0cc4517e23cda597cd9307ce222c2d386fb1cd23b8c69a8a031c923c1c5028b2f13c22c2a700cc411c021d5c61a8f1d1386294c6868d1106d223247568fb302be3a1c6528f3f16364392700d113189e2dd410f8d2e9d1b308c88a8a530c520e746228c490aee2c344ce899b219637646868ad714c2298c5328a8715122a345ed8ae52082327c5778c3518c23a34532899b14c64104577839d188a31242bb8c9f17b62a345458a89150e294c586899d1bb234345da8c5306d21d247568d511b52434c6278b75043e34ba746ce8d0eae327c6158a531a1a0e742bf8cd30d12263c0078bef17e62fdc29f8aad1e722574158908d1e3637345cb8c4f1942341c4f48b4321a6029c4458e95181e39a44148ee11d5a025c7004e8d98ea3a3458689e9168633b41f3888b1cd23b8c3048e489d1b313c5ba821f1a5d444e58689e91686364c1f3888b1ab339a46ac8ee29d0f294c59586891b89318e7d98a5f14ba41045774baf8bb6368286bc59f1da1380603b8e009b532f6c6158a8b1512303c608831316de36a486b8681188d435e5458a8717ce389c0378b6a9b5320a41f483df1b522e7c74883ca98a72ed43ab8a531bb234341ce8c45188215fc6698c9b0d12263c00787bd18a62fcc6348ead0a7e1da45568da71b3e2a6c79c51158c520e746228c490aee2c3458a899b1332432c6ec8d0d1812) (q (ReplayFast.packedGroup 6 0x3cfc8868b251be61a14568510d988a31242bb8c9f186a3cf45ae8f1d221a26bc4f68c45189215dc64f8c351e7a270c6868d111ab23fdc6a881ed194a3cfc69b9097169224da886cc4f1f36125c79b4ec5935e27b44fa89f7073a3114624857716ce33947628b49135e27b464f8c351e3a30ac1ce885d147e313c59e909f1fee425c2528d511e7e2d7478f8daf16e6303c1bc8d351a2e1e1c5e28ede9d8b3b1478e8c2b193e2cc45928b3d166a44346278c0f1aa2167c76b863d16ba3a1a762cec5094a443a762c39d188a31242bb89ed135e2d9c6728c9f186a31fc78e50dd93360e746228c490aee327c61a8c631e7a37646868d111882437476281431e3a0e746228c490aee327c5da908719ca129461e89ed073a31146248577193e3c746158e3516f62dcc6278c0f06f234d468b8787178a3b7a71acbb5186a0e7471a8d0d1a22376c7558bb502860e7479f8ca51d663ecc1eb849719721ebc0ac887118b238745f3908d1f4a3a3c6a885db183a3684647876917453b167628c9f186a3cf40a189af13da284c4fa89f913ee2c546868d111bb62ddc843877f107218846a88b1115e633241848f0d164e2c846c48275116e17547168cff161610e46b581a71b1a1d8c7378ec91d5620346478eb29e1b27d44fb8d0d1a22376c78688b3178a3632786ceab162226bc4f68f1d13ea27e46868d111e7e3acc6478b511b1222dc2ea8e6919fe2c2c6b581a70ee21be47868c2e99933e546524ec599ca1294762877f107218846528d5116222bcc7ca4ec593da31146248577193e3c7461590cf1d8a2dec5b98c4f181e0de469a8d170f0e2f1476f4ec5828630d46868d111bb638d479f8ca51f660f5c24b8cb910e242347888cb6a1bb26bc4cd8c45189215dc64f8c3518c63c746868d1121ba2ed43bf88390c4235447628b11135e27b450989f513f22c545938b211b1209d445b85d519923cfc67f8b0b194a35dc6de81a70cc21d8c7638e6e9d8b3b145bd8b77189e427c6724ec5828626bc6228c490aee327c6868d111bb634dc79f8ca51d5634346888f3f162226bc4f68f1d13ea27e47598c8f16a2362445b85d51cd233fc5858d771b7a069c47186f91e1a30ba86ecc451892266c2bb8c9f186a318c0a189af1e3a267462290dd199e3cda86ecce5213e313c5bd859f1dae1a4c60f84091999410e6808a530da61d5c821839d188a31242bb8c9f186a266c63187570da6294c78e8c2b1a1a344486e8cd30d12263c0078bf31c3e2c0c5fb8ec5176a1dfc41c8d51162226948728ce52112345484949a59a5227d44fc8ca51e7e09d46c48b5515a1410e6e08fe118821a240078c4f19862c0c5fb89e91d8a2ed48218a531b8206ac5f68c451ab63cda821cce521123564821803f1a2a303c5b9863d1a4a2d8c85d830b1f65410e78e8c2b208643247168c0f1aae2dcc31e89a497d70de45f58f0a934b35445ae8d24a127424c6074d15a1921a5c68a50938efe3944514863d062642cc84989a49a2b27a41bc8d351a2a3b7a872c6d30eae294c66981ab17da356c79b4ec5873a31146908f36a11f323c7594ec3a0fa1bf44228e6900a236043428e48a1e32c448864e8798fa1ebc6d64c7f98fe2d244d789ed073a31147fb90971aa23cfc5ae8f1f1696125c79b4c7f989e31fc79b509194b636c278fc15918762f9c2428fb313da27ec4fb8d0d1a220e7465285071e3e30bc3048ee3108a345c71e87871b562f1408685391dbe328475688852121425e5098131212e27626d4cc7f1f652d9e64f8c351e3a27d44fc908710ba28fc6278b6716ee2d746d7830517da356c7d94b679aa20cf45888ff716162c9c2ea8bb09fef0cf485c8b111bea04bc7fb50cf9e3a327c61ecb3d189e31fc79b4e359692050c4d789ed186a3c746948a1313ea27e46868d1102623ecc24b8c7f1696313c3d7815913b2316470e8be721623e9471a8b111aa12e8e2628eaca10f31146678f369e1b32847708aad1e1a313a667c4971ab6333c5a54d3793da31242bb8c9f1e3a1aec09891171b7a339437c8ee1189e2ebe6658f36a1c718a41ce8c4518a62b5c5318a651a7a41044f08c490aed410682089a31815314e7878c35193e31242bb50dd8aee3c7464f8c35189e437463150c393d23b8a746c9e920f94456611911514a618a41ce8c45189215dc586899b219637646868c091a22278474690c314a60e746228c490aee2c344cd8dd914c2298c5328a8715122a2c5468bdb15ca41046158c9f15de30d43ab8c61100203746728c5321c6313c5a18baf19da34dc6078ae1001233d46e24c538eae327c6158a53161a26741ce8c451882314c6e2800f03562fdc5f690d715c2313c6078b43210e34d2861cad71a523c7464f8c2b186a318c514875721861d5c1ce8c45189215dc64f8c351e3a270c5298b95161a37646868ba321c6313c4f48b43187a0e746228c490aee327c78e8a5321c6313c5a18ba314fa1d5c61589c3172a2c342bf8dc50d12263c0d58bed15c2303c69a8e6911161194323809b1b762e5c4c3908d1d5a433c2d1836717922d9c6d44c3d98823564323809b187a34dc69a8dbb1cd22e5c4c385f91d5a27d44fb8a531f66057c6e286891cba0b0480e8e86987b0e746228c490aee3c7452987571856303c570800919ea3712861cce516922cfc4f5814721861d5c1ce8c451892) (ReplayFast.packedGroup 6 0x2346d48b251c5e2e9464582530c32398c61d90b3217632845e28b6311c636b45da89451fbe36525b3d0dd0efe2d9a84bce491be93f8e35889511b522c9471786851ce141ce5468a8917261dc465080ff1cce058c6e64da98d6239a44a88b151dc23b8c0e68e71140228147378b291c5d44563a08fa6a087432c6ec8d0d0c520e746228ad72086314a87ad0cb184643d48658dd91a1a438c314839d188a44546248da8a01b403429f50f59bb234346888f4b2012322457d85771e5a2a5c5498c0921ea29845598ab517b632f464f8923186a1d647f69073189e3f8c57d857721ea327c5ed8dd91a1a30245498a971e5a34447a590091912298461a87591fda41cc6278ab3156a32f44918c2b139a2a3454490971ef643dc5308f2d15f615dc64f8c350eb23fb45598d0d1a22402455a8bdb1856273463c8c75220e3e844a08f4ca20f3cb457d8577193e30d43ac8fed1e96322465e82091cfa441c6078d0709ca2aba87bcce51a8e3ac46024f7b9e5a3fb449182090d762bec7bd8a2d14662bbc51b8f691fb62bec2bb90f714d23cb47f689ad0a163dc24d6c9ed167243dc0048dd91a1a40245378d110c520e744d689ed17921d1c2198a7d1bb229b4538834517ee2fbc5548de9136a36f43b88f7c935b3b4463a89411e9a23243db8d931a0e35dc4db8337135a1aca534c00918222f227bdcce51a8e3ac46024fe396ea3f8c6724fa181ba3dc2557ceb118093df64cf8ca0a0e715dc64f8c350eb22acc55a8cbd124604c45308dd91a1a34444f48b431dc63aa461782b3205a33947f1cd47172b3ac460250f5a12e37646868afb181218a41ce8ad721ea2bec2bb8d0d193e3c747de8bc71a223d0c09890ed189e248c35d8a6d14de29c45168c45172a27b42998fe31b7a26d48398b9514da29c453e8b7521ee3df40048e25155e37c425b8c46a0e73394839909b17423f0c5b88f7d155238945c08f371c523e841a286151ef543d679190f519ca294c6ec8d0d1f7a0e746228f370bfa29a40a38f571b8a263c56288cb1c5129a66ec8d0d1a223d0c4918bc5204d2b165368a7117022abc71250f594da29bc5388c4521ea3cda7d0ca7314de29c46198cc31f422f645348ac4a12f425c5308afb0aee327c61a87591ed23cb47f68ab31bb234346888f4b2012322455a8cbd12462f6c61589cd133628b45198aef146e2a5c5498c0915c63cb461a87591fda1aec8808eb118092b8e5718577193e30d43ac8cbd124604c46ec8d0d1a2227a45a18ee31d5230bc1598c051d62351c8168ce495c7313c57190f914a63cb457d8577193e30d43ac8fed161a34346888f4b2012322465e820914de43a473e8c75181e2ce48838ced1d62301287ccce51a8e3ac46024c7994a629bc87451079e96441c64450979bb234348048c090c522b5c57d85771bb2343464f8d111e86248c0988f1d18563cb47948f4b19122a5c549839d212e3cb47948b0d1bb234346888f43124604c410486bb1e3a30ac57d8577193e3d2c6448a73152e29bc549839d188a2e544f689af1be62e948678c4f1fc636f463c89ed1bb2343457d857714e629bc1ce8c451aee36f4442877120e632846728b7521f23b447258345176a330c51f4e4b96ea2bec2bb8a7314de28b41618ed1068a307c7258cc30812366c2978ead18fe2ce46078c1121fa3bfc62850f99bb2343462087b712823d5a63cc8850ee241cc6508ce516ea43dc78d824d0012307c2048c79135e2c3457d857721f22ce46088c4698f3310463c8bb5147d31e66d08c790a5e20447568ff71e61425e84b8dd91a1a34444f48b431dc23b8c7548097185e0acc5e2902d15bd425e6278f23212e339459f89eb1e3e051c6ab8b71181e0de45e28ede9aaf37646868f57167e294c5868d111e8609d449182091e3a30ac57d857714e629bc1ce8c4519d2190c6208d571aa229ac5da82271b763ab45cb8987181e3cdc2fe910d1f4129ae28389eb14a63c746158f370bfa37145e2868917d23b7c661848517420de46d58c0f14d63142886cdc519ea093278fc923178a409a84bca6d14de29c462290f51e6d355e3a48d56a1eb294c2fe815f21ea3712791ca371e453fde5a38c7e9fc72e5457d858310c233947ab8b751efa43dc0048cdf1fc543de5378c7d1da243da51fcd071b262e5c59c8c0f1822314263fcd9311763722867cb431dc63aa45028c2e9b5315dc61b8f6e96cf2ddc6078c1115c226245818d4b1b5e2d8c85d4ec5935e26744cd90371c61437655a8ab3197a34446528c8918ad3e464f6812f12a23e42821d0cb1bb23434314839d188a31242bb89e1222a30246118ad713360e746228c490aee327c61a8c631e7a3c7461589c31bb2410c4cd839d188a31242bb8c9f186a318c79e8f1d142627d44fb8dd91a1a34446ed89ed135e437476289af13da0e746228c490aee327c61a8f3d1e3a2ed45b38ce51b5212948678c7f073a311464f8c351e7a2ed48678b49135e27b478e8c2b10ba28fc6278ff71aa22d7484b8f3f1e3e36bc5b98c0f06f234d468b8787178a3b7a6d4c39d188a31242bb89ed135e2ed45b38ce5193e30d478e909f1b52313a762cec521e2354408e910d0f6e443c2528ce5175e313c7558ec3211e1aec0988d6b0df21d8c7708ef9212a2c8a886cc45189215dc64f8c351e7a26bc8788d5103da34a46868d11194a))) (q (q (ReplayFast.packedGroup 6 0x1aec3308b93155235dc4da853e98032aa4600853f194226d43b888e31ad53dfe63a8dcd1e9a25046728c051d6210b45e28feaa0fb2bec2bb8b99193e2f6c62789ed15f615dc6ec8d0d1732327c61a8759156634447a5900919122ad465e892302622f6c61589cd151a2a245438a611e5a302469a8c0f16e641f44f68b3d1efe3e0a83ecce520fa04c469a89ed0d7634346888f4b19122bec2bb8a6d14e229f46088bff1e9a2aa480689b516ce2f8283ecc7520fa40b284fcfdb14a62aa429f900d04a61c4453e8be9183e30fc6728cef13d6313c59e8ee31b8a2ef414a8d60a087432c6ec8d0d21ea30246118629073a31148218a6114c629945ed8c2b21c6266c624857713c2327c8208c3515de427c5bd8b7716e6313c6728c0f06f23e1468086d30eae30526e6c7b717263f947b84f359eb21eac64e4b938e823dc24d6d02d1eb30acc7ac5073966e41ca7bfc0971eee3b725f0cd6b061236f25ffc77f188e2ffc6e94b999bb234345378b99181218a41ce8c4515ae2f846ec8d0d1a223d0c0988f1d18562bec2bb8c9f1efe2dec5b98c4f1a6a303a7bfcf7f15f626b46ec8d0d1a223d2c5c98c88935b33944d78dd91a1a34447a58c89135a12948388f56935b27b46868d111e86248c35d8dbd110a2f147724f7f978e37646868d111e9632241ce8c451efe26b479a85f71b9a27b46868d111e86248c57d8a6f188a43ac851834519ca330c84d8fc319623cda6e6cc410f6e41c47ab4f359bb234346888f4b19123cd46868d111e8614cc35d8d6d1e96322457d84a51726339279ad0711ead2f867918be116f633bc3d08f3497c337646868d1115f615dc64f8f1d189e3c8c5298f43124604c485c8ce517c23cda85cc9e9167a3e0c04b8bc51dbd26b629989ed1bb234346888f430d76339c6de830920e23d5a7bfc9ed1bb234346888f4302622bec2bb8c9f1e3a313c7bf8b3d135a3392838ca15142641c2883cb49135e27b40988b3d13b23b8c7548a01185d2e4e50a8a1301022f3c0a78bcaa147428c5fb89891ab63cda4d6cdd91a1a344478e8c2b15f615dc64f8f4b188a3d446078c11179226246a58cb11e6d2d9e4f681310df23b845a2902c9f0b37a47c250739132342a666ca6514c64104577859f15ce2fdc4c48c1f058a10241a28e570d262fcc55a8a8d150e322c66685db10d603ac4a286211c4e41cc14a8aa91ac141ce72c863d1dfa2f243a38e5ea13f410c314839d188a312487a8c23213e2994531857713c2410457786d30eae305284fd043219637646868a610c520e746228c490aee278464f8c3521c6266c87a8c091846340484f90cb1bb23434314839d188a410c8718c490aee27844cd8d01135e2994531904115de2a345448a8721ea308c839885d0b3e2b9c349834517ee31f45f98bef13121ebc5b386bb179210cc3a38c8b133e2e946508df320f22c444d68c4096cf29945318dd91a1a27848208aef10ba167c5738c7d0f5e2fdc4c48c1f08120d145f7869317e626bc4f6899d151a2a24314839d188a2d9c5e484330e8e2e4c4d7899d133627345468a871bb23434314839d220e43746ce8d51162238bc5d28c8a972725444cf8ca10ee241e46b58c41061233343bf90dc96cf2994531904115de21742cf8ae7068a2fbc34989af13da27345468a890c520e745b38c751726343442e859f15ce31f43d789af133a266c4e68629073a19644a890b91aa2320486e8e311fbe2fdc4c48bdb185630446234b939b7a41e45c98c79194141ce8218bdb139a2ad45598a6514c6432c6ec8d0d21ea18a41ce8c4521c6266c624857713c2327c8208d01189e2bbc4d79073197a1aec0988d351f22050c63a90791b9a3282839c9af2086299453190cb1bb218a41ce8c45189215dc4f0904115de273487a8c2320e61aec0988d351f22050c63a90791b9a3282839d0731bb234344e68a6514c627848208aef191226bc4f6899d133618a41ce8c571fc637646868d11135e27b45468a8b150e18a41ce8ba902863e4459b8d351b5221140978ec5061243743bf8c9b19322c4484b8c2e9d8b26bc4f6899d133627344e88e469fc731d47f190791942373469a812f1c6233dc4a090dca13f33946f4899b1a0226bc4f68a6514c641045778c9f17b630ac4e68629073a427c627885d0b3e2b9c3498c7d0f5e2d9c63a8ec50d62254473590b9213635446078b5d0c7a3492762cdbd1d8a22142418bc51dc93df61478fa69bd310b47d349ad99823542534c6bb206a31845724aaf974a37ca883c7411c6131e62e1899ea1ef2aa47bdc40b1ac13f7e5ae81070eaa398c6d681511d5a06842128d709cc72e5c4958d71084a3ab2640cb5d173207b46404b6797e626bc4ce899b139a2a345438629073a322c5d282811aa22c447178df512a240d47234dcd846a2f6c6158a8d1512303c7c88ae1148600246a78dcca0f327b483c5097834e38ba7c8cbdb1856303c6088ae1216e26245b18d4b217541ce5308a6514c627848208aef193e30d483986bb206a31845725073935e27b44ce899b139a3764314839d188a41cc4d789ed139a3f8c6de8d771d8a1be40978f911df22c9430481bf212d41ce6209073166e34d46d48845206a391a839cbdb1856343460783130c7a30444d789ed0c520e740a190731b7a2d9c0a183130c7a26bc4f68a8d150e34341ce89511ce6) (ReplayFast.packedGroup 6 0x2acc5448a870da630244d98629073a31ac3ab894119ca27ac40b8e1318ea2f84344800f17d22fbc5fb8485211236ac17f81ed178a3ab46a88edf18f204a416c8ca11c7a3a940e48217210a2eec63950dd9cd637646868ad715ca18a41ce8c45189215dc64f8c3518c234446ed8eab1d662acc5ff89e11cce35ac6048c2321ba42ec7358dd91a1a2b5c314839d188a31242bb8c9f17b62ffc4f08e671ad632645ff8e6b1bb2343456b90dd15ca18a41ce8c45189215dc64f8c3518c227847338d6b184627a45bb8dd91a1a2b5c5598a8d15121b4c3148f911e3622643aa875718d62ddc6ec8d0d1a22376c7558eb30da626cc260839d17c21a2400781ab17de2c0c5f68cc1179235447b98bc506ce1d1c236899f1942148c1449059139e0bf48358c731d5e04844818ad91d2e385a82cc0a70eaa41640768e911cc606848154f1b98ea34d468e8e49108932666278b770da62fec5fb800f17c142ee6728f7d21763fac40b8d0d15ae18a43ab81290da634341ce8be10d12003c5f78b0318f2328429180a72052398c5da8b4a9c271b4c3bf904c98f32a345448c7896a72e2475f506b941e41ac5a98ea51c2535ae7358dd91a1a18a41ce8c45189215dc4f08e671812308c5ff8d6b0c520e746228f369ad72b5c5ed8ae5193e30d46308f6f1b6e35ac314839d188a308c6ec8d0d15ae2f6c6248577193e36dc5448a87193218a41ce8c45184631242bb8629073a31146ec8d0d15ae2f6c64f8db718562a2c5448f1b01ba444a78dcc4f0b3e3c6c5fb800f17c1326686e8c99161a2d0c7f18ced176a3a3a64ccc4f16ea32645fb8bfa9ad733946a382d91ad631046868d111bb62b5c5598cbd0c520e746228c490aee327c5ed8b3f169227ac6a390f3189e434c2cf8c1317ee3f7a826cdab209a2f8264cc00f17c13a3e5f0904d1ba5429600590a49b6f087c2bf8c4f188239c62748b0d136627a48518df496173c6473c869c9cdf283c7374e678c520e746228f3715ae298c5328f41a0822bba6f6c00f17d22fdc60981731bd935ae58689b31ad5434e6448173196d43ce16c8ea11a6a43ca889cb0d0eae3764686839d188a2d0c88990d31882303c2bf83131fc6372463f8d93172e3ab47a087691ccd3f8e58689b307ce169c7f18b0a9e832ed44b08ead10523d02815cead0ed23962733ce670dc5444e464911297372cfc4f78ee099033e546524fdf801e2f8285dc3190a2631ca82cc52320b13a0e5ba8e829d23029c1448d7099ab1d5c6694be18eae370a7c2c16716e243aa735cc871e9d43ce5868b15133a0b642418ea1140643ca81ec4e9207a3a7402b4c9b82861dfc5a54ec596ea3b445fb91029c0b3814717812e97ff2ffc6ec8d0d21c63b14314839d188a3cda762cbff0c520e746228c490aee308c5728c9f186a31847628dd91a1a2b5c5598cbd1bb2343456b899b0c520e746228c490aee27846808c23136630244f68c9b133637646868629073a3114624857713c234044f68ad71a22322462b8c9f186a2994531904115de2f6c6158a8b150e308c4d98c090cb21ac44a880571cd63e146a88be112a23e143588e690cb227b42bb8cd51a6a339460790a31d212f866278be11a1a2b5c5328629073a3114624857713c2298c8208aef10ba38dc5ed8c2b1336340461189b3217631d42748e9d163a2c947ef874113a6273c86e8c811736059c8154fdf90ba2dec5ae8d0d17b630ac5458a870c5231ac2cf90ab19021a4c1a28c7d21ba38645f38cc30f5e3f7c6078c110c7a31447388b6513fe36da5f0cce51bd22f8484d8b25181e38bc0b38ba509d20d548558c41185e307c28b8b911d1d326e81a8cf719ca250486e4ec595ca15dc64f8c3518c23dbc4cd857713c2340458689b3220219644a88e2f06aa3922878d0f11aa1316e36c8a0d18b630ba6fbc9b31d3a37dc49d86d9141a39c2852c9b3162237dc58585d5214a2ec27f1c3551c91436e69a90da9f871dfc6d54e8f954a3aea85dc85d16f633843d78cc09d2318f45bb8dd91aa22d746228c41028620e46d68159060a2f9c7488db116ca304485d4c978812367c64b8ded804237b2670cc7d19c229040108e8ea14734747244e83979200244c48c7d19c229040108e829a3b13a44d98a0d1a393e164d9800b162238ba5b3c143216621c46924fcf93da03dc7e74db7970e36da81ac42d20692f864f68817085a3b7266acb3d13da205c2168edd19aa40d2806cc8717b92ffe6eb8c2b190e300a6b5c4e9161530066d98db70b1a296a702c9ed1aee36f419986f91c0a345c7704ac9990e2f7253acc5919f53f8624b805907ae2dec7f0859f17f629d41a28c331cba2b242c44f7f9a5230c456b8d0d1bb2321c7a749d1936208ec4e8507d941e380a87acb7321e9427e61f8d6093af36f44eb8edc97332ed43108ca716a23272536cb7f193a05b4821c01d1fcd43d631e8d24a1972dd45204c239846432c6ec8d0d1a22302487a9043145a29c45378a3314da28dc57d8f4b15de15dc6448b99150e2a345598ab517b632f464f8131186a1d647b4909f1bb22e6483e89ed14c22bec2bb8d0d193e30d43ac8ab31a223d2c8048c89156a32f449186bb139a2a345448a871e5a3024314839d1efe2dec4f68d0d1a223d2c6448cbd0d763cb4537893321d61a4c60f8bf3090a30043bf8daa98033d3460089ed197a)) (q (ReplayFast.packedGroup 6 0x297c749809b1b762e5c585852317c2328434480ff1ca22fbc85988071d9a373a585cb0d1366311458589f513ee37646868d1106aa3cfc4598bc51b193cfe6ed8f111e7e30bc5478cb69d272d0c5d48b0d18d6285450989fb13ea34346888ddb1366272c7498b1b1b2624ec79f8bb501c601fc7558d51211e3acc62d8b79171a31cc5d2835517e230bc3408aab0cd23afa595d0dd17c21a240d58b2b17da3ab45708c7f181e191c7508d349a2b2d0c5868999028e345463f8dc91dba26e404b8b9b109d3a867508110a17727b47528e050c520e746228c490aee3dfc6958cd712de278485d4ccf90f612946bb4cad9ab626245818b77092e26cc0a18cad199e34946a88bb51626002c63850dd9366416478890dd1be542ee52f8a5d20822bbc314839d188a31242bb8a611bb2343456b8c9f186a3c7460489cb184642ec6118c6b0c520e746228c490aee29846ec8d0d15ae327c61a8a5f14ba41045778f1d1366384c6358c45222231ac64f8c3513ea27e46ec89b31ad63c746158a15142637646868d111bb6272c6528b0d18d637646868d111366272c6f98f7506aa29d2652cf3f1d563acc63989d1095232926b5d08b0286333c6568d6aa223310411d84e91a3a3c6472482f49c27313c665908b161a384c52f8a5d2082444457750bb99ca42ec63589cb188a3e5c845903b092e37644fc89f5214a354459e8b4918d60f5c6868d11136631140a190b7135639cc8588c9b0f5e21c484689cf026227648838ee313ce2e4445e8ec0939f376c7888cb6a177313c85d8a15142637646868d111bb626cc4cc8b0d167e160c81f8f111d563acc63991191aee21ec4349058a177422c71ec3d7092e167c42e90ab068a39645d38c6b13f627dc6ec89b3188a359c65080ff188208ec2748f1912763a745898f9a9acf03dc3b88fcf1ace38f432c5119967e015c74a8c7f2232372281dcc41047613a478c90a3a1460bd2760cbbd1d8139ce43d84a51e3235dc739869ca1632cf45a490591e2204c485889d8a16f27e44fa90a51aa220e40a18c6b13f626cc6fb8ba506aa42dc7e78ca101fe2d2c81d87aea16f392432c5089a0b242247884f9796922c342c18f971d26015a709cc41047613a45854d6b976a35447b98b1118e331c46ae49d1961a26cc430887b1d26015c6bb4b9b9cd22e6a582cc9b160a2f8278ac15f1e29416662b8ca4a01b2c346f94e05990e375c6018c2a9f2f26cc4f68dbd0ec61be458a8b3d1c0a3e5a81ec9b320793a9675290e31a1a37644d38c0d1a7a40348204d7d842e35f2733ca0d1c053a96314839d188a31242bb8ea513c2399c82c89d10da635ac5bd8bfb17ee003c5f05043993a2d047738d4d208542164b2888f1c4d35ae82c8ea50c520e746228c490aee278473389d10da630246438c23136635ac098908520b23a94314839d188a31242bb89e11cce27443698c09190e37646888d6b0c663cdc56b8a8715122acc5ed8e131856327c61a8c4f216e42ec85b8ea50c520e746228f3713a231242bb89e11cce41646118d6b1efe2b9c588800b15ae2f6c6158a871512384c55987570da630246888577139e274c7c88b1100162b5c5d482750c6618a459b88991b2e2b6458f90c1176a25146538ead08da100c44d8713179e31da860c13113d241cc5de86d321813e46607863d1f22274c4f486d304ea248c59e828f1dbe32046528b990eae21c48468ea897332d2c3108b99193a100c0b68fe69f232dcc7c88ce4a17735445ae883921761b4c82250bb99ca3df464090bb0f5e33d45f050bba1ea33045a58c0f16fe2e5c495889906f2327456c87131d5942166208f3715ae2f6c6158c9f189e3f345898d35181e43d43d78cf517c142de7528629073a311479b8ad717b630ac4e88c490aee27847339059184631ac3698c09190e42dc6b5504596ee33043d78cf517c143066e1800f160631a486050b793d215dc49181311eea34d45ae8c0f216e41146724ae795ca30dc6304aa1954235825b3c44f187636b24e8c629073a311462485771d4a27844cd8d0113da30246438c231ad61aec4e88c2318d618a41ce8c45189215dc75289e11336340482c8e671812321c6b5814316ce2dec2cf8ae718fa1ebc6608f7496cf31ac6ec89b302621aec314839d188a3cdc56b8bdb1856327c6278d351f9e3dd46078ca116ba2d9a4e8cc4113a22b9464f8c3518c138564818e1496cf2dcc31e831316cd41667528629073a311482c8629073a31147528c09190e308c6b58c490aee327c61a8f6f203631045ed8c2b210a278473389232176313c78d8bbaa0b33cdc56b4f1b8afe435c5fb800f17c1325e204857f0a2e325c09b8d629933152c5c68db0a17715dc64f8c35124604c469a8c0f177615fc570800919ea2f825ddcce51a8e3e9a842c629073a3114624857713c2266c35d8d0115ca327c61a8f6f2202318253acb0d1be62e944f68131168634d458d8ee3181e21845de8ae115a200241ca8a749d4b34346ec8c871e9d42264d98df321bb0d545684d6b9ad6438c6868dd9134e30348068bffa08234f2735cb9d167a3fd286dcbe318253a4e68b8e951d2626645a190da9e2b087c2cf8b751e2935ae314839d188a3cdc6b58e6b1bb23434314839d188a31242bb89e11cce308c5ff8ae5193e30d463090dd1a1a2b5c6888ddb1d563acc2bb8c9f17b6) (ReplayFast.packedGroup 6 0x40d461a87591c0a30947968c2315ce3764686900915ae2f6c8008fed1e46313a573cc87215d3c8e0988a97152627a48768cc5219f26cc58690cf1be53eb659a8fac9d4b38146118ea51e4626c44e68f491e861aec7a58c891a523cb44f68ae71462333c8388f4c95cf27347a48f4b191228545098ae6996b1d2c65e4d4d96823534773801d19693a967528a6115ae34346ec8dd720c630aa752d035186a1d647528e05146628b45778f2d15f628dc61190011ed21aec7ed89b1198a42bc6438dd91b7a343480489b113c2339a6decce513e63ddc2998dbc93c3309443d89411e9933167968cc51d623012662c9bf13821aca841c5e1210540d67028afb0aee327a81bc50b206d40067028c251e9632248008ad71a1a376464390ae9d4b38146128f4b15f615dc5198a2d15de3cb451b8c231d4a37646868c0915ae29845598ab5191232f464f86bb186a1d647b48fdb206a37646868afb0aee2b5c64f8c350eb230947a5900919122acc55a8cbd0d7629847968cc51d62301281acce5180a40d47584cc593da26cc67b89411e9936be6628dae95cf053c5e58081179d3a9664390ae93af27cc21689d6a01f2dec8074e058c520e746228e05156a3a9456b8c53189215dc64f8c3515ce27844e38c631d56340478e8cfd189e3f8479e8b0d1812321c61189b313f627d478a8e9d1c0a2ad47528ad71e3a18a41ce8c45189215dc64f8cfd189e271c4f08c3518c6167c5738eab1a02087c21e8ded1b853a7662084e91d3a37d449d86d9141a392278acc6b184533f66118e0519fa2ad47528ad70c520e746228c53189215dc64f8c3515ce27844e38eab1a023c544f58c63087a30246438dd91a2227d44fc8ab11efe42946a88d1d087a3c744fd89f5138a270c5868db7219239c40a38c4121ba11841ca90df1bee01645d28dc30d12003c72e8c69217d347679e84970da6348462084e91a3a428c6358f1900b20f746e18ad11af21a22690cb5d0da6125c21e88391a421ebc0ac830510e233d45f38e1f1b8e42345828a991d9e22f45c88db29b8f294c6e350df94a6141c86f8dc69e2b3a947028629073a311455a8ad7189215dc4f089c71d5634045738c9f186a318c78e8c0919ca3c547528e050c520e746228ab515ae314c624857713c2271c7558d011812339457387b3193e30d46318c871bb2308c4d989f513f232bc7528e050c520e746228ab515ae314c624857713c2271c7558d0118122b9c64f8c3518c6321c78e8c2b1386308c6db8fe315822d0c5868b97070e37246dd8c0f013634d47508646995f3cf424b86d316ee32bc4c48b031a4234946568bb516ba43c46204f159e2a313a755c9ed15ce381455a8ea515ae271c314839d188a314c624857713c2327c61a8c631812321c6ec8c2313663c744fd89c313ee344467e8f7f1d560f5c02c8e3d0c520e746118f7f1c0a3a946888c09156a2b5c6228c531892321c2bb8c9f138e278461a8c6315ce37644d98f1d13f627d44fc89f71bb6313c66889ed13862c344e883c721b9334679e8cd1195a184c47d8c411d5a328410b8d669c7b339471e89ed138631147cb8f3d2076125c6ec89f513f242946a8805907ae27b44d98c45028642dc41c89ab169639cc4388d79216138f66278e3d1e7a2c3481e8583223231046de8fcf217622146508fc911f61f646e58b971a9e3792755cc6b1845376e5738e05156a3a9456b89c70c520e746228c53189215dc4f08c9f186a318c6048c871bb2308c4d98d111bb63aac3d98e8316ea310466f823b00121a044c48c7d160629045de90851fb23cf424b885d1a4a2d2c5ae8bb521e13f6627489b3161a3f64717908f06060f146c04beb966a2faa573cea50c520e746228e05156a2b5c624857713862b9a864cb3f13d62d245868b151fc643246e48c7f1372213c3608e391cd23c245018e089583016421e8dc30d122b0472e4bd798062f5a752cd0d1bb2321c7a7503d961a160c81e4e059c0a3a946ec90e31a193a967528a5d14be381469e9041190e2f7285dcba701fe359c6504e059d4a18a41ce8c45189215dc7028dd91a1a27844cd90bb1a02298456b8c9f14be29748208aef1e3a302484589eb13d2339478a8c4ea117308c6358ea50c520e746228c490aee38146ec8d0d13c2266c85d8d0114c22b5c64f8c3514be29748208aef1e3a30246888d2b19ae25bc4d98f7f2116308c6358ea50c520e746228e051bb234345308ad713f627d44d98b0d1cf218a41ce8c45184638147528a5f14ba31242bb8dd91a1a27848208aef14c22b5c64f8f1d133642ec6808db718123dfc5958c4f0b3e2f8400781ab17ee43646094e79988213a473c869d0db22834706508ba116125c3698eb30da627d44fc8dd9214a354441c8d210f5e33d45f04eb3988213a47598b1316223e6c6a88c4f216a33948518f1907ba2f84858800f03da2c0c6904eb389d228545098dd91a1a34446ed89b3188a3f3473c8f110d3a3aac78c8eb307ba31cc4349058a16b057c6578b7721692cae1ce8c450aee327c78e8db7161a31ac4fd89f51bb2343468889cb16863f8c5958b491bee43cc5d28f731a2a42241ca8be10d12263c0078e5317ce31a46d0876914b62dac3fd8e6096573f8c5a1839d188a15dc64f8f1d1b6e2c341eb8c2b1bb2343468889cb19ca057c5958fe316862c3463583d71bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8262bca8d150e294c3bb49a39846268c62b857f186232cc75482b10e02367c2048be917c1268e6958f27184630c42c38ea719663ffc1048c93156a2acc5458a8714ca298c53089a30afe308c6188cb31d520ac43808d9f08122fa45f049a39c422bbc5ab8ddd0d26150c277846f208220845b58ba5117a30a454c8f950e023cec61a8c9f1ba215dc64e8c49171a32646228b6916262d747da8db51fda30e42228fa1168631fc6264dd19a563ffc55a8ab317862d3c2058d611ba2279c78182b318722dd47da4f3b9862324c7bc4fff9f962ad45598cbd1911315e6188c9315122a1c5328a631c421ad46d54d1999a629e46b04d019a7e34027dcccc718aa161a86ac9c1137e1d5486a8b1d161a3ee468c4f4f990e3d3a617cd111966308c5488c2e9f9734447e58c2318ae32ca612cf271ed1335e4b78f278eb230d47938d2b19ad34466888d0d1bb2309479d8ffea03f407c61149a1934226744a989a31d95365e62a8c939476324c6114b39988a2ce46cb4fd7934e30345ff4b39967234fc68089ed1fae311428581071eca2ce469f8d01161a44044d789511c5e311435d90ef18463d3c6438c410d0a2b6a7b2c9531eca06247a78dd7189233946438c2b0aee310464f8c4f18221d544b88d0707ce169c71b8e411c8a35c467f8851092a289c85e8eec9a0f43546838b1d1f72190467f8d7309923f92608cb75181e304411e91031cf62fdc5ac4b39988a2ce46cbcc490aee2b946308c9f18692ce65d48d3f1a0227b47eb8c450a16041c59c8fd7188a31246cb8d3f1a022c34285910100ae3a5486a8c45189215dc64f8dd718563b146274d9799ca3d3a59ccf6503123d3c6eb8c4919ca30ac2bb8c9f189e3b1459c875512e2365c1f385a71c6e38ec7228d7119fe2b644928fe50a823bd26cbcd0721aa2c746cb86411cda37fc36b80e49bff33fc6b980391bfe40dc7f283ab13b6150422d81bd144a3bb2762cc0f182208f47624ed185621284768817318dd3f5e6228fd71e3a3d9c7524f1d988a31242bb8f1c9faf3f5c62290ed188a31242bb8c9f186a3de27ebcc490aee3f5c5744b9d8c122b6a876cd3f1a0243b45728c490aee2e72876cb4321da26bc6d49100a1db041c2858d3f13d23d94876817f03123d3c4228e69190e3914358888b18823f942648d069e3b327c61a8eb915d136a64f48da89e4b3c947894dc9980631246724f67988a31242bb8c9f186a3de25cecc61193e30d2752cc451bae30ac7528dd916862e7469f8d011ece372469f8d01188a375c6158f67189215dc78e8df91a7e34045a189e9173a34d47718ba7177a2c344d791010a16303c4a8805715c238bc74a8009174a364c7448c59176a2b9a5d3cc9f186a31845724df999ca300a6e4c9531eca43b40bf8f4f189221147348ce50aee38dc723888b0a66142c0c48dc91a0e37e458e8b0f176a2e9c6a882811b2e30446078b6f220639ec6348b5b1b41365e3aa8d969e3b211473486b12202391a573ccfb16b6368a752cc871e9d38165478c26984718a41ce8c231c0a2bec79685771d4a2b9c78e8c9f206a343c79485fd19e63cb47948f4b146227347a48f43124604c485c4cf3989e2dec3d08cf29e972bec2bb8c9f139a3d247a58f1d185629bc5bb8d5b0012262463e8d4b19de32c47a88c0ea0cb41946274d0fa06a2bec2bb8c9f139a3d247a188b31e9632245168d0f1e7637646868f1d1a52271c4e28f2d188a27dc51890cf0bfa313c5388a6f0c86145c86d8dc294e3310453890711ead29c61ee88c915d527de4e68f491e861ca45168d0f1e76376478e8d2913f6271c4e289f714de29c462290cf189e2dd45ef8c410bfa057c5f8901b00122f1c7458d550b12170c6505035988a3cda573cae714c22b5c6868dd9190e300c6158dd695cf2b9c81a8c350eb238146128f4b1d4a2bec5378629073a30246438dd91a1a402456b8a8715122acc55a8bdb191240041a390af19ca3d8c4f58923026230947a58c89152e2a4c59e8fe91e9a3cd45394f639ec62dec67787a1183e2fdc63e8485120e1ebc5658d2d178a2ef40e08c9d1ba22d046d58d9d19f129ce6858bc5012e3b7a7f4cafb0aee3cb47f48f711cd542be7028c09190e3764800813115ce3a945378b77215e343456b9009184a27a45bb8bdb18563d2c6448ab515f615dc5398a9714de2a4c4d69073181e304457089891a9639fc5ec8c5101460bf477d50af9ec633bc3d08bf7001e26245e484331b853856090873b1c2930266048d0d1bb242ba7b8c28f1ee13ff65078ffca13b13048628ce31562427250ccce316a22f2c86284031431416e29188b3178a416c8164ae795ce298456b8d0d1bb2321c6018c2b1bad2f7e5ba8ed117be2fc2573d035186a1d647028f2d1fda3a945739035186a1d647028c251e5a2bec61190011466321c6ec8d0d2012331461a87591e5a2bec6678c4719c9331663a8ccf19ca33147d089411e99331680d8cc51bae30ac796863304122bec2bb8e7d181e43ec58e8fb9180a1d547584a339bae300c6154c4794de3b445fb898916ea190c623843319e5267e048899ea0b7413c6ca905b1795333e4918d471d623012791c8011729433e0988a97152627a487690cf0d652b9e5738a6115ae34346ec8c87180630ac6eb50058bfa370a7b1d035189e3d8c5ed9005190d42be64390ae95cf) (q (ReplayFast.packedGroup 6 0x327c2bb8c4917c232247ff8cab0f563f2c5548a531862327c2bb8c4917c2308c6448fff12462ad45598a8d150e327451e898f17e6315c29f8ba5178a25045768b411a062f3c5e58ffd18ba2b6c1ca8eca99572bdc65586a51ebe3172655c95313662c54862894115d9431655a8ab3193a2d0483e816d179e431283ec9eb16923ffc4918ab51566340c76f8bcf01f641f45e54aa187de3aa25f0cc3119262a345438a6514c62f845508c9f0aee2bdc5298aa90a7e094c5f48a3d1cc92a866118c310b0e2a847538a6514c630d479d89a118162bbc655821f209932ae5328c351e7626845318c0b1a7a2bbc6118c310b0e2a847538fff0262324c5ed8c4f13d232ac369857f1ede2d0c7718adb140a39043d58eca9957308c618858715423a9c5328f3b1342298c605904d15dd2a866188c2315422b6a735c577193e30d47ff89231862324c6168bdb14c22f148168ce51efa39aa550cbe11542308c6598c31192634ec5468a8714ca298c754840b1956294c554853f04a61c447328c3f12a6358404387011a3132ae5f08c31184632cc754840b154234ec5328a6315ee35042bb8c5d193e30d479d89a118162bbc6558d490e022e1c1588d6114f22f92655cfcb14ca30d479d89a114c6302c69e8b11034e2bbc69f8b5519123ffc13a87291862324c5ed89cd156a2acc530851116b2329c6558c4f0efa091c7b2821f15ca2f2c60f8bf718c22f3c162800f0bc230645668443014e04846b28d7d20a232ea7b0cfcb1e4e34ac0c78a0d186232247ff82750832324c55a8ab314ca298c5aa846d0a223d841e18ca70ed618244d98b0f193a254c69e8e2120821a4c79d8fed18722dfc8124e199c322d4a5f0cfcb154230c46118c8919663ffc69d8ab515662b6c7548a0d17c22ef438083ef217a32725f0cc23186232cc754840b17c230c46118cb31d522b6c5508dd11f963c9c6118c310b0e2f847538adb13fe32cc7548aa119123ffc4918c93156a2acc5328a6314c22e1c6b08bc514f22aa46cd82b1104a38845778c21059e41041718f3b170630d46d18c9f05de15dc7f68c491f42341c62e8acd15da038c82d4d9b954230c46498a6514c62f947108c21059e0b8c5c18d9a9ba337444a98d71149229145218a7712a629e45548cd3001e2c0c5fb8f651696390253bcd61058a2fa46e14d719ae229dc53c8aa90eae257488180631bde2f8c3ab8ab514c21b4c66986891866393c72c85890c7a24ac76c82fd1df92f8e720821f17c63d926b8c95313fe2a846b082c50a86307c5f48e1917e62e1462b87571eca35c47204dd19f963c9c6118c310b0e3a9c6448fff1166324c5328a6314c2388457786930a8611bc8208f3b178a30d464f85771892351462e88ab07ba14442368dd11af640b47b88aeca17b2d3c78190bd1316377a68ccc7b1d952f8e5f18cd2a2071d5c4a98c1f17d23d9466986d31c812f962bf87571b3e2f946694b879862324c5328a63170d2f865f09102970f0b1441a8e6518d22e1a881cfcb1862308c56d8ab5156632246598ea90f5632745a78a0d15423ffc69d8bdb14ca298c8818fcb141a32247ff8ab5156631246a28c5d11563d843b587ab1939440e2bb8c9f186a3cec4d08c0b15de34f463d8f0308161d5c8818bbd0566307c5fb8c4f058a003c10f8d189bbf3174620504d95122a1c8264a9d96f63b4a64acb1100163bb24d1cfff156a2acc444904f1fcd3bb65a8880920452e1e2bf8db58562367a5f0cc3119262a245438a6514c636ac2b08cf516ae15fc5f04aa1954236d45c38a531dda268c5468a8b150e2aa47658ba516d632543bb4ecb9f9634ac55a8ab31862308c6448c9d169e254c6598ea91ffe04c46498ecb177a091c7818e4d13be278c3ab8c150da637cc5928b0d1dc630e47b74ecb9f962aa455a8ab31862308c6448c9d19663aa47658aa9169e294c6188c2319663aa47ff8bdb151a2a1c1628543183e2fcc29f8d731c9a35141598577193e313c3dc821f18253b2e2058d60954336d45c38a531862308c6598ea915162a1c5c683ef15522a84529882119ea28f2550cdb116d22a8460d8f7a95431a445508d23147930460a38c10947b371451e8af09b6b3f2c5c38c31184632cc7768ea9134632246498ab515662a2c5438a6514c638845778b571d02150c2779041104202c479d8b6b186a2e9464f85771a8a35cc64e8b8d1b622da4550c3ef15522a846da4d7394a63ffc5468a87169e1dac7268aa90a7d2e1e77689ff134630c46498a8b150e29945318b87184630c44d18eed13fe35cc2f786930e06263c6598ea915162a2453089530eae25747658e4117f63d9410f8b7115362a746ef8da719b12e1e5ab8c2110420b8c5c34e419ffe30c46498d3b1c822d646a28d490aee26cc1aa8c9f1be630d45868f6e96b31a1409889e90c123b8c5938b251cf73c0c4f18df2a2073ffc5ed8b4f1c9a2ef41598f65189d35ce5458a871c322f9c5c3cb8716d542f60c78e4c9ddb30c456d8c22944f3f2c644902d1ffe2ad45598d4515ee17ac82d4e419a5630c46498c391c823dba6b8c6d31b8539066958fff17b629945318c39189e3cec64f89a1181615dc7208d3c9c8b3c9c7ff89231862324c5308f6f186a2bb46088feb1e5530467938a61182139066a2901b15ed341e0a3902698230a3c7954f65843e167c6094ecb8da6) (ReplayFast.packedGroup 6 0x8245308b29182a3f2c6958ab5156630c46118c891ec232747ff8a6514c630d461c8c9f0aee31246228adb140a18246a2854b0c42194462e8c4d1eba3c9c7ff820914c22e4c7f68b0f18fd3d764d08c0b1a7a26bc7ae4b299a023cec61a8c39193e15dc6248c4514022e746a2854b0c42194462e8fed189a2c447d08c7e940330945328a6312a63f6c69e4c1594ca3cec4d08a63181634f46118bdb182a299479d89a114c6302c69e89af1ffe30c44f88adb140a28046f98b2913b130566278c9f143e15da7b0cd2b17c2308c6128a6514c63d846958bb5182a327c2bb8c211f9630c45da8c231912361c56d4c219872287a7b0c9531a7a41047ed8f3b187227c450e4c57956a2acc44489631fcd28765a28fff026230c477182b315b5287e5f08f3b1a02308c6188c930b0e2c8475390a9143e3dba854c9af18923ffc3bf81ed1a8a42a462e4a1f9ffe1aec6188c9314c244047d34b219e762f8467b8d00934727b44d78fff0d7635da67bc9ed135e3ffc35d8c311926298467b8fa6982b3f2c6188c2319122f6c6278d8715b52f867e58c31184632245ed8ab5156629945318be1176a305461a8f3b1342302c69e89a3193a2c846278adb1b0f2d147ff8347156a2acc5a782b31b72361c50f8bcf1796287477cc9e91df12c866188c231642278e65982471d512c866188c23182a30d45328f3b1342298c6058aef043e32cc75487b91826307c5fb82c5001e2c824d1cc311846268c56d49a994ca3cec4d08a63181634f45da8fff041230c46498a610c423dbc5868b4319da3e9a4d1cc23182a2f6c4d189a913c6308c60a8c3119663aa41f78a65186a3cec4d08a6318162bbc10f87b91826307c5fb82c5001e2c824f1c9e9189d268e6188c2319663aa45328c15186a3cec4d08a6318162bbc5ed89a30c12278c62749a3940a30c46118cb31d520fbc60a8c3517c22a3454389a314a62aa462b853f0816427a4d1ca051862308c6598ea914ca305461a8f3b1342298c6058d3d17c23ffc6498d3b134626cc7b049a39f962f6c60a8a65186a3cec4d08a6318162bbc6188c2313c6313c5e18be11912161c69d8d4915ee11cc7358ea6a13f427c3884c5794ca3cec4d08a63181634f44d98fff1862324c69d8f619ec2299479d89a114c6302c69e8bb51ffe09d46188c930b0e26cc7018f6f059604747538a3d18b93d867018c410c423dba701cb0d1be5278e3ab83ef043e3dac60f8bf7058a003c7bd49a9986232cc75483ef14ca30d479d89a114c6302c5778bdb1352299479d89a114c6302c69e8fff02623b8c77c8b2513c6281c6f949a9989e087c5be87b91dae307c5fb82c5001e299479d89a114c6302c5778b218eae3dee6698a791ef53be658a81311dc63be45938b21039a3c0c4d48e02982b3f2c64f857717c230c46118c891926161c55a8ab314ca298c60a8e8101623d845548c5713463a9c61086a51ae63272610cc2318623d845298a631926299460a8e8101622aa462b8c2105c638844c78be115b627fc5c2815515e1268e7e58f271a56298c6188c9314ca305474080b11ec22aa462b8ba514a62a34543853f15de410479d8e210a86263c6ee8c9f0aee31245f08bb5184632247ff834704ea2ad455989a31f963c9c5548c31193e15dc6248bb5184632246598c9314c22f0c5508d61178a40b45768f7117123174037840b1531268e64e89a31ae631745a88eed164a2c3c6dc8fed17fa2b6c15987a1187135ce5d28be11862308c2c3806f026e30a46b98d4497133c9c7ff88b3156a2acc530846d1ffa2f2c6028bcf1f1a3ac27b0cfcb1e4e298c5328c1515de41046188c931c421bc464f8577189231145f08bb5184632247ff88b30b0e2ad45598a6115ee3d845668b891f963c9c64f857715ee298c5328c1515de41046248be119123ffc4918ab5156629843d58c9d178a25045768b41199e340c7f68bcf03da2f2c7fe8c5c97133a9c5c485231d7a32742a586210ca231747f68c4d08da3e843fb8d8e97133f2c7938c31193e15dc6a28c4914ca298c6498c151c421bc47b08acd15ee2bbc8208c2117c232247ff8ab5156629841ee8b8907ba31145da8fff11662ad455989a3209e2f2c5e7873b154a335c79383dd1ffe22cc3948a6102421cec83d8fa11af92a965528d8c971332745c4811d1fda3e846678a2715d93af67938523176a3ffc4598ab5156629844d1904f17962f3c39d8d951b1a3e842368fed10723172552c46d18b93d860488c789afb301475a8eb102a2029c6be8c4c9713308c6598aa105c630c42c38c5d17123d846148aa517163af260acc231862327c2bb8cb3151a2a1c60a8fcb1a56254c4d98c231862161c6558ea7162a327c2bb8c49188a2f845da8c8919663ffc1a3827519262ad45598cdb1f96254c4d98c231862161c6558ea7162a327c2bb8c4917c22ed46448fff04ea248c5e18bc5205a2bb4683907d164e2c94722811d18ba002c8114cdb993a431464a89a3209e2bb462e8bcb179e336c6188c2319662a3c7544cdb98522d3c1aa8e4d1d521dac159895d1a8a04dc41c858d1da2313461c861b1ede2d1c6c24c1595ee1d5c5298aa9182a14fc2bf86190e22351461f8cdb151e3aa266dcaa912a6308c6598c311926161c6148cdb0d0a102c7658aa11ac128f61aa8b1108da2d546534aa198622a82655cfcb12a6))) (q (q (ReplayFast.packedGroup 6 0x290442e89af18fa1ebc7bb8c9518ba33045ae8d451a4a43d42f5892b15f23f345848c4c9eef308c618858720823a9c5ab8a1d14d230d44f68bc51cd63a044c484a515da2f2441a89e315ee1d1c5548d6096af30c46118a1d14d230d42c390411d4e27b45e28e6b1d0220d44f18cb316ae30c4611858720823a9c4f68fff0d7626c443d8d7696af2d5c57b4f2b8ed636e25abcaa9186235842058ea8a1533ea45664e6b9ffe248c5988b7515da12947734e819862308c50e89e3192629945318bf714823a02820cfcb208229a461a8c891ffe248c55a8ab312821eac7358aeca0833c9c5348c3514ca298c53090411e4e29a461a8a89150e29848548f271862308c50e89e3192629945318a6118fa2d5c520894116f63caa854c5611b5642a44a08f2aa08334f48208f7712822bb2795caed0b0610b47954a69943a30c46118c930b0e2a245438a6514c63cec4d08c0b15de34f44f18a6920f23dbc42e8a9d18fa158488a8ea7215236aa534ca651e7626845318c0b1a7a3ffc6188c9314c229a288acc311926298488a50799862324c530850b1f4d28766958a1d18723cec5f08d0113da34ac83c8a1d18723cec6188bdb189e327c2bb8be11a02308c2c390111a563f2c6118cb3156a2acc6188c8920f232745ed8a1d189e327c2bb8c491542299461c8f3b1342298c6058d3d17c234044d78aef1ec2161c5c690c513ae3ffc378823917ce31a44da8aaf19f5275e4eb8c31151a2a2407f8bad01763aa24ebcacd11c61eac75350119a8a404486289d70f6e3a9a862cfcb186232245328f3b1342298c6058d3d135e3ffc35d8c9314c235dc6f4902d15d941e66188c2320f22b6a83fcb4710c241fa808cd2b14ca287461c8f3b1342298c6058d3d17b6313c64f857718923d845468a8b150e2e94274833d15ee31748088c8a93af299479d89a114c6302c69e89af1ffe248c35d8c31192629846f98b2515ca31844eb894115d941e66958a65143a30e479d89a114c6302c69e8be11a0226bc5778c3117b6313c64f857718923d846118cb31ffe1aec2c38a8d15122a1c75490791f9634ac6188c2319663aa45e18a65143a30e479d89a114c6302c69e8b1517c234044d78aef17b6313c64f857718923d846448fff04ea324c2c390c51a5630c46118cb31d52299450e8c391e7626845318c0b1a7a2f6c6278c9f0aee31245f08d011ec22a2c5438f5d016231a46418d9f174a069c5034f5d9a5630c46118cb31d52299450e8c391e7626845318c0b1a7a2f8468089af1ec23ffc6498f5d0e0240347b78db51552102c6b050c595ee43141aa8aed201a3dbc0a18b771b3e25042048ea7187632546608c5ca0f33514205907919ee2b34753809d175a353c2b08dd29b3f299479d89a114c6302c57782b11a7a26bc7ff8c3119261c048068d9f02863dba735c9f320853d765468a87174a0d546454a1d9f96322455a8ab3143a3d846188c231ffe3d747358ef915b53d765318a651a7a41046118be114023d7463f4a1d993a27a450e8c22940f2dac62e4ef9940a281c77c4e6b97c230c46118cb31ffe39ac5de8b291e7630d464f85771c9a2d6475485ab1a8939366118c3115b539ae7358c311846393456d4b7f96fe2a2c5438b5d16ce3262735cfcb1e4e2f145e18be11862308c6448fff1246324c2c382fd0f563a9c7358e0319ae2f844ee89af16863ad46804e039c063fb47b78d01186a27c45768b3d18223b9a726cc31184632cc7548be11ffe04c47268fcb178630c46118c890b0e2e743d58ea71cd631246a2909f13662dfc6118fff1862324c5328a631be62e3458889b518ba20842278b571876050c6604e4d96b22ca479d8c35193e15dc6a28e4d164e402c0988df3165a2c9478189df1dc5402e4ee8ee29c9b30c46118cb31d523ffc726909e96533ffc6808b29135e402a84fcaf708162aa46da8d60936b2a2c5438b13162236c462e4b8d9ffe30c42c38b8d171631746148b11034e37ca6dacc311926299453182c5106a399463481431b692d0e5a18c31184632cc7ff8131151a2a1c7718adb1d522ef45028e03136a26cc57b840b1552427c29f4c7f9e4e3cec61a89f118623ffc491858714c22f1417e87ab15da3a9c7b88ee69ebb298c5328d3d20823cec61a8b3d05fa2bb27b0cfcb19122ad45598f61193a3d7463f8f27164a2f846118fff0d7630c42c38a61168626a461a8c9f0aee287c7f682cb0c423a9c6a28c15140227c46e64a1f986231245f08c231ffe299453189a11816340469e89af1be6287c62e854b1a8a1a1456d49a997c2308c7ff8c31192634ec5328a631e7626a47b789a11816340408e8d3d135e37cc63d8ada98ff3f2c6958f5d164a2ad45598c891ec232745ed8c4f1872327c2bb8a651e7626845318c0b1a7a2f8468089af186231246118fff0b0e37cc63f8a651e7626845318c0b1a7a308c6188587067a2c846a284731d4d31fe62e86a516423a9a60acfff18622d6456d4a1f9862069c56d4f5d9eba287c7ff813113d23b8a50fcd2b17b629945318c4f1872327c79d85771342302c50f8d3c96533ffc0988d0113e23b8a7aecd2b17c23d747e58ab5156630c46118c891ec232742c38b291d4e11cc5f08b9d1a8a15dc64f8c351e7630546804f5d98723cec60a8d0096533f2c6958f27156a2acc6188c2319123d8464e8be11ffe) (ReplayFast.packedGroup 6 0x328c7f88be115ea2bf4554871117ea30fc28782951a0a358461c8bbd13d241047ff81311dc62cf44e68fee97c334ac6888f271862410482e8a611fe22b7454a8be1187234ec6218f711fde3d644f48d2b1a223c9c618904115ba41745308a951a76310c7b88fef1fe22f844e68c389eb33f2c68890411862322454a8a911eb240b24e6cfcb19123ffc098902d168a3b8a69dd0411a7634ac8208ff117c2273461c4d3b92823fba4e6cf27167a27bc618904114c2401c4e68d3b1f963c9c8208c8914c22b747ff8ab51566333c5368fec9a773c9c8208a6120ba2b747ff89231dbe274c7588c04939b328c56e8fff026227346678fed1a760bbc63a8ee29a773f2c7938a6120822b747ff8c311912333c7f68ca30c520e747f88c35124634ec6ec89cd150e2a146a88bc51a063ff48184c7594f631d25f0cbe11f9634447938a612082401c7f88c351862322482e8ca315ba2a0454a8fff139a2a345448d31208238547e58f2714c241048038c31194618a41ce8c8915ba3ffc1a38d3b1bb2273455a8ab3150e333c7f68cef16f61e845658da5150a2fdc63a8d51178a1eac6968c9d177a2d045a884351b7138564a08fee9a63310c7d08f711fda3fbc6778b7b0f420d1463e8f1717de002457c8bc917421d1c2198bc5205a34c48278f471c2a40c2682cf27208241746188a61200e2b745438a531a0a094c60f8cef1fda3e847e889411e463fba5f0cd111e4e29848208ff1186a41746188add152a08f41b38af917c2201c2878a612082401c67a8c1b1b8a370c53c84171ac12f86004856117c23f2c8208c891ffe248c55a8ab315122a1c6d5889f178a250464e8fef16763eba5f0cc431f423dc47f68fef16f62f22617cea9185d41066188c93208215dc64f8c3514c23ffc5f08f3b1a0229944d08a63181634f46168ce119ca37a488090431ede27cc4d78aef143a1aec5ed8c2b151a2a1c6bb9117164a2cd46f98c0f174a260c0b38c8b04a6307c855511797c241042bb8c9f186a3cec6808c2d19c233945308c31192637a453289a114c6302c69e89af222e3ffa821c9af167e445a880cbe1208215dc64f8c351e7634046168ce119ca27cc5308c31192637a453289a114c6302c69e89af1ffe44047e58c3119122acc53090410aee327c61a8be11e7634046498c2d19c233946f48ab51ffe248c4f9904314ca26845318c0b15de28742cf90ab18fa1ebc1a28bef17b630ac84d8c0f0c7a217469e89a31a7631e47408621169544067b78b3f207d33866188c93208215dc64f8c3519c23dbc5f090410aee327c61a8f3b1a0229944d08a63181634f47ff86bb1862324c530910118c22b92670cce1143a29948208577193e30d479d89a114c6302c69e8aef17c234046118c310b0e34ec6a490410aee327c61a8f3b17c234046188c230b0e278c854911512823a9a854ca65208215dc64f8c351e7626845318c0b1a7a2f844d18d009a93167c855834517de31e474089a3222a25047534e819d0203dc1528d489d032b34620823b1a81278e6708a1d16ea2f848208577193e30d479d8d01184630c42c38d3b13c63a04554883512823a9c3db88e321523102670ca1d14ca41042bb8c9f186a3cec4d08a6318162bbc6188c23196633842cf8ed11d5133866188c93143a2dd453290410aee327c61a8f3b1342298c6058aef19c215842508be11a0234f44d78c231ffe161c69d8a89150e2e948068f6f1f8633346188c93208215dc64f8c3517c23cec6808a651342298c6058d3d135e3ffc5d2900d1ede28745ba8aef19c21584611858715122a1c7e18ea7222a21ec4d14ccd9d4e333488a90d71a82268c1a288e317de2b3463cc23518f13afe2ed8ebea0833f2c7938be1208228045ca89b314ca3094531899d1a3e2bbc6808c31189228746118c891ffe161c55a8ab31ebe31745458c9d1f9a3f2c7938ab5156630c46118c89151632746248fff172a2f848208a011ebe31746808c450412161c5308d13072a20e42c68ea71fda31347d08b0d1fed344e7e58f27143a29946128a6317c24104500899d1a3e2bbc2508ab5156632245458c9d18923ffc5ca89b31a023cec61a8c450c6629846898c3118462e545f0904114020d5456d4d139be62c4c58e8b25161a3fb46028b7b1d62344c50e8c3119263382689c7af1b5a2e5c31e892b15f231343898d129f9b3514274901b1f9a3fb45968b13164a2dec42e8c57210230a45c88a691369315e7e58c3119123ffc1a38587176a07b47538c571e562b6a689c7551a252a2e7938c3118923ffc5ca8be1208228047af8c5d136629946128a63133a347c5778d01143a308c6498a8b150e2df45c68b6b1e4e2df44d98fff15162a1c80d8fcd1fda2c4c42e811d14d236c25b5cd450a962dac408854b09422df45458a8716ba2dfc64c8a471daa20825b5cfed161a37cc5d28b6b19c2208276acc7d1da929a6410844f18fa30ec6d68a4721552e567938c3114ca30945318be1208228044ce8d1f15de28742cf8d011e7630d46118fff124629844f18b9518622bdc5548c23143a278c6598c1f058a35842058ea8972b29048558b751fda2bb46a38b94a0833f2c79389ed184630c42c390411d4e29a461a8c49188a28746448fff068e09d45328a6314c2278c5e28e6b16ae2e4c25288610e8226846058aed1d622bbc69e902d15d2)) (q (ReplayFast.packedGroup 6 0x271e4e38f2d18c529465288ecc975729445d549bd93f226f2754ccb318aa3aa2877cc550b0d406664f9018a07f27ac81f50438b06410a863c2ef218d3eb64f58fac9f0727bc7c14c939846324c8778131152e2a4c5a28c2718520acc77b5067a0ce36b2628ca5714b23142702ccc71c0a350a803ccc70b0e2f4c62a4bbf9bae327c627500f977e403a659ccb31847308c51cca39200e29fc56e8c351a2229e472d4add95ba28ec7bc4a358a2e3f3a53fc8cb14fe28e451a8ca3203e3f7480389b1146a328c51c90072012272c82086bb0cb23c4472349b1936204342e18d0910d2353c6f84a35a09631527f8cb4102da340a51cca39186a3fc251ccc89147228d480189231faa2f146948ab70f4227ac7d68af9047a33bc6368fb89fab396c5768fd51bc52ade55b89bb1a22417472d8fec937730d44dd4e5b95da396c19c8bc8a0bb417456e81471d692ade51c8a351912412c465886918aa2adc6518de31c0e405c61a4fc596e23f1253fca7f16020e746228d4103b215dc64f8c351fe129fe53f8aa918d62a0a688ca951a2129fe8038a7f186a2fe48258c551946322480bd071202d2fe653f8c35152a2fe453f8c352042328c7a98c55193e29e48248afea04329fc61a900720ba407c8108fdd1fa212945768d5b1cb60ce25fccbf91a2334447a9902094ff2b7451d8f78979334a45ba815f17912a0e5298a39146a2a0c53f883317ea094c2fe8a66a0132b744df9009180a3ac483b8c3497f32fe46214feda0ba2b747d08fec9f6f294c7db4f4796823b7a7e7c933153926c64d88fcf1e8d41068208c3515ba2a4465189c1208e29e47a9904b18a9411e8208c3515da410461a8add1522328c8248c549ccf2c5c73349c19a522b744e090471d6a1e845bd9041186a327c644900312463ee46368bed1dae356c11e8aff15f227ac59a8379178a3b7a823d047208230d456e8a9119463154597904b1ea5411e56e9041186a2a44651904918a9270656e89c11d623012548c9c1208e2a42694cd291946322479b8f29186a2b5c83a8a95205a1eac7f78a791a212b5e7988c9f15ae405279bcc891e6e04c48018c3520113cde54a8d2919463cdc6178b4520ea407c7ee89f11dc530be1598c2e9a5341d48038d2920be41d45408f5314f229ec61a8af515d9417e80b8c351e512fe682e8a3917f228bc82f4af5a0923152540d04b18a9417e430905e94f3417451c8bf9145e129482fccd71fb53ca656e8a3b1ef129ee56e8a3b1ef1310e75a8adc9fe73b7c04b8d0aa0eb2b7483a8ff318863cdc53d8ff318863cdc4f78b3d20ea2b7451d8f2920be29e44f78b3d150229fc644900302622bd45fe800f18d2358c5de8ee295eb2bd42fe8dc30d12003c5f78c691ade418466e8f47176a20e44a28aeb1fa529e661a8ff0a0bf417c61a8f789e533fcc6218f3713de2cf483a905d15ba2a547948a791fe23c9c61a902120be3224688900320c204c44918c691a5a2ef45394f299fe6310c79b89ef167a41d47948af1001e31a45408a7f1ac62ef44f78b3d1fe230d4644900302623bda794d05f186a3fc253dce07186a29ec7948c89200604c459e89ef20be41745408a7f10023ac46a98bbd1ac610245f4900494f7301456e505fa0be40846448a7b219a400a575d05d152a40846448d1120061a5c236852311662bac6c687f7160d2a467588c049887328c62a8ff3188628445678ca321de04c459e89ef1522342c49180971dbe00740b68bcc988734ac7f84ff39fde41d47f94a11997e1d2c36f8a109fe73f547dcca39146a06ac6e185fd1bc53f560a78081156d396e51c8a35029e02047308e5a95232a5454882b31fa929865308ff31f713dc65308fb89e4f3c9c7b84fa19e4e3e827b4cf271ed134466218d109fa729847e94fed9e4e3fb2625ca610c52312c7dd8ea69a8729846a14f119e223f2a533ca6114cd37865308de09cb7298472d4eb19e4e3ac2695cd2b18712ade5308ab69be329846f84e2994c238a26f1ca611bc5335e66b8c84960f29845834e2394c2388a663ca61198d3ad666b8eb4991332247e54ad794c22b5a580ca611601404e53084b8a0132b7451d8f12a0832b7451d8f1298632cf44f78ee2a0eb41d41778add147630c48208f3720122b7451d90ef0262404c5768c351ef140268048d0d1bb207642bb8c9f186a3c4a809ca6116020e746228add14762a545488b3d13de3b8c7898c27186a30a464f8609202615da820cfcb186241d41778add1476328c6448f371fde417c59e89ef14f63b8c0989003186a3c4a618cfcb20ea0bbc618904918a930c66518c891e6e417c8168c3114363fe40988e8c98633f2c8168c89186204c47464c31810232427fcc14f197940b67e5902d191126ee56e8a3b1e25381e56e8a3b1e2526de4db89bb1c0d41d683a8ca318aa3fe483a8ca3209231527fccff9165e412c7a94ff999ae3ad456e4b2f95ba28ec82e814715da2cba83acadd14763cdc83a90091a1a37640ec8577193e30d47bc5075a0ea3fc279bcd2b18723fc283acc3520ea30d45548f371f96335c644900315ba411c83b8eb51ff217f45fa4f3794c22c041ce8c451e6e2b5c6868dd903b215dc64f507595ea41d45308c3516020e746228f3715ae34346ec81d90aee327a83acfcb19ae32248018add208e41dc83a4a619a5629846189041200e) (ReplayFast.packedGroup 6 0x351651c8d449c4328e47104c879472321a7dbcc2b1bad3d3e7fc8f4e9c8f1b4c68049a7991a1c047544c91901236127a7ca39191a365c5ea839d188a3d3c6e48c2b18bd3e1e42e8f869e432dcc7904b8b8942304a7f9caa904c235827a7cf4f13963fcc65a8b8b191232447a789cb0982322465a8ce3134e254c4ce8ad31e223fc472381289923324402c8fb697172dc45c58a39191242745ea839d188a31242bb8fad181e30ac7d54b8b934e254c4ce8ad31e22391c0944fb79fe63edc1a28cc3191a3fcc4d3859f1396254c4ce8ad31e223aa45c58e4702512e2e51c84c11912338c84e89a717aa0e746228c490aee3eb47f88c911f5630ac607838717153ede4d38c8d1482091c7544b8b91ca2e7a65accb5191130c63b58a8e9fe732346cb8ff318622e2c62f4c31947227ac6468bd5073a31146248577193e365c6188c4f18bd2e2e51c8bd5073a31146248577193e30ac6278c03171631046434f2186260c2c24b8a530da63c847db4c3198c630c2790cf210d122d8c7ce4c31967a3b8a7f9cff31472318c6468bd5073a31146248577193e365c6188c4f18bd3fce51c8c8d17aa0e746228c490aee327c6cb8ff3147232345ea839d188a365c5df8a39191a2ef463189a717aa0e746228c490aee32246cb84c11a6a2a3c75482b3056243dc67188351f2a1d746078c2b18bd2efe6a08c87180630ac62f4ff3989e317a7a7ca39134e28ac5148c8d17aa0e746228f4f1bae37846a08c2b183637247f990f71d512e2e3048a8e9fe728e44f589a7145228ac6468de118fa2f541ce8c451b2e3d3c6248577193e30d44a9899d19122b4c78884c1177a3fcc3c38e9517162efc2cf8d5b1c3e42ac6718c411ede2d041e28b0d19da404a7f9ca3913d6318c5ea839d188a2f1462485771fe628e44d38c8d17aa0e746228c490aee375c6158d97145228ac6f08bc51f5a303c1898c7d193e30d45b890ab17f63dbc7b48583204d3fce5df8b3d1fe52e2e6318b3d1dc5269e51c8bd5073a31144d38ff91b9230ac6eb4aad955a2e2c75f4d5b991a223c7544b6d94aa29645b64fc194723f043408d5a934f28e45ea839d188a269c6a08c8d189215dc64f8cbd1fb633fc60f82c51752310470f90f71d513aee5568b911d7532f66318c89098230c454782b319c61b7c3a58cbc99ff33fc5ea839d188a269c6a08be9058a2ea46208e1f21ed33fe6468ea897d328e44d38bd5073a31145d48c411c3e3f144f58d41191a365c6248577193e30d46448be919fe34cc7f28bff1f6a2cc45be8b7b213a3b9c09487871c6e3a546eb8c2b181e3dbc86a8c6097ff32347544fe5947232345ea839d188a31242bb8c9f186a365c2168c6099ff190c5298cd30a1e304a699ca3917aa0e746228c490aee327c61a8f689c3f32340b98ea8975328e461189eb17aa0e746228c8d1b2e31242bb8c9f186a43bc6448ba91c3e31842168d3305b233fc7f287b720de3a9a80cc2471d5134ce2168bc51fd5387e51c8bd5073a31146248577193e30d47b44a5d851e3faa5d4ca3917aa0e7462289a71a82294c5d48c490aee32346448d9709822aa452e82c50a86307c5f48a5f1c362fcc70f8d3320322ffc6508f5b175620cc29f84911dd532868378c8897ff308c64690ef19123cc45ff8a3917aa0e746228d411552294c6ec8c8d189215dc64f8c351912365c6338f7d1a0639dc0468f5b194240745d5873b20aa14fa5ffd06f1d4d3d6e5298f5a94bb28e46118bd5073a31144d38d41155227ac6468c490aee327c61a90ef1b2e29747538bff147232346cb8bd5073a31146248577193e30d47bc4bff97fe3df47668a39191a365c5ea839d188a31242bb8c9f186a3df46448c6713d6130479880f11dca1e1c73b8e9b011a30345a086df19c530367988bd5073a31146a08aa9175232242608c0d0bd61b7c6714c0d9bb22f541ce8c0d1f52328480e90569d9b322463384c1197a09846b08ecd19c62d047738bcb1d361e1a5e5cc89098232f45e582611ac22ef47668ce30bd640ba606cc8909822ef47668ce31b722d3c54749a7947232346cb89a7181a2b247a04a5da0de322252fca3914be29747324cb58dbe32d27fccc8901023fe2702cbd11c093efe7df8c2297a3308c5e88fbe951f308c6468a8f21de30a25eacc8d1e223dc27edcc4f1bad28de75c8ae89ed334047bc8f69145b28b451b8fdb17a93f5e6138bd1198d30de61b8f7897bb28e46438bdd1fad31867898ae518c22ffe52f8a5d1e813e9e7898bff1f4d318e5e28c63184627ac6a680f11a2e1e1c7728131191a322450d8cbd09823fc467190ef051e08947534d4d82623534644874b19213b3664683ef1d5135364f581311e2221146448d170f0e130484e8ce31682353476f89d318c728e40988c8d1e223dc41ce8c45189215dc64f8c3515a621147239029991a365c8144a8f991a2a3c7544ad3947232347888f71073a31146cb8f251a7d2ffe52f8a5d17fd40a678989a09f7f43bc7df8ea89e632ac46488c889427284c8278c8d1ee128565308fe7942628547f34f95881625747424cfb976a202467d828118b927c64f882b3168a3b8a66ac57f19a93006410827f180132ce6598f95159e3cc47b84d4398462a3c6148d4317a243ba4e1c9c320513c863698f209a5f087c6975081969e063c8404beb93d62faa69ccd3915a5)))) (q (q (ReplayFast.packedGroup 6 0x27c664689f0946f365c51b4b5996b232d2840d0811969341e6548d069673365c59c5043a08632d2842cd9721092fae6548bea9efb365c7be4d35991a34d2746cc8d1d193a0e6cb8e829edf365c7b74f139b2e3c4a81fd03f1969406e80d8cb49f6332a47d84ff599523fd27f5cca91fd5413e8278cb49f0732347c14f039e0632d26a8cd511bb13c3e6cb8f0e990f35046434f3993423ce2713cd971c4d37766cb8ddc95f731046434e219b2e388275ccd971d71340e6cb8f789f33365c7cc4e119c2232d2685cc8d1a153bde6468ef69dcf32a47734db9945a36e276fcca91dbd2b565168ad49b3328b46cc4ca79a06329a6c9cafb1b25363675a8d8c9b173ad46c54d899a0636226aecd031ab936165168d849b033cb46c04a5794ae35da537ca6f078535b652b8d6c9bc33f846f049c797aa271a4fdca6f13f627d46494a0f9952365c5a089eb1e8e03ec4e98bc3169231242bb8c9f186a283c6298cb513d62d244d98e671c09314e6298e7a941f365c65a8a0f1f4e2c548344e7ba00e3dc45588f5499ab3114566839d0a46312a730caa71cc1348e87b8d2319a92c3665a8b4f161a1a143b58e7a9337340c5378b111366266c5aa898b141a11b451e86d9176232244408c651d3226f2556c66915592f5e6728bd69bb337646434bfb96e22fea832d06521dd3b6e6548eda990f365c6438c0318563adc5724bd59b2e3c4a64acf71192a3dc45e18bd520de37bc6808f71192e365c6548f13186a41bc1238f7118be30ac8658d9717863dc462f8c2b14262f4c8248f551c49432e57b90f7058a307c8658fc51c4a2be47978fac992f28446594bd5a096312a64aca11196537be6818d971966312412387b912a6087c6098c1f058a37bc64a8bd518ba35141588c969bdf43dc57b506f9b2e32a412387b91ee2317c6158c030aee327c61a8f131a02087c6098345183e330c5e28a11209241bc6728abf15862af47d68def181e29245b88b9ea0df365c62f8c2b18063d54672507f95f62c3483f4d95995212946ca5065997e2f3e5e98bce986f365c61b4c9393660d5436c4a2d868e32d275ac8b31969340e13a8cb494df106465a4f2d818e32d2654c923196932360988cb495f7082465a4a578d7632d252aca5514ae36b266aca5319a92e2e2cf8b8aa14f2c444d790a693e7365c5a089f313a631826e0ca4b149a3702644cc8907853d5665a8923197e2b3c7f88bce9913154436c4ff9989215da5e9cab117a5365e6cb8a111ff13f9e7f38c88942b28546445071a0e2322264ecc9d19113fe66cb8ff920963d527fccd971ff2300c6438bc5159e2bec2bb8c9f191a248c654839d188a3cb45378d031a823ad48248d969d6b37245a08fad1a0e27ac6078dd719ae3ad47738b73094a28b46498a5320c9340e6cb8ff919520e746228d0320923722648cb511921340e6cb8c8d159e413c5e98d97159e2d045e28c8d124632fc5588d03179d36565a089f31dcd3e362f08f8d0f4a36527fccc2b1bad324e4f48c929c4b2bb461a8f1315f633946014e479e26391c7cc4de1a15a31f46f049d39dce274c76f4d47996a248c6a35039985632d40988c9f20713b8665a813113d22d147704a4f949e292c7124de1945228ac6f04fd79fae3aa27dbcb5d15d12f565ea8e05210232ca75dc06f1d7532d665a8ff91f6d32d665a8c8920de319c4e489eb169240a47a78ad31e221304671909d168204a471b8e391c62205c1478dd513322c544d98e951cee18743d28a17138617843338a8e9cef41bc6448c670982338c814909d16820a3c74a8f4f13662c544cc88171cee02340948e391c6e27244f58b491b223e342f08667151d37568378ad3205227247888e31051e32346448c67213a04a42608ce31b2e2f541ce8c45189215dc64f8c351d7237547a78d39057a420c6468d9717ba37645ea839d20de32246339029213a39dc56989c91e2238c450c8d51188a31242bb8c9f186a3ae46ea8d39057a0a3c09484c119c63d3c5ae8fdb0c3a1e9450b89c31862318a7edcc89205242744e48f4f1e223f6c6468d9717ba37645ea839d20de32246339029213a39dc56989c91e2238c450c8d5116ba31146248577193e30d475c8dd51a720af4147808d025213046718c3118c63e32841ca37031201fc84189c31e62285c3d28f44951f2a3c5068b4f06aa35d468d8e2f0bfe2c746b48381089a349c77490829b2332247a78f111fb53a5673b808d0f0e3a547a78b0d00fe36444e189d50f4a362a7edcf311e8a285a631cc63210631045da8fdb172e269c4998b7b206636b250cc28f011a13046448ce318ce3d3c2368a1910123e34798502997aa0e746228c490aee327c61a9028a0df32348778ea720de3222631cb4113d6318c54782b31dc542764e489eb15a63c4484e88171c61272665a8c8d17aa0e746228c490aee327c61a9029090627ac6cb8f4f15a63c4484e88171f4e27246fd8b15136627ac5a48f4f1e2203c407d8e6f1c1d427664484c119c642747a34e1d9c3a2f9c8484c31951e3d3c0c78b4f186228346ba84831fe23fe47dbcbd5073a31146e48fb6967328e459c4f2594723c926e4ca391b91421651c9084992f28e464b4e8394723a0a629ca3918a5332e51c8ccaa0c728e48314af794722bda753cea718453d567aa8c22989328e46244e279472389a6eeca391bb9) (q (ReplayFast.packedGroup 6 0x350c6808a11189e301c7b88d77138e1d5c7b28c1f17ee0b140078f7b1fad28465a28e05056632327b8cb6f1bae41c46258fe7178a329c6018f71142232cc50990071ac23d545768ce51a8a2bdc5bb828114c22dbc6eb8ca71fce300c5e2907118963dc45088a13200e35847aa8ce51a8a2bdc1408b7715da32cc55f8abd17a63fcc5a6854303ca386c5f98e051fae282c6548e11189e2edc43e8c8b1cbe20945d54a6194c22ae455d8e051fae43dc1628c1b183e30045b48fb5189e2d141598c8c9eab375c6598f71194e2d046ca8f5513d629746838ab11db63b9c7898f9918c2025c6808de11dc2313c64f85771a8a3df46cb8a391a4135865098f71142232cc7f38bc5194e30d464f8aed1f1a15dc7aa8d4515ee2afc5bb8aa91ac20b1460f8fc51c0a32a469550079ee228448388c4b1fce2f148038c35193e2bb42bb8f5518922ac45e98c5d0efa3fec5058e04a00f375c5e28fe720e2312c7b88a111426401c6598cc7194e2fac6248d4518ba2ddc5a88cb310123d5452e8b1096a32bb45a88b4515fe313c7e28c1f058a430c7eb4b519bae20245a88b771b72381461382b321ee313c162887d183e3f3c60989e70c863da44308b0f1b252fae5b78c030aee33946ca8a5d1a0e2fac7898f99181e31844d08d3f1a0228a45158f212025401e5b78cb31806321c57b8c5d0aee33944048c9f1eaa297461a8b1197a63e9c702877d1621284e5b78f71142232cc663907118963f9c5e28ca71806284c8039065154e2ae45f789e918d63fc45768dc919ca30d46a28a2d194e35146bb8b5f1966312c5099007154e2e046638eb5194e35146bb8cb31896254c5c584a10b3e26cc349834518fa1ebc7eb8c9513ce0ac45bd899a9d6b3ad44f38fcf16f62d743498c7d1bd6293c52c8e20945b31742368809145a36345a3873b13ce403c5664eb59d6a3182516c46d101228b45108d8c93d33dc45088cb320e2312c5098cc720ca3f9c4f44d818e8231824f4cdd71fe227a45768c4e992b331c6258eb518c2360464a49e9968a27a470282b31ded2fbe5538a11196641c46258fe7178a148c5f78cb31896284c5e98c6b1ca92fbe5f78fa916de375c6538c03177a35dc5bb8d450aee33945eb8c9f1fea313c26789ef15aa288c76d4bef96de32cc5668a0f1b9139565b781e51caa2fbc2a18e1b058a312c43d8ca7180629447f88aed1b92339461a8cd51a8a170c6e780ff0a5e297c6af899f1ed1373e0f28bef1b9e02447b45071a0e2412c7b84ca7942a329c65990811c09279e75c8ae8994f329c50a8cb2994f2dbc7028c03169e1dac65389e715523c0c57b86850aee327c61a8c911fce3392653ce050ed62f0c7eb8ca7048e3f9c7468aed13d62d047968d2b16b2342c83f8a369e5b38147eb8ca7048e3f9c7468aed1fe23cb46248a9f15361dac5a78c91161a1a147818a0b20ca331c4fc89f5138e3cf45aa8c5d16ba2f145768b4113d636e47a38f8d1f622ed45d0863d1b5e2e7a648cb4113d62f0c7878f711922274c7d34e8d9bae3a346274ca79bae329c5e28c691e5a2bdc7f38e050ed62d3c7eb840b162e2bb47c68b4913d62d047f88fad0cc626dc4e98d991b722f0477789ef1ded3bbe1e2801b1a563bbc1bd8e4321ee3c1470482c5106a2c4c61d8e8518c23e6452190f498d33a346274f2d96de375c7f38e050ed62f0c601857719ca2f5c64f89eb186a313c5ac8d0b1e1e28de04b8f7119223d1a653ce050ed62d3c7eb8ca717ee3f147da8fe715fe2dec5e28f8d1b7230d41e28a36994f3f5c20588351ac12bfe5b78b4116762bfc6074b55886a3622588cb11034e2d546534de3945228ac6f14ff99ff23ae2525cb7510fa43aa7fccff9186929365268a4b19a52dbe6158dd69ff33fe464f4eb581ba284c03f906511123ad25ebcb4516822f5a83fcf0f1dee34aa6b6c5331ad9350e6a18a158dbe1d2c50a4d8198d6350c4a98e05141a27ec5088f709a8732cc6258d430f6e0c2443d88e3178a36546c08c4b1b2a41fc6258b77155236545b78f2d18922b3407f85c3046a3ea4162883503ca307c6348bef171633ec6e58bb91b1627d47b88c5f189e4124576507f9a8a3cb26c0caf71e59350e5e28953189632cc6ca8f2d1fae350c6c08953135e312c62f8cb316de36547f38aed189e3cb483f8b73186a3e647eb87b91aee2a7460f82c518fa1ebc1a2869310ba0ac4861899a9b0335143b585eb1b0136265888b511b1136063428d809337350c5f38c4915ee266c205904f141a0d544fd8c5d1cbe29bc8038b5d10722edc5c78e1d1b5a131c6d84b778e023f5a7f3d049029e02047f38f7096df2d1464682b31c092dce5b98b7516de2ddc7f08f9915f234d46954b7398be2bb457f8c351f322dec5b990389e5b15dc64f8c3512a641fc62f8f991856300c6728f2d153a27c46274fe1986a2ddc7cc49f193e2381254ec85d153a35de1238fd69e5b1a4c6a0c14f010238a2603c4a11a8a15dc64f8c35043e3c4c680508d89424232861c70121ed32466598f55003a2f4a7c6caed1f5a2be2654c2b3168a32324f9cca913e53ad675a8f8c93a732a44e94a2d945a32427a3cca91e8d391e6cb8e46991b32348614fad99523eb27e0cd971f8137666038dd894bf365c52f49b7936e32d2630cd9718c1317e6cb8c5e9f4f365c7d34ff199523fc252ecca914b9) (ReplayFast.packedGroup 5 0x2aec713876911de221c6d88e18989f2f1481689bf0aee321c6278f6d14a637247d68c0f16e234ba7b6cf6d159e40644df8577178a40b46e48fad181e2dc44a98a2b145229043498e231f3e2cfa627c9bf0aee327c6274d038b3e40b45be8dc912a628ac5148bc5137e15dc7d68d03181e2dec42e90ad0c7a1a4c1a28c7d1c46330c72b87af07ae0c2c7c39067173e2af45518fa295872af45618b9e96fb2df47b58e290d252df66e48a2914562df462290eb0d26388c63e87af068a330c2cf8bc5137e15dc4d9885d092e3c4c7d68c0e936726cc4a94f1386162e7c4239066936726fc2bb8c9f186a31144d98f129c531b7c3a58e28a1d7167c4a990ad21d6406c57d5085937e15dc64f8c4e9edb254c4df902d0aee37247b68c9f188a421461a8693215a410a7b6cbc5205a26fc6e48fad190e28ac51485771eda1a4c7118f6d068a330c60f869316fa254c607830b070e2ce47138aad1d7529368218a4d2159410e8218f139e2634026e0cdc11e66377281fc9bf0aee30dc6804d03988a40b46e48d031366340259fcc45205a372468190431a01406e80d8ae89a0726fc2bb8c9f186a340a4d9c9b315d22cfc2c1903ea087410c5744ebb9d76365c6a84c45988a3fe26cbcc451b2e32d46248577193e30d46eb8f791856340483190a718813f9e7f38dd89b9331146e48b6e9aa33e9c6a84c87988a321a4dfcc451891313e6278dd695f7311457d4d3f9a7e26fc69c4c0f981e2dba6fecd3f137e37f2877cc451bae31242bb8c9f189d3a9e8778ea694af26bc52b49e7988a31242bb89e7193e30d259cc75d00ca2e7a7b7cc451f4e31242bb8c3716723dba4dfcc45137d34fe69f8c45988a3e9e7f3839c9a8f351c6304c51885a3182526cf9f1bc731b46f1506d96e208f48368a4d086631447104b6d949e2db47114c0398062dba4dfc9bf189215da4dfc9bf193e30d24dfc9bf133a3e9a69fcd3f1b2e3c927f3cbc51fce41c47b88a1519663cf47f38d4315da2d045e289eb20e2312c76d8d071f1a329c64f85771a8a2ddc7b8809715ee3f9c6a18aed20e2312c5a089eb1db6025c5e28d071f1a329c64f85771a8a36547b88b771c0a3f5c86182c51876307c7e28d0b1d712bde57b8e05141a342c4fd8f0f1f7a34ac5bd8b5d126620e47c08fc49e7b38145b78c4b1e7a2ddc4fa89f91fae2f545a78c9f15da15dc5a08c4918ba20246ae8a051b712f5661a8f0f138e2f546c48c5d1b9236546808d23141e321a6c4c8091b113cf64fa89f9194e2bec6a28c5d0aee20246c48c9f186a3c3a75ccd2b1d72271c79e8e471f6e43d2685c2b31a15350e6eb8f71186a2f544e39071194e))) (q (q (ReplayFast.packedGroup 4 0x2f148168b4f137e15dc7538b3b14a62dd432190c70c8626fc2bb8b75186e294c8168b4f13fe2d1c03f8db91b0a2ef45e08ed30d260d145fb8cc3001e3ce4669906d10fa0a546078e5f0e2611547f350c793ce431c1b38ce896772bec3b585eb1b722cec5a38c0f13ce1e8478b4cd7a1ae40fc66b89bf0aee327c61a89ed137e15dc64f8c3521ae321c5ba8a7d16be27fc8168bc3138e3f044998aa9146a1a4c63e8c1f149d27b657d89ed1d4d3aa68248ea89d4f25048248ea6a1af40b44a990d715f62c3457490ad1996378a574cc4515d132fe5e78cbe93db27b46b687b71a7e360452b4c03937e300c67290491f7d293e3d78a4f16da388455c8a55107235fa4e3c9c7190e272c7b74d6d8f6e36046b649cb9396318286bca2b1452435c3498e2302be3a0a816d02d178a313c59e89ef1dbe025c7c1502da05a3722627c9bf205a313c6018ce521de2f142bb8fad193e30d46078b71210a40fc6288feb18c133be67787a118fa2fdc63687af001e3702842cbc51f5a26fc2bb8c9f181e30d411e8d4713ce33bc3d08c7d17ee31b43d7800f1b81313e62790851a061d5c2cf821f205a2df46e48acf145628a45e289bf0aee31ac7d68c0f16e22fec349834517ce388c6618e5706160e1c5618b9f2132396464e8e6115463bec5b28b632032) (ReplayFast.packedGroup 3 0x33c2643cc8714562bea622cbc518892bee8408afa988b300c62289f3207d31168778c45180527ae4f58c02937f26fc2bb8fad181e327c5b8823d186a351c67789e699e3087c4df85771f5a303c5b8816719e23b5c21e8de293d740b44f58b4117a240b47f8801d197e3efa5e8c9d317a131164a989bf0aee3eb464f8c0f188a30d452649f3a05a26fc2bb89f3193e30d25e8cbd113fa37f2515c59f094228ac51489eb205a2f0c4df85771e8e3eb45d08c0f16e23e14349834517ee388c6618e5707ae0e1c5cf908d1cb2379c56387691df5300e60190ef1b92435c816908115f63aa45258d410d25435e64390d719ae)) (q (ReplayFast.packedGroup 1 0x27bc8168f47012e3b826e4cdc913d640b45a28c8d056641247df49eb978a27ac8778c45137e300a4f5cbc521de27ac601902d190e31148778c0314a6) (ReplayFast.packedGroup 0 0x5e289eb1b92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20006040000010000040180011000000000040440000000040400800410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20006040000010000040180011000000000040440000000040400800410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
  exact peel_all [8,28,34,47,58,66,102,106,114,156,160,175,176,186,208,234,241,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b78,b80,b87,b88,b93,b104,b117,b120,b121,b128]) rfl
