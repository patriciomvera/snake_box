import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 451160662759)) (leaf 101716972740661)) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 43431850270727)) (leaf 4571547))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 53614971)) (leaf 4391267)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 119311441272983)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 43354087511)) (leaf 56531679)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 136904835915945)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4260137) (leaf 762606125262424593148619816980)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 123709890896077) (leaf 980510172086854270676569718796)) (leaf 141303956185305))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 4440469)) (leaf 48934106505241)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 454113813233)) (leaf 4505997))) (.fork (.fork (.fork (leaf 4506029) (leaf 53332555735117)) (leaf 4260193)) (.fork (.fork (leaf 4374789) (leaf 4358455)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 53328528793617)) (leaf 139100905971885)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 134705544192197)) (leaf 54335955))) (.fork (.fork (.fork (leaf 54352341) (leaf 4374837)) (leaf 851768033450251791294591041608)) (.fork (leaf 4407711) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 62129856700463)) (leaf 4243835)) (.fork (.fork (leaf 138003407790235) (leaf 14844950634499)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 467537224469) (leaf 137997233135739)) (leaf 40669405231)) (.fork (.fork (leaf 95115071037453) (leaf 29139004465157)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 54893079)) (leaf 24740152582149)) (.fork (.fork (leaf 4473317) (leaf 4522395)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1049828770395719859609753681960)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4358441) (leaf 140204577906811)) (leaf 4456863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 1010224359954776731096469012504)) (leaf 4424149)) (.fork (.fork (leaf 53565813) (leaf 461630923525)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4325665) (leaf 48934106603545)) (leaf 62129454227497)) (.fork (.fork (leaf 4235779) (leaf 732911281978543932467369508872)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1143923699357457876775989264462)) (leaf 645)) (.fork (.fork (leaf 4276505) (leaf 106115557138605)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 53926305) (leaf 35738356146207)) (leaf 70927023743073)) (.fork (leaf 58399683) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1138976170883411369896294056012)) (leaf 55073325)) (.fork (.fork (leaf 4571585) (leaf 4374835)) (leaf 4456953))) (.fork (.fork (.fork (leaf 601) (leaf 4489709)) (leaf 70926889607285)) (.fork (.fork (leaf 127008828317795) (leaf 57629541)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 51132995575837)) (leaf 58384647)) (.fork (.fork (leaf 130303739125805) (leaf 139104664461493)) (leaf 4309293))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1109252612881106658073752371264)) (leaf 46843117578)) (.fork (.fork (leaf 4342091) (leaf 56924943)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 130306960662733)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 135805190037703) (leaf 822053844696854088489839919116)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 140200686117023)) (leaf 58006419)) (.fork (.fork (leaf 56187573) (leaf 119311441666201)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 70926084087873)) (leaf 105015105904807)) (.fork (.fork (leaf 4489679) (leaf 4260209)) (leaf 4325657))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4243717)) (leaf 114912858317001)) (.fork (leaf 4538777) (leaf 70926889590897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1044890913106860332580175134758)) (leaf 4276533)) (.fork (.fork (leaf 119307280507017) (leaf 58384671)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 460020114175) (leaf 100615985504407)) (leaf 4309253)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 58384705)) (leaf 44532435656717)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 50467438656)) (leaf 4309361)) (.fork (.fork (leaf 4358513) (leaf 1049843277800703140339202981928)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 124807791796355)) (leaf 629)) (.fork (leaf 52212482138) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 141304358985967)) (leaf 68727329169461)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 58219437)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4292893) (leaf 441898509007)) (leaf 140202833862815)) (.fork (.fork (leaf 52232641437767) (leaf 85218258296859)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 66527500738633)) (leaf 68725718556749)) (.fork (.fork (leaf 4587981) (leaf 66528440164409)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 61027123585067)) (leaf 53942691)) (.fork (leaf 70925010214945) (leaf 44535388872717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4456873)) (leaf 4424129)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 438945358537)) (leaf 64328209031237))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 123709622395033)) (leaf 58384717)) (.fork (.fork (leaf 464852542219) (leaf 140202699514015)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 66528440148023)) (leaf 4424161)) (.fork (.fork (leaf 123709085573265) (leaf 649)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4489723) (leaf 51132727140421)) (leaf 4440557)) (.fork (.fork (leaf 136904298930329) (leaf 4243805)) (leaf 70927023825007))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 767577834835439091427274178582)) (leaf 48933703852101)) (.fork (.fork (leaf 69827243728991) (leaf 1178586625400023222798062420060)) (leaf 4440493))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 128107668971721)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4407767) (leaf 4292941)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4342021)) (leaf 53331750395977)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 5021876)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 130306960629963)) (leaf 461765157637)) (.fork (leaf 123709622509721) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4342033)) (leaf 55530505150469)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4227369)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 4309295) (leaf 4555259)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 50601672770) (leaf 125909316690019)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 226)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 623) (leaf 46734412161093)) (leaf 57269049))) (.fork (.fork (.fork (leaf 57285435) (leaf 139105067032699)) (leaf 131407277777123)) (.fork (.fork (leaf 130303739076653) (leaf 58384767)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4456911)) (leaf 35737953558581)) (.fork (.fork (leaf 123709622493337) (leaf 4538831)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 55974555)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4211071) (leaf 105015105872015)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4465183)) (leaf 4506061)) (.fork (.fork (leaf 647) (leaf 141302345474265)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4440523) (leaf 140204444672215)) (leaf 101717107974313)) (.fork (leaf 70926621089897) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1267728283084220669928156954752)) (leaf 58384761)) (.fork (.fork (leaf 4506083) (leaf 123709622460617)) (leaf 4325755))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 4292929)) (leaf 98416693764227)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 18144022454287)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1134023806189564056888371396682)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4243837) (leaf 141303956119769)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 451026428647)) (leaf 114912724066449)) (.fork (.fork (leaf 29138736029701) (leaf 55531042086981)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 57252663)) (leaf 4440461)) (.fork (.fork (leaf 42682916941) (leaf 4292891)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 42817151055) (leaf 931005867666333557035696324664)) (leaf 4587989)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 56515293)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4292961)) (leaf 62129453998121)) (.fork (.fork (leaf 58203051) (leaf 68726792429613)) (leaf 55827081))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1163730740281207899548793618518)) (leaf 58383297)) (.fork (leaf 1188499817268455153417153937504) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4227453)) (leaf 51132727140365)) (.fork (.fork (leaf 35738356211743) (leaf 4292989)) (leaf 56138415))) (.fork (.fork (.fork (leaf 54139323) (leaf 4440541)) (leaf 123710025179351)) (.fork (.fork (leaf 53330676293663) (leaf 70927023824991)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 134702322327605)) (leaf 68726792233005)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 68727732084829)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 56367819) (leaf 85222151577731)) (leaf 822024830477183337389646970892)) (.fork (leaf 110511187435657) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54628696190)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4374801) (leaf 70927023808609)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1238016210762704572061983604852)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 31339638497305) (leaf 871577492225609516479219892256)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 42951385169)) (leaf 4587977)) (.fork (.fork (leaf 4473267) (leaf 4555261)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 66528037642341)) (leaf 99513654485013)) (.fork (leaf 4211023) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 139105066262651)) (leaf 56908557)) (.fork (.fork (leaf 122) (leaf 140202833862863)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1138976170883411369896697168012)) (leaf 48934106603603)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 643)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 29140078338053)) (leaf 80814775779332)) (.fork (.fork (leaf 54663675) (leaf 457335431929)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 708149458509379421723259224078)) (leaf 136904835801289)) (.fork (.fork (leaf 4522497) (leaf 30239724199943)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 24740957921293)) (leaf 70926889525345)) (.fork (.fork (leaf 96210421899303) (leaf 866625127531766708720460546078)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4538837) (leaf 648721082183211673325238550535)) (leaf 69823350956063)) (.fork (.fork (leaf 66526426865689) (leaf 437468783299)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4538781)) (leaf 54303183)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 23641312026627)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4587983) (leaf 52642485)) (leaf 123709622509769)) (.fork (leaf 4506031) (leaf 4522487))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 139104127590573)) (leaf 4555201)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4538849)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 72019286777859)) (leaf 52822711)) (.fork (.fork (leaf 70926889607261) (leaf 47380054034)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 1247918824308831417896466317432)) (leaf 69825364418591)) (.fork (.fork (leaf 42334217707533) (leaf 1109271653573455062323789299776)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 26)) (leaf 51944013910)) (.fork (.fork (leaf 136905641238745) (leaf 4555257)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 5014111)) (leaf 52883652708)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 2163392811492445440261135065858036871672676356)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 85214097530899)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 4489725) (leaf 931005867666333557036501762104)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 136905775440055)) (leaf 53778831)) (.fork (.fork (leaf 457201197817) (leaf 46173003905)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 443375084243)) (leaf 48933703852103)) (.fork (leaf 70927023611969) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4391245)) (leaf 4497955)) (.fork (.fork (leaf 49796268086) (leaf 107212249784323)) (leaf 250))) (.fork (.fork (.fork (leaf 52828443) (leaf 29139004497941)) (leaf 44535388905541)) (.fork (.fork (leaf 137997233119323) (leaf 99509896421429)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 99513654517813)) (leaf 52232775721031)) (.fork (.fork (leaf 4292909) (leaf 577)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4588005) (leaf 55531042054213)) (leaf 4588001)) (.fork (.fork (leaf 120406926319643) (leaf 4489665)) (leaf 4325687))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 822053845287203942044074016780)) (leaf 35738356211759)) (.fork (.fork (leaf 17043571204103) (leaf 21442020302851)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1188499817268455151218130681952)) (leaf 4440573)) (.fork (.fork (leaf 45636067449) (leaf 1129071441495734758279226654792)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 62129722662957)) (leaf 4325759)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4473303)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 66526963769429)) (leaf 62128917192777)) (.fork (leaf 105015642808479) (leaf 57730333745223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 95119232573485)) (leaf 4342047)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4440571)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 4211039)) (leaf 66526426865737)) (.fork (.fork (leaf 139103322218653) (leaf 141304224768237)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 116008879808643)) (leaf 66526426767385)) (.fork (.fork (leaf 469013799703) (leaf 72018481422339)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4588009) (leaf 802244385921482852506127581188)) (leaf 436126442177)) (.fork (leaf 95117218521101) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4260121)) (leaf 123709622493385)) (.fork (.fork (leaf 120407060602907) (leaf 53332287348821)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4424173) (leaf 926053502751125314043747418166)) (leaf 439079592649)) (.fork (.fork (leaf 25840603750407) (leaf 458677773053)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 43433863553039)) (leaf 4497955)) (.fork (.fork (leaf 136905641205941) (leaf 58039191)) (leaf 4489627))) (.fork (.fork (.fork (leaf 48453926946) (leaf 69827243663455)) (leaf 134705544077493)) (.fork (leaf 112711552868493) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 437737251523)) (leaf 48856629288)) (.fork (.fork (leaf 4292987) (leaf 67626072694811)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4342045)) (leaf 95111849811981)) (.fork (.fork (leaf 64328477483107) (leaf 4440525)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 139104933028021)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 136905775554777) (leaf 30239724216359)) (leaf 65426915254343))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 466060649233)) (leaf 45631544647683)) (.fork (.fork (leaf 4374813) (leaf 138003542139035)) (leaf 4440517))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 53188935)) (leaf 44531361898509)) (.fork (.fork (leaf 53017886822) (leaf 53328528744465)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4522393)) (leaf 53331750412361)) (.fork (.fork (leaf 68727060930605) (leaf 4276569)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 48933972287513)) (leaf 58186665)) (.fork (.fork (leaf 70927023349823) (leaf 53025075)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4440477)) (leaf 1188499817268446144018875940960)) (.fork (leaf 128107132035209) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 732911281978507899821858521096)) (leaf 101716973494325)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4325753)) (leaf 4227333))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4391293)) (leaf 4522397)) (.fork (.fork (leaf 99516339658901) (leaf 137997098901595)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4473299)) (leaf 434515632827)) (.fork (.fork (leaf 53205321) (leaf 55040553)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4358523)) (leaf 663578176264681548157429039108)) (.fork (leaf 1158785629363652716749034520660) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1242968575345848894931856703606)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1242968575382764907675556167798)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 43891023967)) (leaf 639)) (.fork (.fork (leaf 66527500738601) (leaf 1262776220732490710621275799678)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 945862961526514563876414799934)) (leaf 57645927)) (.fork (.fork (leaf 53795217) (leaf 443777786579)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4538779) (leaf 4489645)) (leaf 653)) (.fork (leaf 458543538941) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC true 6 5 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 51129237069837)) (leaf 4555177)) (.fork (.fork (leaf 134702591025205) (leaf 1218209169838954549289179250796)) (leaf 4555235))) (.fork (.fork (.fork (leaf 4506095) (leaf 54712833)) (leaf 134702322458677)) (.fork (.fork (leaf 44) (leaf 120406926254107)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 59930430972003)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 51407077454) (leaf 34636696870927)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 51133264076869)) (leaf 58384685)) (.fork (.fork (leaf 4325697) (leaf 4456849)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 120406925860891)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 140202833862871) (leaf 4555241)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4456951)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 136905775308983) (leaf 1188490447982663666200514658400)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 34638307647519)) (leaf 4407703)) (.fork (.fork (leaf 96214716899367) (leaf 1208304440598833875863278780520)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4407775) (leaf 136904835670185)) (leaf 105015105904687)) (.fork (leaf 62127843385361) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 51272843340)) (leaf 121506572230797)) (.fork (.fork (leaf 44535523156041) (leaf 43435608825863)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53385567)) (leaf 128106595147973)) (.fork (.fork (leaf 4571549) (leaf 4292877)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 123709890863261)) (leaf 4424169)) (.fork (.fork (leaf 123709622509781) (leaf 125908377215173)) (leaf 5218911))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 53332690001999)) (leaf 469282267927)) (.fork (leaf 713101823203226734181224742928) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4473271)) (leaf 4391241)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 1124114240803434059977488121926)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4563499) (leaf 861672761804897222335639683100)) (leaf 53332555767885)) (.fork (.fork (leaf 128106594902153) (leaf 33538661785629)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 140202699579599)) (leaf 464718308107)) (.fork (.fork (leaf 575) (leaf 693292363247137775041065943048)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 127008828350631)) (leaf 52231030431771)) (.fork (leaf 861672762837928402911926845516) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 95110776053773)) (leaf 4210975)) (.fork (.fork (leaf 58384741) (leaf 66524279136309)) (leaf 56892171))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4374817)) (leaf 54876693)) (.fork (.fork (leaf 4530727) (leaf 43433863536647)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 440556167885)) (leaf 4309265)) (.fork (.fork (leaf 4489697) (leaf 4538775)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4358521) (leaf 4473305)) (leaf 4325661)) (.fork (.fork (leaf 53332555767837) (leaf 53975463)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 55417431)) (leaf 4432411)) (.fork (.fork (leaf 139105067245789) (leaf 42334217674757)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 1025081454921766890906921844766)) (leaf 45501833335)) (.fork (.fork (leaf 131403384741935) (leaf 110512261243017)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 911196409186092210184164016176)) (leaf 5014110)) (.fork (.fork (leaf 4473321) (leaf 117110136348821)) (leaf 4506063))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 139103322218709)) (leaf 141304224555201)) (.fork (leaf 4210951) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 817101480593356630685620125706)) (leaf 47830836371463)) (.fork (.fork (leaf 112706183635021) (leaf 46574649350)) (leaf 599))) (.fork (.fork (.fork (leaf 4276485) (leaf 58384687)) (leaf 139103322218701)) (.fork (.fork (leaf 4522451) (leaf 4309347)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4211027)) (leaf 4522421)) (.fork (.fork (leaf 453979579121) (leaf 56875785)) (leaf 4391281))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 58384753)) (leaf 4358525)) (.fork (.fork (leaf 123709085556881) (leaf 841863304062557166928214392852)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 56335047)) (leaf 69827243729007)) (.fork (.fork (leaf 4227361) (leaf 673482905652448238364382052364)) (leaf 4260129))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 70927023743041)) (leaf 4407783)) (.fork (.fork (leaf 53332690018391) (leaf 123709085573321)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 62127843434569)) (leaf 4505993)) (.fork (.fork (leaf 4473239) (leaf 4366867)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 123710025179345)) (leaf 85214231765019)) (.fork (leaf 96218744217647) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 64328208916533)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 4391269) (leaf 119311307448473)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 56695539)) (leaf 124808194449539)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 53332555702301)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 38521659407)) (leaf 72019286728707)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4571571)) (leaf 4268551))) (.fork (.fork (.fork (leaf 51809779796) (leaf 881482221023039860632889884708)) (leaf 4260161)) (.fork (.fork (leaf 4506093) (leaf 47832447000599)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 4334095)) (leaf 665)) (.fork (.fork (leaf 55614063) (leaf 469148033815)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 455724622579) (leaf 2698708711537573147103288501221146424141955106)) (leaf 4555181)) (.fork (.fork (leaf 4325729) (leaf 51129505521691)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 85218258280459)) (leaf 141304358985975)) (.fork (.fork (leaf 44535388905489) (leaf 53332287234073)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4374809) (leaf 131403384938543)) (leaf 931005867666333555936184696888)) (.fork (leaf 53331750035473) (leaf 4407751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 58384657)) (leaf 138003407855771)) (.fork (.fork (leaf 136901614280873) (leaf 72019286745091)) (leaf 4210991))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 100617327796375)) (leaf 105015105675311)) (.fork (.fork (leaf 53332689936415) (leaf 65427317907527)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 128108474425541)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 58384737)) (leaf 4243739))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 50064736314)) (leaf 4210999)) (.fork (leaf 118208171548823) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 96210421866511)) (leaf 4342093)) (.fork (.fork (leaf 130307497500845) (leaf 105015105904783)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4243787) (leaf 30239321546759)) (leaf 114912455172233)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 136904835899561)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 455858856691)) (leaf 99509627953173)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 53331750412305)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4522453)) (leaf 926053502972486242928262037558)) (.fork (leaf 655) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 58384765)) (leaf 4227429)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1138976170440675999679115264076)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4407683)) (leaf 98)) (.fork (.fork (leaf 99515801968661) (leaf 53762445)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 827006209981051255601953849358)) (leaf 54532587)) (.fork (.fork (leaf 4276601) (leaf 85221748859011)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4374829) (leaf 140203773255855)) (leaf 120407194820635)) (.fork (.fork (leaf 4432411) (leaf 585)) (leaf 48932092846103))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1178595087880760525202285363292)) (leaf 458812007165)) (.fork (.fork (leaf 4587973) (leaf 53221707)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4227401)) (leaf 70926621139049)) (.fork (.fork (leaf 128107132035271) (leaf 4309255)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 131404458745903)) (leaf 99517413531813)) (.fork (.fork (leaf 106115691372719) (leaf 121510330736797)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 476933612333) (leaf 911196409186092210183895384112)) (leaf 140200686117039)) (.fork (leaf 18143888236565) (leaf 131403384971311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4456929)) (leaf 4506001)) (.fork (.fork (leaf 66526426882073) (leaf 123709085556937)) (leaf 4424093))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1158785629216065251710269030484)) (leaf 51132458639373)) (.fork (.fork (leaf 51132995575877) (leaf 54843921)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4243797)) (leaf 139103053652125)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 990414902064898750246649167888)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 4407727) (leaf 95110776004621)) (leaf 454248047345)) (.fork (leaf 4588027) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 62127843418185)) (leaf 123710025162959)) (.fork (.fork (leaf 107211712913411) (leaf 53331750395921)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4424193) (leaf 101717107974297)) (leaf 53332690018385)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 53332287348761)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 96210421899279)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4571529) (leaf 113810124972175)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 76424849481731)) (leaf 53332287299617)) (.fork (leaf 16079734143533146123) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 136904298930389)) (leaf 130)) (.fork (.fork (leaf 4538769) (leaf 4211019)) (leaf 4596271))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 127008962797667)) (leaf 55253571)) (.fork (.fork (leaf 58384725) (leaf 4506057)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4407707)) (leaf 4210967)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4563499)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1148880900271092483464258715728)) (leaf 4407719)) (.fork (.fork (leaf 4522431) (leaf 4407779)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 12645390409731)) (leaf 473846227747)) (.fork (.fork (leaf 31339772813353) (leaf 16084304263614980227)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 53331750363153)) (leaf 69827243532351)) (.fork (.fork (leaf 44535523123217) (leaf 4260113)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 679)) (leaf 54494462076)) (.fork (.fork (leaf 141304358985951) (leaf 812149115899509319876720754696)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 43756789853) (leaf 70926621089889)) (leaf 4399639)) (.fork (leaf 931005867408065628105368862776) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 1119166712108022117865006071876)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 141302345490653) (leaf 114912724066501)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 92919001391241)) (leaf 70926620958785)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 135805726941411)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 69825498701903)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 141304224751841) (leaf 48934106112023)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 134702859460661)) (leaf 122608365592731)) (.fork (leaf 437334549187) (leaf 131405532487823))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 55810695)) (leaf 69826572574767)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4342041)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4227393) (leaf 99517816152117)) (leaf 4530727)) (.fork (.fork (leaf 122609976598687) (leaf 657)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 66524816023605)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 68725718556701) (leaf 61027123585063)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 450892194535) (leaf 53286355050)) (leaf 4596271)) (.fork (leaf 99517816021045) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4522489)) (leaf 30238247673863)) (.fork (.fork (leaf 4571561) (leaf 970595771292620742025836265480)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 68725987057749)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4440475) (leaf 66524279119897)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4538829)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4571575)) (leaf 4301323))) (.fork (.fork (.fork (leaf 58384681) (leaf 4506059)) (leaf 4292939)) (.fork (.fork (leaf 99509359501333) (leaf 473711993635)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 41743278143)) (leaf 85214231748619)) (.fork (.fork (leaf 4440533) (leaf 625)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 136904298930391)) (leaf 443509318355)) (.fork (.fork (leaf 141304358969569) (leaf 66528305913909)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 467671458581)) (leaf 4407759)) (.fork (.fork (leaf 461496689413) (leaf 4440501)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 35736342749209)) (leaf 4473241)) (.fork (leaf 4227417) (leaf 127005875364007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 463107498759)) (leaf 4358501)) (.fork (.fork (leaf 57056031) (leaf 79724190736521)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 4555263) (leaf 95118829920301)) (leaf 35736342749201)) (.fork (.fork (leaf 117111747322053) (leaf 4374849)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 58384719)) (leaf 615)) (.fork (.fork (leaf 4571573) (leaf 64328745918563)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 841863304062557166928214507588)) (leaf 47833655336967)) (.fork (.fork (leaf 58384693) (leaf 4473257)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 54319569)) (leaf 635)) (.fork (.fork (leaf 67626206978075) (leaf 445120127705)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 470893077275) (leaf 16084238292916330507)) (leaf 43432789811215)) (.fork (.fork (leaf 96214716899371) (leaf 7129)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4571565)) (leaf 29140078370853)) (.fork (.fork (leaf 4522423) (leaf 69823216607263)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4571523) (leaf 62127843434573)) (leaf 55958169)) (.fork (leaf 85214097530891) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 470624609051)) (leaf 4424105)) (.fork (.fork (leaf 55531042021381) (leaf 4243741)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4211043)) (leaf 134705812644067)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4465183)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4505987)) (leaf 134705007239381)) (.fork (.fork (leaf 134704738771141) (leaf 99509359386645)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 55450203) (leaf 990405230067978467210733617168)) (leaf 4276521)) (.fork (.fork (leaf 464449839883) (leaf 4276581)) (leaf 4522461))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 87421577519247)) (leaf 123710025212113)) (.fork (.fork (leaf 53332690051161) (leaf 136903762043093)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 123709085573325)) (leaf 61026049810447)) (.fork (.fork (leaf 443643552467) (leaf 87421711769627)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 460154348287)) (leaf 4227353)) (.fork (.fork (leaf 100617059377319) (leaf 86322064891931)) (leaf 4522391))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4522495)) (leaf 127005875314855)) (.fork (leaf 35738356228129) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4243757)) (leaf 70926084153425)) (.fork (.fork (leaf 44964896879) (leaf 4358445)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4571533) (leaf 42280214599)) (leaf 4588031)) (.fork (.fork (leaf 53008689) (leaf 1158785629363652716749034913876)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 452637237995)) (leaf 141304358772929)) (.fork (.fork (leaf 21441483431939) (leaf 4342101)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4456857) (leaf 4588003)) (leaf 53330676293649)) (.fork (leaf 631) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 66527500509225)) (leaf 80823433846787)) (.fork (.fork (leaf 56548065) (leaf 96211495673871)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 62129856716879)) (leaf 4342049)) (.fork (.fork (leaf 641) (leaf 106115288703129)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1084492905179650891422031331382)) (leaf 52229017165851)) (.fork (.fork (leaf 57662313) (leaf 4268551)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 127007486189767)) (leaf 861672762837928402911926845468)) (.fork (leaf 53959077) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 70925010083873)) (leaf 46734143692805)) (.fork (.fork (leaf 47832447049751) (leaf 1267728283084220674327277469824)) (leaf 55056939))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4424137)) (leaf 4440531)) (.fork (.fork (leaf 48051224604) (leaf 69827109511223)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440499)) (leaf 114912858284177)) (.fork (.fork (leaf 58384665) (leaf 827006209981051255601953849414)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4325757) (leaf 47830836387863)) (leaf 4407743)) (.fork (.fork (leaf 4456905) (leaf 112705378295877)) (leaf 47834057990151))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53328528777233)) (leaf 101716973658265)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 130306155323469)) (leaf 4473301))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 673482904471784551806394269704)) (leaf 136905775440087)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 99517815234611)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136905775325399)) (leaf 4301323)) (.fork (.fork (leaf 444985893593) (leaf 35736342732825)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 57072417)) (leaf 445254361817)) (.fork (leaf 4260169) (leaf 140204578693311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4260217)) (leaf 4325725)) (.fork (.fork (leaf 70926889525313) (leaf 70926084087889)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 135805324288227)) (leaf 57088803)) (.fork (.fork (leaf 14844279480323) (leaf 836910939368709853920291733522)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 124808731320451)) (leaf 35736342732817)) (.fork (.fork (leaf 53330676293661) (leaf 1247920940039705221737177874552)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4325659) (leaf 688339999733990172990103502854)) (leaf 866625127531766708720460546126)) (.fork (leaf 70927023825015) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 125906229502117)) (leaf 437603017411)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 127005338443943)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 95118293082253)) (leaf 35737953542169)) (.fork (.fork (leaf 53823291506) (leaf 70926889590881)) (leaf 70927023743087)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 693292364427837482149534138376)) (leaf 4407731)) (.fork (.fork (leaf 55528894341157) (leaf 123710025113807)) (leaf 4538755))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 1257824460501553204927940493436)) (leaf 111610833232003)) (.fork (leaf 136901614297269) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1129071441200555326253214793800)) (leaf 140204713140347)) (.fork (.fork (leaf 40132468775) (leaf 87421577420827)) (leaf 4571537))) (.fork (.fork (.fork (leaf 4489629) (leaf 4309289)) (leaf 53332690001951)) (.fork (.fork (leaf 140204578660475) (leaf 464584073995)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 47782756376)) (leaf 4309317)) (.fork (.fork (leaf 47834058006599) (leaf 70926084202601)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4473337)) (leaf 4522491)) (.fork (.fork (leaf 114908697059465) (leaf 4506065)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 812149115899473287231209766920)) (leaf 139105067245805)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4424089)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 53598585) (leaf 478275953455)) (leaf 127008023060679)) (.fork (.fork (leaf 58022805) (leaf 54499815)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 54155709)) (leaf 457066963705)) (.fork (.fork (leaf 4391295) (leaf 1010224360840251973481320742936)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 56154801)) (leaf 96214716899343)) (.fork (leaf 4473335) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4440549)) (leaf 105015105871919)) (.fork (.fork (leaf 4588021) (leaf 4555237)) (leaf 671))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 713101823203226734181090525200)) (leaf 56171187)) (.fork (.fork (leaf 57105189) (leaf 633)) (leaf 4243715)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 432904823479)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4210971) (leaf 4243781)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 40266702889)) (leaf 39035280089091)) (.fork (leaf 68727597867061) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 53332555800609)) (leaf 86322065793051)) (.fork (.fork (leaf 7194383321030331514884) (leaf 15971647750865510403)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 54696447) (leaf 39058595863)) (leaf 136904298930377)) (.fork (.fork (leaf 439213826761) (leaf 4587999)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 119310501748873)) (leaf 46732801122309)) (.fork (.fork (leaf 99509896388629) (leaf 66528037642313)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4424185) (leaf 55630449)) (leaf 131407143362735)) (.fork (leaf 583) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34742798d1e9af7347c0708d1c9af3347c58a8d1c9aef347c3b28d1c9aeb347c1c38d1c9ae7347c5a78d1c9ae3347c177831c9adf347c442831c9823304468f4d6d9a3e0c2c68e4d6b89fe347a6b4c0eb1a3d359e5908d1e9acb1ddc68f4d638732347a6b0c9151a3d357e3da82289abb347468f873509e617e41aa88890f81356e3a885e70c72218c16389df032625a450984df0115356647983289aaf126426d4d559a3a24ec22789970e5a004c6a9c4150b8d345668a864706dd353e4688d1f1846348269ec3f718e631c469d8883164a19845da8d310f3634f42c84d5193f61dd43018d490cd213b46a88d15199a35141d884fd06de1014323852f05ee059c6a74d5186be116c1b74d4f8b7a09326a4c9cf199a35226a6c2e9110232ec65f89d89a97273c6a4ca53049935166888b67189a312c16c81cb0f92345a6a3cd2f17de2fb45f38d4717da2f9c69d830f1916323c6a286fa9a8f2c946468c93061e1bec3f280d89a8b2ec43f282ad1a872c2c6a0c661168934fe68789c517e22fbc03a84851446164459288bf08de34f652584ac9a7734bc1fb80d911061f9433086fb168a3254691c2ad17612eb654a86eb06252ec65668bb117562eb45118591013214925d8cd0f138a045445f809914462ec42c84d399a6a34bc69c85f1161619844b880d91a362d1415680991a4616445f08c8f061d348e3ad85f11616198406c89711a4534e66978d3512e217c406c8be517d634de1878c8b0df534d63ad8d2f84c234ce49e82ad159a34c46998bad176234ba699cd33066e213449e83bb055a2c9404c8c6f0b2134ce08a8525138a343c5d58a229a632ebc5d98d2f9a1e288c696c8bf138934ae1af845b09d934a62728c97192234a2692c9cf0d52294c4638d249a532e0c01c86e30df62f841874d27895a1642692c46519920932691c6fb1a3632545a28591055a0262690c2af00ed34765648d1c9a3f1c5468ec8650985346e68d8be117d20c3c6468b249a371bec6458c93061e2f8c5924d1989b6312443c4d1789b633bc43c4d1595ea344e5388d1196ce0f82687c7b50cf934363e786149a17073430a4d098d961852683c2db0c29341643886149a07134c30a4d018c96185267fc2430c2933f622f861499f700fc30a4cf9966a185267bc7850c2933d6149861499e7185418f820499e318544d4820499df185420f820499db19d43814ceb84e61c0a674c8250e05339e4fe88a899cb19544544ce384a222a2670c04b1151337e59d88a899bb1e444544cdb925e22a266cc5a91151335e56088a899ab22cc4544cd38a2e22a2668c1071151333e3fe88a8999b22a4188850a999722a4594850a999322a448d850a998f185411080fc998b185421980fc9987185400c80fc998318545c680fc997f22a4457841a997b22a4289841a997722a4081841a997322a44d8841a996f2b843814cb588ba1c0a659c703007a0c72658c70307520c72657c703124e0c72656c70305220c72655c703106a0c72654c5bb01f9329e0d380fc994b1a9c07e4ca390ae03f2650c43d01f9327e00e80fc993b13ec07e4c9b81fa2c744d24c9981fa0e544d24c9781fa162c4d24c9581fa287c4d24c9381fa19dc4d24c9181fa09d44d24c8f81fa11fc4d24c8d81fa01b44d24c8b81fa2d5c4d24c8981fa22d420d4c8781fa146420d4c8581fa042420d4c8381fa26e420d4c818fc61c0a63fc3f50e0531f64b7870298f7106c2f780fc98f3106c0ef80fc98ef106c54580fc98eb106c37080fc98e7106c50a800098e3106c135800098df106c23b800098db156c1024c6b828e0812634c9f50409319e328820498cb09241024c6388c60812630cb390409317e3c4820498bb0ebc1024c5b810e081262ccab90409315e192820498ab14441024c53840a2e8430a4c51840a201430a4c4f88260812626c205062a1852625c205165a1852624c20512421852623c4b906393116053831c98872b6418e4c418e520c7261fc34d063930f646a831c987718242854c3983e6142a61bcaa70a1530d637c850a98670c342854c31913a142a617c50b0cf622a2616c27d0a1530ae1028169134930a61028a0d1349309e102866b1349309610282671349308e5be831c98430c740428702983f1c1c18e4c1d863a0c843814c1b863a14343814c19863a04043814c17863a26ac3814c15863a200c3814c13863a03d43814c1189ce0c72607c5fd1349303654e89a498171bc44d24c0989ee2692603c0e51349301658c89a498071dac4d24c01903a26925ffcb5313492ff63d489a497f70f2c4d24bf9934a217407e4bf7934a028c07e4bf5934a2b5c07e4bf38e4e26925f8c9a511a603f25f7c9a5025e03f25f6c9a50c6e03f25f5c9a5088e03f25f4c9a5005203f25f3c9a516e203f25f2c9a507ce03f25f1c9a512ca03f25f0c9a50bc603f25efc9a50b1a00025eec9a502ee00025edc9a5144200025ecc31d076a1c0a5ebc19906392f56521831c97a71a5c18e4bd1854a0c725e7c84506392f36250831c9797000456289a49793000438889a4978f000419789a4978b16fc0004bc394aa00025e0c6ab00012efe15b8000977b216c0004bbb804200025dcc00113d6106a5dbc24100012ed6000892508352ece0008a3308352ec6000868b08352ebe000849308352eb6000808308352eae0008ab50835) (q (ReplayFast.packedGroup 6 0x3cde20a864e9e6b37b439689a11e672534798c57b00053b763ec857f1db93cbe71987dd18c208d2796c9f700cd3cae263844309113ca61b789fb1e4f116c77b4f259c6a14a2791c47b02353c8671e866c9e3f33c426d836f13f61b1c40b8551170e2c42773c4811dcd3c764b484de9c933524724836e9e37172446b4f1981ce3c5e0be841c9e2b39d44874c899c4e322274bce971a693c4e29086bd04b13c4620a876c9e1f154468bc4cd0d8e257c68b4f0d86061d0a785ce2110453c2620a8ad49b7731d46dd4f079c920dba782c3570fc93c0e0c9808b0b920b9429f87d89d8f3b1c1b74f018b9214fa77fc8e910553bf63ec8edc9df70c0c58d4ef9902e216277bc4ed0cd13a5674a8aac9deb37d44f74e8d9b8a3a32779c44306913bc62818eef86ae05fc03d86c09ddb05fc03d8a669a3f385468f4d1d963e2d62636cc6518da347e25488491a3e05b468e4eeb97223ba619f8d1583523af675e8d1505ed3b6606589691db2277a773c6b702a614fc772c7d910f53b8e27283f706ae3b3676686c09dc31f642408edf8d6e14fa6a5cd4b131a012276ec2e501153b6e22d8d1301893b6635b8a610a7e064c3ec8ed305ca0c9c0454ed79bce0c6276ac5fb0f593b4e59b8ddb0f0d3b46450891c9d9f2c2c2f8854714ce3b3603d89b302fe22dc30785029d97140c0bf807a9d93110c0d54ec799e2136c695c9fb1a2234ac3344e979d2e0b3a644cc89197e33141054ec582422a8a761caad1d83219c079868316bd3afe46386029d7b059c4fd4ebb8886102275cc12108c93ade37f8eb596560a143de84c51a693ace720854710ce2d7c34180f3155a042c42182530cae1a5428d88b70822183c4508503123a05fc245807b03821b04576835700721f942728b0b02be198468d8a4b1a4e2c945a282ad1d120ca2758c9df12d13abe2fd82069d5b37141004eab85963aa64d98215116e266274fce9f1756288c2928d390a8e219c5af868301e62ab408589b29d4f314424c4ea59b8e332c20487f707162c5c48586491b6631d463c8cb49a7734bc69d87e5164a324c37d4ea3979a382c1ee8ea1837630141644e9f9a1e271408a8d390a8e219c5af868301e62ab408589b29d3b394c5924e9b90ce26cc5af810b0d062ab40794e739c3232dc5ce842b162e0c0c324800b1ce53a663308883061d3a5e5af868301e62ab474ac10b1365397e72f8ba69d2738a41938a131b7e0632748c41d1d0e07e2747c42502fa2892746cded1341349e5da8d271a613a2e6d1833911a2121a68dc3f70f3611bc3308b0b11061f9468d4e799c3239e2744cc7117613a1e54d821a9d0b31fc1d18e811cde2aaa741cc7f07463a0473783129d0331fc67685230746241273fc415174d39f663f8cbd19722aac7378a0a9cf723a45864e79837a264273bc225139a2c5c41585cc9ceb110c2634e739322177465a4e7195361092737cb0d11d22e72736c2f1175a39ae2fd861e9cd30e3c733c8e9048d399607c824711d21842731c82b144a2c5c54d89cd084a08946e886f69cc31db472fc41500253976215857b0015396e5d38e59882a2e5269ecc7318e22c945da8be91a62164469e84ad1a36292c3f28e550f35395e5a28b249a872f845f186fb164a1f946a14e5596161982729cb45055934d60fa89e503c234d2728c465049a294c0904e4f89b60dbc6888e4d86be116a725ce4310f1392616c835f08b613b433489fa9c8f154436384da9c8b094c065896913be218c5ac8b1f0c061aa46a4852f080a13f424086b70a7e1f6443d81530651390e5b387c89a2334440e54d139a2602ea720c9711a6934be06c8d2e9a6728246994e3f8f6a299271ec0b315c938ee39a83549c73236c2a14e378c7e08da71ac453006538ce5bd87de9c630fcc4b64e2f8bda076a716ca890db938ae17488809c5313840694e27960a1d52712c37711f1388e2b681589c43119c02a4e1f967e1e4a70ec3b7126d386e2d8819a9c33291c34c4e178552211a70ac4a7012d384e08889be9c23188c10f4e0f97161fb2706c3ff12fd382e54a86ea9c130bf44494e078bea3472702c1e51a39380e5488d1c9c031b9c68e4dff85ea34726fec88d1a3937ee3da829a9bf31ed441d4df78f6a12726facd1d09821c0a6f9cd1d015e1c0a65bccb71a3937c631d8d1c9bdf08cc68e4ded889e34726f5c02f1a3937a65bb8d1c9bcf1f6c68e4de587de34726f1c96b1a3937862f48d1c9bbf076468e4ddd866234726edcd1d1172347a6eccd1d0a3a347a6ebcd1d021a347a6eacd1d1376347a6e9cd1d043a347a6e8cd1d085a347a6e7cd1d002a347a6e6cd1d0fd6347a6e5cd1d07f6347a6e4cd1d12f6347a6e3cd1d10de1c0a6e2cd1d09961c0a6e1c7b5012137065618d1c9b7f1c3468e4dbd865a34726ddc7b5170136e63da8a069b6f1ed432f4db58f6a11b26d9c7b50b02106a6d8c8131a3d36be2388d1e9b5b016c68f4dab968e347a6d4c79d1a3d369e1df8d1e9b4b347c01a831c9847308c68f4da39a3e1f8418e4da1960e347a6cfc7571a3d36761bc8d1e9b3723ec68f4d998ade347a6cbc15b1a3d36565018d1e9b27197468f4d9184b6347a6c7c4691a3d363668e87ef1a3d362e68e84011a3d36264c08d1e9b0f347c2fc8d1c9b0b347c54b8d1c9b07347c3768d1c9b03347c17f8d1c9aff347c44a8d1c9afb) (ReplayFast.packedGroup 6 0x1b140bf81f500f63b8c75986c102be1bec1ab8ff30e2634f4821863d00622d143bd80c10aea31f41128dbd113d410e4608a6b006141067e88843009e1d442f38639015a1ebc648903d07620e5c4fd8d1106be3c9c4c680490c062c7c5ac886313be25a406582530d2a0b1c5518f6d0aa233d4347838b08c218ac6f98c8b17ea3a2465f8cb918e631c43b089410afa136c0c986c71da637042ec8e431c5a2acc43c89b303ea3b8c759815f0df63fcc3898b791182089463e877aa07f18c4045503d9916312c26d8fd11086013c3a885e70c7202b43d78c4d136621e481e8e4315461b1c2a88f6ca07b32446478c8d12260e5c5ac83b110c62fb40fa89df0df625a40658eb2a07732f465d8e230c8540e67148cbf197205bc700892aa06f31f46488dc51c1640dc2688b69132e1ffc5ce838b162e1a3c3248cb519f233d281bc5331f8b384c6e28e0b1f8a265a81ac70f082140ce6268c4b1fdd34be697830ea06331dc63c86ac9f4b332c6668fa508c940be70782c49caf30bc6b78d7f1cad40b66d181330501348e09c83f709ca057c64d8d431a4540ae23d8528a053368c4b1847b11860a047c7cf8f09613ad60858eb4a04f38ec6c38d7d16c940966118bf51ad22244136502397ea09b2810ce450761407e4308dd115bd40761fb8d3b09ca16440af84ad1a36292a80dcc3f0fa227e4314501990ce2d7c34180f3155a042c34a8a41116e22c430790179b2e3bb280acc2b184a310430585b8a0272d1434e4e57932635f41098d5f0bb60d0269dcbb517722f945f58d37176234ec33082ad191a395a69dcbe517d634ec187501195ee20dc60f500f80ea121471f500d9452165c1b084cf057e24641408077180e2ff45f9500b813a40263438596a00f24c425f500592262d62801c86313bd400660882869fff344c22d836e9db73b6c1b74ffd8f6a097a758c0cb10c63ac27fdce23197632f41ac4ff99896313468b4ff78aba35f43a34fc39c263f0a7facbe517d634dc09c886716be1a0c0798aad021626ca7f9c0590b6a0684693846f16493526354852f080a03a413b81b906a200b436c89ff11e621ec19487d91a9214fc30186b70eea12027f8c1150a4a27145118bab1a1d3fbe7838fed9a56392a7f5c9a3030e35c42b0828705ba14a27f4c85309053f9e32b82a29fcb30bc7098d6f16c2060457b89d10ff2357c6c389929a8b15446128c29189631346a28d170e7a0c6c0628dab04113f8e1ab8fe18c1e3b2e76586c09a6f0fdc58588830fca34da793c36f1e4e35227efcc3f088a046a7eecc950e721dec0d08bb09fb732dc70c89909fb332f465c8ced0e3224127ebcebd192e231c090860314a619a427689b3116e1a5412980cb12d2277c4318b59163e0ec4726cd451c9a0dba7eac91316b2218c4ef89b312d222dc0658fd384a61a527e8ce9f03e93f3e65b8e191549350655288b09a87326c64c8c9719220fdc68d8d4314960c3c69388831a822c927e6c07d1afe256268cccf319e2344616c8d111c863462761c10b1d853f2e2bd842a9f9321ac2944fc7979e1c6c4a74fc59cbe26827e1c93b1d1934866118e191b3614ec6904fc18a0e374c5574fbf98222f143424fbd9c2624ec7db4fb99c32368c7dc4fbb91de1c240a44fb9938e366433f4fb79b8a268472f8bac9d773aec2634fb59f4639845d64e87884a3a1c5d64fb39b3a1a127d8ce0b0f32166463f87391c3e3e8c73081f89f5f38a465f8cb91da62d7477fceff048d3eb6705865903753eae52088b09f530b6439e4fa7996e1bdc0bc89909f4b093475e88c69f4732e465d826e9f4328ac7a44f9f85ca2a143ec81530a7e0ca435b8d5109013e766fa852319da27ba7cdc38b1736333a7cccca912a93e5e65b84b712a207c27cac1c115d93e4e70c8cb713213b8620a899e9ab30ec4775827703720d4401686d913fe356443d8d511dc134ae67784db1a560dba7c8c4831f1f214c1ce4f8d9df625327c5c1bd1eb539062a38e410df53e261628f879aa62e527c2c02b0e162d52796c1d71e593d2670c8cb70b86148c7a44f8395ee1e7c2594ec793f619a476384ec9ddb140c776840c9f0321ec0a94f7f8886033a763ccf31d8d3df66df8a130e593b1e7638c4910f20dbc7218f7b88b60b641af4f799b5e2e8a7bac5d91ee93dde2a884cd1eeb1b1c4af8d189edb27ec6668f6d044d3dce71082709ee3242456f4f6f8bb239227b6c36f170e09345888f6b902e0ad27b4c54905393d9e43181309ecb094c5208e9e9a4b34943014f6386c200246274f61939e180a7afcc130d593d7670c89909eb732dc70c89909eb332e465d881e9eaf38a45d14f55985a313c3bc868704193d4e2fd82109ea316ac4584f4f9a92180a773cee706513d3671c886c9e971adc46b829c9def3bdc4fd4f498b9a3a3c37b4f47936622dc3074f45818a136c688873c9e8739d43ae4f418aa221e44af84cc9e7f176416c835f08b60dba794c52f1e521aa278fcf070d5214bc202877509fa180c1d889cf1e3e216279ec5791966058a75bc6211d6d3ad60fd8eb49dd33ba400f4d35859e34d2775ceeb0611345668a871e9d7b3af42de4d178bb2345a767cb11170e0dba74bc2530d2a146c20888a1123a122c2e78e971d9e0d5c42186610cae0ca47448e531a793cee1948f398cae210a749cdf519da38144f78e9306ca))) (q (q (ReplayFast.packedGroup 6 0x412c2048df31dae37ac3d190409daf18ac20482530d2a22dc307850302fe01ec533886716be1a0c07989991aae12f423084170eb2031476b84091bd23f6c165843f042a411425e8417199a332c6e28e131d1a184c5a18f5ca08b10346088a8d0d093b5e44f8ed7197e32e48228dab068a030c2e950458326044c7698dc10b4238b423a8d8d0ba621dc0454ed7881a371476b8c8b18e631c482283451aca23bc0a48c030df63acc0fa50459be62fd465f8cb90326044c7698dc108ea089463e8db69daf3b5c6668ccb197e32e471a8add1ed2064c08984751da53fce8268fd11086013c3a885e70c7202b43d78c91207a0ec41cb8aa31eda15447ba880b0832268c59889fb1a220d7c7938603163e2d6443189df12d2032c1298a410d2a137c1f68131058e1cf467a868f071611843ae8a5f19163fc469c8e89055a31cc63888b11b463fcc7e88253148222c47b685511c861b1c26d8da3197e32e41178c3f208a412462c901909e2064c8238ed3018a38b423a8d9b0ba62bfc0455019997a32e441e8f3d1c4a255c08d882105393fce43c89b3116e183c281817f03ea01ec2a38ee31d661b040af86fb06ae3fcc2a28d3d168a15d480c8fd11482258c4585019a05a362c80c8d991b36227c0628dbd07121cb449d84870a4e1dea821cc110f06061c4b9848d0a96347a825cff11a72151c0fa4f699b560d142e94f5d9c6a2b726abcdf31b16355c3d180c51b2a08541658f5c9aaf362c6f99040a08b38bc0898ea71b5e064a7bacf75099941366f98c9119ea1a3c1c5840913f63f44421804f0ea2179c31c80ad0f5e40f41d8839715463db42a88d110e7a0d7c7938603163e2d6443189df12d2032c1298a41131a012482690451aae38bc34a84cd19163fc469c8e89055a31cc6388f690196094c34a8e89055a31cc63885d91c862cc45598879136622dc307850302fe07d403d8ee31d661b0437d83571a7a2d142ba904a9ed31b1c26d8c4910f226cc4af88b7051e2cc4307850302fe07d403d85471dc63acc36088670df60d5c5af8d3d0d062d14079857513323da470c9041154a37a43a98deb113e085406281170c0a027c7fb4f699b4a22c419c89e1090d412e389904b208237a46f5889f018a045c04f8450a0973f440658253148222c46d183390a8a121a820ce190ded355e6ab863516de41026abc4db0d8e390c43c8a7907ca410645880c51bd61bda822d045209a3f44421804f0ea2179c31c80ad0f5e324481e83b1072e27ec688835f1e4e26340248603163e2d6443189df12d2032c1298a4115463db439e8cf50d1e0e2c2048df320823f441298a411eda15446f98e430d8e136c31a8b6f116203146f586f6a08321e453c83e5018a22c46f586f6a08b3f44421804f0ea2179c31c80ad0f5e324481e83b1072e27ec688835f1e4e26340248603163e2d6443189df12d2032c1f682c715463db42a88cf50d1e0e2c230875d0c5632f465c90451fa2210c02787510bce18e405687af192240f41d8839713f634441af8f27131a01243018b1f16b2218c4ef83ed058e2a8c7b6873d0aa213346668ccb19ea1a3c1c584610eba32f465c9041107a3cf46408e2504ca30846ab86c709b63124483887906de411c4af845b018a268c276901b0cd23942822d04910f2312482284db107a3cf43638c811c4a09946108d56a093390c82486c7187e136a826cfd11086013c3a885e70c7202b43d78c91207a0ec41cb89fb1a220d7c793898d0092180c58f8b5910c6277c1f682c715463db42a88cf50d1e0e2c0b584610eba32f465c8e3d141e41347179041107a3cf46408e2504ca3084823890709b6355c363504d9c7a3f44421804f0ea2179c31c80ad0f5e324481e83b1072e27ec688835f15463db42a884cd199a332c826904b193e32846488cf50d1e0e2c0b58e3d1032283c6f58fd11086013c3a885e70c7202b43d7903d07620e5c4fd8d1106be3c9c4c680490c062c7c5ac886313be25a406582530d2a137c1f68131058e2a8c7b68551199a332c51a8b1710d205d4230875d0812297c6458e89055a31cc6388c4909b60dbc4d986c708b622dc2ec84ed0c1e2acc4d186690a0605fc0fa807b1dc63acc360815f0df60d5c7f987131a7a2d142ba8f690d8a410c31e80310ef638b4060889f20721cb40c983b9207d3da61268a530242119461e8f69197a32e441e8a0b1c4a3c8a826c8791c86257c363880b09b636941b7845b09da19a461f8ea71b5a11940908a530499355e2ec8e4313463c8c43c5047997e32e40c98dc11c0216827b4cccb197a32ec50e8fdb10a211ec465853302361cec7b4504b9c7a3f44421804f0ea2324481e83b113f634441af8f270c062c7c5ac886313be0fb42f38639058e02b43d7839715463db42a88cf50d1e0e2c230875d197a32e48258e3d1fa2210c02787510bce18e405687af192240f41d8839713f634441af8f27131a01243018b1f16b2218c4ef896901960b1c5518f6d0aa2133467a868f071611843158cbf1972411443c8e4312be1b1c40584db1b4a311c8238d56a09720f479e8c811c4a0994610904910f2312426d86c70bb2268c7915049899a32fc65c8e4312be1b1c40584db1b4a3a9c823cd8d1b5e064c6e085a0a08b094c34a8f6d0aa237cc6458bf51d120ab46398c711892136c4d986c7116e17643078ab30a06) (ReplayFast.packedGroup 6 0x4848198a529e1b332c0a5846515fe136471a8c4111c6268c45385091c16325c65e8cb91cca0ec46138c2518562a3c44581d51c123a140d24e65a0863b5c71981f513f632fc65c8397163e2a8c5ac81211fae0b1c529860f0cd2140c74b84ed02fe10347ff807b018a1b046fe8def06ae3e7469b81931386206c7328ed29f3b314465e8cb91d023e7478684e89a7b382c41e8ced0e7239f27f1ceb3192e354424086b703ea04c446b886312d22d640658b1f04a626cc1d88695116e3f8c6a34d379ab2343c6778c971a8e0ec4693866117ee34dc69e83f709ca057c23789fb1f323dbc2848eb91a1e34f41fb84e502be11bc64b8d4707623e647b785091c163f74693866117ee34dc6a884810d6e3f4465d8cbd08f63c1c6ac8d0f1f32325c6a383b11aa2120435b853f1f3e343c71a8d3d07ee13940af846f192e351c1d88f991ede080c18d8509030e349c3308bf71a6e35a47148e0b1fba354424086b7197632f46658bd71122419404584df12d2277c46b886316b22c7c30190671c4a279c14e815d11c2131c22181ff1f4a36c44fc8c35174603147288e2d1bfa0aec6f780f89ca330f46b8840d0ac2264c6bf8b60a0cf31042598b991f493e7e41e83ed16ea277c26f886301162d640a58b1f1f4a180a783cf0720be2f5c62088910a52230c8328e2513ce38f44b1808b09be3e7c4b48a4111ae350414e842502ba05f453488e09d7321e472182d906be3c9c3018b1f16b2218c4ef896907da137c82f808b17ae22448324f079ab2343c69e83f709ca057c2378c971a8e0ec47b782031aa2120435b853f19960fb45ba89df09be218c0458b59163e180c7d28d711b62265461e89929a8337d445881bd1a81345e6fa8cbb197a14a44618e2511c638f44b1829d116205740de88e11d763502777c8cf1ddd3dbe8218d591a1e31441cb8aa31eda15446668ccb0bb23dbc68b8f070c0611ec58f8b5910c6277c4b483ed09be417c0458c4110d609342948a5302963ae27ccd0431d6635647058d3d07ee13940af846f1fba31446fa8c971a8e0ec41cb8aa31eda15447e88cbb1972387c07b8f991ab2349c1fb84e50aea382c69e815f08de3f74833889f19de325c6a383b1030e10647288d270cc22fdc69b8689204a106407b8e1f1ad2382c69e83f709ca057c2378fdd19de37d464b8d4707623f4465d8cb9159e418c0c380811a6234ec3cc903f081a09fc60881e31f65418e37e8013085610542bd876d001609bc7ac857f1c6a03148318da110f23da47218f071c8a290445881bd1c7a3502728c83d07da277c4318b59163e180c7248e4310f239443cc840d182236745b085611f49394607b8e1f1c1632ec65c86fd002610543b6826f1eb215fc71a90629f3317647b78d1720423c1c301847b14822c7c5ac886313be04c41f6905f1f3238d4728840d0f321bf4730881e9f33310465d8cbd0a52230c4f38e3d12c61b3c14e80c502ba15fc470906900161a047cc8d40a0d315ec361506781ee387c7058cbb19720ee448486fd1cc209ba832cc41155221ac2595063818a36846d583451ed231741ed50619c1e1bf4009842b082a15ec2e3868115be32944aa505f9c1620f467683a31fba39f2812cbd7204941766fa824711d21fdc820505b9c3201dc166867e9cdf39bc79e50399b7e40e27f0cd270cc234dc1ab81f4a04333c42ec8ff91e0e4082777cccd1e99350e70a88f69a5338542b44f399eda2a8c4898b5910c6277c4b480cb04a61a5445b89b29d873b0c42189b304a6195c34a8f391a5222dc156815f0c1e350c2818eef03e9396672c899e9a5326cc69488b71fc2237a7cfd0451f3e094a82ccb9520af105443e505588960b92829c9e11f71414645e8f3ca09f0aec1a38d109e4716944ef882710c540fe6b78bd5001e357a823cc8d191e2eb47da87ff203336cc221890aa093388c09d4ff1866e3fc27cac8a1123a122c7ca5045805a2ee61a88d1983723ca613b8eeb9dd603a42028f2906be34642978bb90d513ade75b89b29a47101427e4ec393663b0c69150438f5e355e0568ed78c723ace2f38d598ea2343a6a4c1971ca7394c6a490331ab12ee681983b09ca73b1c6a44d0f809e210c7e84e9f9d3e210c32b8c73065134e669c81f49d3f3a7c0fa4f399d120ca280ed01d1e72343a80ecc71065134e67f885471a71343e74f81f49a5b34b46874d319a6240745d78bb300e93fd67f98ff50cc13fce7f98e5317722ec27f9cbb5164a41368268ff301fa296c20d4ff39fe626944b380fc9fe7000453f841aa09b41347f980010da6106a7f9c9a507d603f2826c0fd0362106a7bace1318222a346c88684a07b38ec18b4e51999a332c2b08e509a4f3a241568c7318e21e6c5a28a4b1a4e2c92688c9fb1a220d7c79386031fa2210c02787510bce18e405687af1d120ab46488cf50d1e0e2c81e83b1072e2a8c7b685510e7a2c7c5ac8863058e277c4b480cb09be094c34a8f75209a3fcc4d988b70c1e140c0bf807b0d8207d41ab8d3d168a3b8c2ba82530d2a26cc45b860f0a0605fc03d86c103ea0d5c6458c7118e63acc37d8d3b2096299c4338b5f0d0603cc4cc8419030e0a3c23084091be63b5c6ab8e3d17d238641478cbf197241045528dd11ba6379c6f487531bd6385c206889f042a0314302904304fe358c4778e2d068a24ac0c94ed79366)) (q (ReplayFast.packedGroup 6 0x455634986b317e52ede349873f176d454e34982991d4d45463498a172045453e34989d11abd45363498b88a2971a4c45551498d261e7a8a3c69302e545163498abea287227c176837ea283227c2728574a27f227c5858d329fe32c943bd846f0341404e592877b20263fc289ec8e9146a33d289dc8e90022333a89cc8e9158e377289bc8e90c9232d289ac8e9060e3272899c8e90ed236ca898c8e9127144be474850ea25b23a40f4512b91d21e32894c2df1fad449e26a8fd6a24b2ea47eb5123925a3a9a890ca391d4d447e0c78ea6a23b20e4753511b90163a9a88cc20d189d445e30c8c4ea22b14046165113874e3622888c295183d443e2ce8c1ea21b006c7b2510b886a3d92884ca311ec9441e0b89022a20b160c8115103921a408a880c671204543fe3449022a1fb29645f950fb835e2fca87cc061128943de2488944a1eb23246af50f38c5a357a878c0811abd43be29b8f6ea1db275c7b750eb831233d2874c3ab19e9439e2cf8cf4a1cb031c0a750e3936e333a870c4a31bb9437e4f68cb4a1bb017c85250db83da327286cc6f51939435e5508c9ca1ab1bbc6d950d3844e2a8a868c9690195433e272815e9a6b2d7c69a4d2d8b6a34b27c5ca4b1a5b12b46964fe59c161db427a80130c193ed670f8fb49caf395c7f24fa19c663e827a4ce331e913a167058e849d07382c7414f6d9c263db27d7ce331f5d3cb670f8f2c9f0b387c7c24f719c1e3dc273ece0b1cf93e267078ddb1ba63e247c54fbb9c1e3eea7b4ce3b1ed13f1e7058fc69d43382c7504f799c662d727bece0f1ef938a67148f78a19b38a400250cb9c6601e2864ce3307b1388e7118358a18f388c2a450c59c462382861ce0f15f943067168300a17f382c55550bd9c161bf285dce0b132d42e66108a1ca16f38940fe50b59c6a1caa859cbd90b5942c671a834ea15f38b42e050ad9c5a1aba855ce2d057142a671681aca14f38540ab50a597ee250a851ce0b129d38ae7158024a143385432d509f9c1e23ba84ece3b0ba5426e71485a0a13337cc11250979c76229284ace291255424e714818ca12338a41d6508f9c661ee2846ce3312a9422e70784bea113383c05550879c661732842ce3316b9420e715812aa103387c23c507f9c3e2d5283ece1f04dd41ee70f8066a0f3383c39650779c3e19ca83ace3b16c941ce70a819ca0e338ec380506f9c7603e2836ce3316f141ae70781489c8b383c1b54fb39c6608d281fce330c7934ee71984509a6338a410450639c760f6a812ce3b0f81394670f80a8a0cf387c25d4f9f9c3e2b6a783ce1f05813f766c689789a6f388c2754d419c7a283a7e4ce330fb93a5e71980309a27382c1644fa59c3e217a68bcc2f1325417e7058a629ecb2fdc4c24d3d9c161ae2793ce0b03753f5e62988ec9ff338944cd4fd59c460bca79cce2311153bc66e3808e9a37387c40f4ee39c1607e27b7cc5316d9416e6d1905a9fff33047178a48a08332dc820502d9c3240b27dfce131f7d408e61190229a8b38a46a250019c2640027adcde91eb53d6670f8f589f47387c7d14fa79c323e9a636ce1518d93a367098e8c9a9f38646a74ed39c523b4a7e0ce3b1f81407e707901e9b87320c6e14d5f9ade357a753cda51d4d3f3671d8fcc9fef383c7fb50219c52269c6c386169cf332dc73c4e659bd23e2a826d04d09093f8e70f84c903ee2b6a786ccb71bd24102724ce491e1a180c7f1829c9f33388c5818a3d047a1b927b6cc111b3a2d826a3c1f5192e354424086b70a7e27ec6668ccb1a8e356470f8f6d1c923e6430182891fc62c7c14e8b591e1a218c41e89df07d93e6676b8d590e72382c65d8cbd0a1239243018fe3163e2d6443182c713be0fb441e8c4110d63e64665814b08ca410c58f8b5910c6277c4b480cb072e2a8c09089fb199a38d457f824d1cca294c81086691ffe13b2810ce3d057618a457f80c49f3314a47cc8e37104238bc4e1829d0326152483284c717b2110c3ff8aaa9edb410c1cb8aa31eda15440fa90211ede1a544d98ee3116e057c3078ef11a35351e1d889b3184a30ac6a383570d8201ec0bf85030c1e3ce47ea88b70aa22a8c34a8ff904a614240658b75107a310443581a503ee11947eb824c9f3338cc65d8cbd0c5214a471e8e3710420a740ae85491e560f62721ce0b197a32e439c8e849c93268c6778e491c8621e47cc8f271a7a3104435847b067534f66ac81f5134634f406582530d2a3b8c0af89b3116e183c281817f00f61b041ab8d1b1eca3e646778e491c8621e464b8d5109021adc82f83ed08f61ce446b8d17187a3e9269ecc971aa2120435b853f16ea34f47938f99188221ac3144d3d907a0e8c69e4f279f3233bc7248e4310f227ec7938d13192e354424086b70a7e38f4367876f018a37f47ce8e9701962dd441e8c411f913a5e6ac8e3d13f63c9c6898cef18a2392472188790d9e03146fe8f9d12c626cc6fa8e33192e354424081f504a63d9474b86951a8222dc3fb860f11d2140c2aa817f00f61b041ab8d371fba308462089ef107a270c75c83ec9fbb35646778e491c8621e439c876f1f32325c6a884810d6e14a468b8e2510d6235c1f68d3c9d73064c53089de9f33052c7d24f0d9042238c4d18c97199a332c6208529023609340a58e3d08ca3e943018f0d019625a44ef886316b2244c58f8aa30762) (ReplayFast.packedGroup 6 0x322c74c52a397e22fbc82692a184fe38fa94fcc4d18961764787529da53a2fbc5f68be724023c1464a8c9319162ec474c8e9ca53b2fbc5f38e551a5e4a6e6478c8d1d3a2ec294ccc7f0f7e2eb2830ce3320c139de5fa8df31ced34b603a859114462c943bd82ed120220346964f359c26371479a4e639c3232dc7314e3f80ea38fa6aace0f1aa93ede7098fb69f1701d42c88a23164a11bc7c5529780ea1644511877b00b234b2803ce0f1bc6401a7decded1f794a566d18e1908aa19fa68bcd7110a6003468b5293978e214c02890b2a52335c43438b971a2d3bd6628817d15f23bd285cc57b072642e2947cd7301de28443d2528d9ae22b8c2138d16a517186c54980dca1332fd430d833d21314a2622184ef01b94a1e6b9874500c61e92942cd710d261fe468b528398a223a42aa8ef49fbb23a43f38fdca50323a42c490b8a4ff23a444780dca4fb2fd447489cd213149ee6b882131a2d49e66b8840b1a2d49de6b882031a2d49d662883651de949ce62880bd1de949c662887431de949be11f8fdca4db244485c526b8ee642e2934cbf5118a4262933cbf5023e4262932cbf50a5a42627b4cda11ed140564358bd520293a467098def18fe371470587990b32277474883189f2f38647cb4e9398a21c647495263990a38341b95261990a38340a8525f990a38343a7525d9c720b5292dce390391496665d8e1d14f9495e6088e13105949566088e1316c13a2e70c8e8aa4a738c466180d4a4a338740a6524f9c360412926ce1b13693c2e6158f0a9ee730ac7b9524b984a38bc4be5249984a38bc2fb5247984a38bc1fe52459c3a093a921ce390be549067188c270b5d48fe7188c27148948f67178cc10d3548ee7068bdb135d48e66d18e1900ed48de6d18e19090d48d66088e1316c148ce6088e130d0948c66d18e19050148be6d18e190cfd48b671c8a6ca45732147068564a453384441852279c3232dc30352259c3232dc55252239c2e09ea910ce19196e07c290fce37087548767188cc30dbd486e6e28e1313413ab67098eaca43337147098ab0a42f384c6e28318a42b384c6e28612a42738bc66082aaa42338bc660819ea41f3304717884a9c4332f47108cc711312f7e65e8e21198e0c12713ce2717be2cba6ddcbd90af619046dd520d97b2186c09b8dbaa41701d42c88a230f363e2a6e1cd6d11d221046e1520997b223a422c8dba9bf3386c65c8df89bef386c65c8df69bf7386c65c8dfa9de330bc0be8a3f1de1481e617841505423bc2902cc2f11d220fc7785203985e06547784d49936608546a4870f10013ad64d98eb5042940d64d98d4920693b462068ed10916173a69ac40d1a6a03cc3414f0583ea3c1437d4e419c8207d27cacf9503e948060fa835707ed47fe0fa85470be147f6187889f0dc615d2699c30f113e220c69951fb861e1b8c0af4f7b9ef60dba691c4650092231c4c64d1588ca0ec468a8d229d6f11940248d150fe53afe75f84649d8b3b142324d57876216946ab8b1f00dd3ba61d880491dd213f27c0c3b10a5e348a68ecd1d0761410e821839707613c6e0c9829d1e523c6a759c193053a3acc53081309daf3b5c16381929e03064c7948f009a333464397829c9ecf0a747b38eb297730ca441e8bb908963e02822c3290116411454281529fcf0ca44588fe71d6d3b961948ee502a547e601c86fa9f533ea40624eeb9dd619e42d251f7904e169282ac83d01162ee482a51f5907a022c6878b7509bd47ce41e8b75019535666ac83ed10793c760458f1d1a1d3dae4fd8f6b04993be677c89faa3e3294c1264ebd9d7a09328f7c0490a5e1fca7a8c049139e2632729ce531ea130b64298b231859307e4298691183d47b64298b4b1289357e42985311abd47ae429849ea3d3214c25851e790a601728f2c853123d478e34387791859362634384311b11478634381231abd477e343828aa3bb1a1c5a651db8d0e1eaa8ecc6870119475e34382e09edf05f40938f6e99eb05f44948cf4999f05f430e8cce996b05f42a98cb4a3ab05f43b151d382fa2e928e8c17d14b9473e2bd874d029d47362bd8219199d472e2bd8141196936ce2bd88971b6547262bd811ca38f15ec35a51c58af62e7a8e1c57b130d47062bd8046a37f15ec1e251bd8af6138a8ddc57b09d1377620a80931bb946e620a80e31b6546de20a83dea36b105416151b3882a260a8d8c415115946be20a82e2a35b105406b51ab81de27046c451a981de062c60f502381de0e3481151a781de0d046af51a581de2c9a8d1c0ef0efd46860778902a33f03bc0e9519d81de09e2627cae3135a313a8cdcae301da30b28cccae3146e307a753cae30b463a9a8cbcae3056146565718b40a3272b8c0c1519195c61df28c7cae30741463630d82a71bb9462e30d88e71969327630d86011939462630d81e71b65461e30d82eaa30b186c54351838886008c7b7518188861a3c67a517f8886158c0a7517d88860f04852517b8886226c64e5179888607728bbc4430fa545d6221858ea2e7110c2cd5171888613727ebc74506d23f5a8b7c745122e30b27b2c74508063d925f9c745057e2fca8b6c745078625128b5c745007545a63a28934a2cf1d141fc51658e8a286a8b1c7450e9545863a2849aa2bf1d14451515d8e8a16ca8adc7450c6545663498421189d455e34980171b11)))) (q (q (ReplayFast.packedGroup 6 0x3d4477b8f3f1662416c91c822f1fdd4ece65d8cb9210215cc83b53b1997632e43cc89dd21014ebe0c39009273a246491c53ad9e964eae62093a9904214a29d3c1551a794e967a3869504a643448018d1d2747309c6128e96a7433c6490b539fa6c6434c94f9374a7334d8c8698ecf17ea3f849cc815513c24e7491b839d1fd234f29cec5d90c6a0f94787539b9dee3cfc59888332066349c72a93991e0a3b2c7a3869504a643448018d1d272e48dc53b8d3ca73320cc0aa8d3ca72f3d3c31a83e51fdd4e56645905323f240d47ca537599223cfc77b8f471e9e3ac634a8d1d1d62094a963d36321a6349c5f692b918de4b1c94f91f91b3220cc59890cf271e48bc53b8d3c981b30349c653919d9648029c6cc8b1a4e39547828f471d9530366938f471d9648048a08d9926da1ec4414919120b648e41178f62a70732446a884811dbe322c7168d271dee40d479f8f9510662cc45c1938304a643446068ef71e7e2cc45fa938d1d964cb46cc905b247208bc7f74c0da282450c90091f9271e3b2c9968c0d17d62fa49c78ef71e7e20cc639938727223bf2606c681181a4e4c77e4c0d997632e45158c0d05e2036c8c38f1126e930366488d51090232f465c89051e7a33b45e88d1120be30342b392371e9638f450290caa7272fac5f48c7327233a8c7c582551a794e3e6398e89252f3fc45d78bb3176a4a5a9c6c83318e63a249008fe1219e2fa49b68ff0a717003c97a53899ac64d7a9c3ca2b26ed4e0e7e8869527063eaa9c2d2011e8e3b2a9c1cbf51a4e3bdc7a38f3f1d962cc49008fe120a645029c0cebd1a454dae9b58ed2a6ff3af475f537d999a4baa9bdcd2722823a2481a8f951706450c6398c8b23f22fa47f88ef71e7e20cc0aa8d3ca6f30ccc4108d36a6ef3bec8de8cbb19724dd67d19373a0ee0df46dc5371992235442408edf1916349c7a78f5126e24d8c8698ecf192235442408edf191638b47e88cbf19723b4c9b992d1258e43445b5809f20064afc9b591f6a6e738b465c8cbf1da62fd46488d271a3a400c86882530d2a3d1c76592011fc2433c8a08b6b013e355c9b58e8917d231cc7f8936321a63b3c7d485d910664db29b8d36f024a4b1c8a08d1d2402400c76590d11fa63d1a9b7cd5109023f4476b8eb925cb4b9468e536b9c024daa9b6c1551a794a260aa905ea6d71184779814523a63cdc2ac8df318e637ac9b5835d13d23444358927519624a229b5cdeb210640f468393698d6234427a8d363199a47c47a8536789b218a29b2cd2720963b2c776920109b23db48a053639fa24014821900325c94d8665f8cb91c0a426a9afc60b21e14a268c68d7325113dae93e8b9d2175434e8698ccd1ed54d7676f89a321a23bf47a5814b03ee272c93b80691b5a3fba9adc9c71b3248e486191d712314d6616b9214a10732fc65d9082a6af18944ab90caa6ab32546499132a6a7332475f5351a5722e0c5f78bed17ce4a6c8fc8c951926322c5d891fd1d394d3e69586a8a69b40cc35453119bfa1c6452b928326214d2e03a904d23114d263b0863522354d1e6f79214a68b20cc88788eb1e4d4d0e84c9312a6833bdc79f89a318423fbc435814b20554cfe5c29072a67b172c913533b991e32346d9529ba2824a6c699533994de485299bccc91d794cd60a592f6a6672f9c5f68f051a5d4cc66c58de91bc64cb46a4932f88aa48c2996ce531e8d4cae6868d0921914ca664b9180a64f35cc20a82f901b94c9667890d6a64736ac8124d0fa3fe390489f8c8b159e34ba713c963045e3fb2855cf1d20061dd468e84811d863b7c77e50cd9eae43348558505078e457c71350ab9eae433428290aa9e073c146974f299e52085c3fd8f029ab7356c68753219d9e3be298fcdaf25d14c76484826926373ae478e53199b3241aa98bcd9724654c560f19232a627480474c53118c2240f2987c527095e4c22985cedf21a247cc98592f51d714c3659881871b2e48c405f9232a6173b7c86891f3001e3ae2984d1f91d314c169009304a60f39048ff8be11a5d4c1669992ff227d4c0e8678b8323f22f848fd5301975e2ecc90552ff97c23c12821d0052086400c97ed0d11d854bee4fc9276a5f31ba475352f79b6249da97acbd51ad643c2979d18309124232978c0b5217d4bbe222911a9eef17647bb52eda3e23b12975cebd23dd4ba68668e290a0a389a973ce951d814b9686892d0a5c72cc42ec91a51c8e3ea40138da722454b860098d530ffe45c496fcdbd19164b7681792ad25994a7e94f8ecea5b745048fe8c8b23f14b6670380890c4a424a96bcc2b184a4aac8f952d59856309462085b8a5a72fb47208be7191647fc69752d184a63cec34a92cf9d9a4a9a966cdbd20f14aee95d8e4ea5972f9c69792b917da47e474c8d271dca3c14964c6951d994b1e95c8bed23f244fc8a08f051a4e4b167658ee5256d4b0e6458df31bde37146de902f20f22c041d29261126644e2960cc83190a40ba95fcc4d18964af67d48f45257733bc7254c6f9ca63d1c7658bed17ce3954952d2a51e09404e8098c6f0ef61e6c0d04c6f98de2ec295cd0351f294ade34a8f46a56b47e48a052b39b7a32047468fbd10121a8493e52b19bce486a957cc8b23f245046de902f20f24ab65809260a557069460e8a50a553379c16b82cb2436396c7ed52a797da2f9c7f052a5a402) (q (ReplayFast.packedGroup 6 0x32f465c91411b7a52d471394b9190222f49a1927d05e21fdc8288e2514564e4c77e8f0d29755086a109086a98f379c82054c5a08248946f38eab29873dd477654c19ab238b47078edf00163d4c9bb859523ea421c46681131d7152fe7658d271caa322c7828ef71e7e20cc5e894bd82aa428aa5dc2531f5552e67638d5109023b7c7e891f31ab2094c7d58f0d1ea61654a5c8e2507ba02dc8fa8f4b121252daa5ccef71e7e20cc9d354b7a11a421c50283351a2152d67a78bd11a4e3b2c72a931319163c1477b8f3f1066055485154b38ebe3f32a58cf470d2a094c86890031a3a33c467993b8a95f38943df906d11763d2aa56cf470d2a094c86890031a3a33c4679949ca90737bca4154ab81be30fc88d54a99c4a3cf2a53c5991dc552962f084451fd950266cc9408a5fb4b947a592fca9472f9c9ddcf470d2a094c86890031a3a33c49dd54a18dd234aaa4fc5d520da302c7fb549d8bc211149dc544d97d62fa4a348ff71ac65132a4dcbeb17d20a3ca2a945904fd4eee67993baa7b34f64a1b549997d62fa4a2a827f1ac64c62a4bcd271dee501479f90031662434412986951e8e4e347659053292b48048a052e58eea12047e88f671e964b92a49cced1a2152460bd91910e6641b47e48713291f1d847b1548d83a237f476d548b9eda3b42a44cd992471521e199882120da3f7c2f08feca90b20cc5e790a31dee3dec5988a771c4e48daa41c9dd1eb1520669392011fc245040aa944f1e7e3bdc3e18f50a89f2fac5f48833051e513c851545da6c6434c8258ec11a4e32f465c92011fc24f4ca289141200620cc038919d21a235642ec91d701623fdc1298c0b0c0a1a547d9906d1d523aac7678c571c7a377ca2e8e46a8ff33046618ec3219650849f74f439c463d0c79e547da71e05544198d3ca8f735a444890fea8f319647e354779c0205148e9906ea8eb1dd42408cbb197a400c7a58d1d198643143dd8e22a8db3244a365473984e30947d94f919f224ef29e9cd27254e4c4c6488d1c98df3f446938e531f5631bc12990d12006347464893d2a8e35014a1a8f46a8df500c5c190cf23f648046488c8b1d9647e4a36cbed286d51ae7a5854d1df951a66ce906aa8cf35849e1546588ea3ae2a31d2271cb64d627acd3a11eb151866cf9234a8bf0b5c6a4545da44e33b400591bb04c9416682c90a0a8b72fac5f4828f28062e0c63994551a5a51666b1945797aa4d7aa2ac1ef1fed514e147883318e634f46898ff7179219645e68bdb1f1551469b68fe0a89f3fdc5e6944d83de09faa25d32d1d95512623a85c5288f15fc75c91f71db635944c78da11c89511606f8d2b27e6392aa21c57f1db551066b29318a87f3d3c77b8f3f16623dec2bf8edb287b366c82d92391c96009c6955395a8062e0c8679395228550ee76592cea873325ca1bcd1d1e8e50d68019433a8621a52a16cd6117ce34748018be31d1231cc7f88bcf1c4a38b477b8f3f285a43fc8558e2f230e071ca0d5431a1a2094aa17ce2f0c4a43fc6b48ed6a723433c7a39390a833412c65d8cb920fa41dc5a18e35283150b65e7883317ca2f8c6398449214619647c58d6721e150ae77e8252a7b72cc45e793db247150a6717862521fe509e6b48eb8a30f32ec65c9186a84b3bdc79f8b311ef62f8c6938c731d12433c8a08ff11ac236645e790ff2472416c62b8feca8471d7473a90c4a84339ec415518785e2461c06d536b992235442408cbf1972400c75c936b23ed507e4b1941d845e4ee29b9ccb5110d461e8c38f1126e641f2a0dccbd19723cf46ac54199dda365c91a541790662f440aa90a2a82b281468853ef997a32e49f754139662349c9008fe120a64502a08cef726c6434c7678ecb27ee2cc46a7940f9b16366c6cb8edb1da250364ee940b96864feaa04ce272471501e6ed906ea80b40cc7638d1ca80740d47ca54019a3a400a9ffc09f1db54ff62f0844513b64af29fdccbb19724e8484053f99042046a9fbd36321a63cfc94f8ef71e8e3d3c34a825321a2400c68e8cf119e63dda9facbcf1a254fce0999236a7e31ba49f453ef9e7a47ca9f6c4f127d736bc88d53e7a6c6434c9f38ecea7d335845eb90fea7cf48e482d8e4b045e391a9f2cc4722354f8e65f8cb900161fdc8e58e671bae376484a53e19b3a061c9b18ccd199648cc0f191f104fe3b149efcd6317aa10a487853dd9ac609fa9edcd7d21fd4f666798cf127af3dec9ead3cd1c9d4b3e69393d11ca94f4e9e98c97259e34729e9cd271caa3d1c76593d19e0a2f8498953cf9e8a3ea49e6cc491c954f2e5c191fd22824f265f091f8a78f32f465c8d59278b166479e53c397ae2c4c87f53c181be43fc9dfcc1d22354ef64f09236a77718d41f293b99c96391a607c8d11d16303c74b53b79fa2349c95392011fc245049db92a71c5a0494569809f26c6434c7e8904b197e32e49dc8fd11dee3cfc59893bb1dee3cfc59881871aa2120476f904b197632fc65c90d11dfa3ae476989f31df64ef42b9879920ee38d47b68eed20a64cb29ded0d11dee3cfc4d18edf197632e47d190810b32123c71a93ad23e54eee12990531f554ee67a78d1d26de42ac76790031da643444f982531df61a547d58f471b324ebc9d98e351eda3bb44ee8fa911a217645989238a76f3d449be8ef71a3a3cfc8018b3121a2094c8298faaa76b) (ReplayFast.packedGroup 6 0x4ef49965393a8062e0ca759143271e322c693914123f23d3c7638d5109023b7c7a3869504a647cc45e8c811dee3cfc4198cbd19724e4c77e8a2b29d23cf4178943f1ea642649968dd12081514e98991fb271e514c9c1932d281247f47a78f470d2a094c7638d5109023b7c77b8f3f16623deca1e94ff1db63bf41c4940ca8a7500c5c191fb1a4e3a649898f4f1d8e35442408edf1e8e1a5412991f321a23bdc79f8b3110663dec6398c71197a32e4a298f4f1d8e35442408edf1e8e1a5412991f318e631c4a7e94e31e9e3d1c34a82531d8e35442408edf23e653f477b8f3f1066500c65e8cb907ba4e4c8fc94ff265a37a4820800b08123d4c8dd85951e7a148c7279181187e15c4a7095032119538e77e8909281a4cb46f490411f421fdc2048f532302538c89a5453a3fa53dca04932d2a0e0bc42ca8f3d1c5e18942918eb91c9e43a46d78c3f0b96446c91287d10fee3b6c89a8571211a38b42bf8efd07ba514a9c1d3831ef5542629190e8aa0f3d3c7638c7318e23d4c64e81bd244950367a78ef71e7e2cc481a8f7b1c4e50f499892391db6365ca068ed0aa0b27749fd55038fa254061c48edaa9ff0f747a78ef71e7e2cc44198f7b1c4e538491b8c1d14ee417aa7ed0d11e9e3b1c6a884811dbe3bdc79f89a3199a332c7128a2b12ae3bf47a5882129da53ee75e8ebea9f3522499654f7a1a238944ab8f4b11ea34f2a7ad051145653cea778efca9e33d4c84c8dd1208153be7a78ef71e7e268c7638d51090233346658e2512ae3d2c41094ed1d7a3afaa76cc3d029614a29c9c3dd272553ae7a78ec71aa2120476f8f470d2a094c8f988bd19023bdc65e8cb91b7a499493491bb1ce241441328e25145630846768efd1c9e53841178e3d1e1a4cb29c1c4b70b864f52a2dcda120d551269178a77214552de9bb8681296d4dae6458e0f1e9e3d1c34a825321a2400c7638d5109023b7c77b8f3f051e500c9c790cf23f24dac45e9449117a3204a018c8b271e433c8fc8e0f21a23d3c7638d5109023b7c77b8f3f1c4a28ac77e938328b55126a2488bd1902500c645938f219e47e47078f4f1dee3cfca2d886b2705512677e944929d14dae7a78c412806322c9c790cf23f2383c7a3869504a643448018ec71aa2120476f8ef71e7e2cc41479053265a4dac77e94e728925342a74d3870d02421a9c1d36b270551267169448a9cf3d3c77b8f3f1662414c9968beb17d2383c7a3869504a643444d187831d8e35442409403170632ec6398cb91c4a2d8c50c8f4b1042046c2948e3507d23b6c6f5904100162e5479891bd1df63b84840906f1f8236e47008e39261648549ac8d2d1c2235240f788dd1a3d53469bb94d0a6d7500c645938f219e47e47a78ec71aa2120477b8f3f28b638b44668441096a3ae476d8dc102264daaa72c6cf0fa23fb2a71c5950ae24232a70cf4f1dee3cfc4d18ccd199618a4a6fc14b26fd4d766208f4f1dee3cfc7638d5109023334665935d26fd501ea039078a9bb1afca6dc15d2189536669584f12235535e2ef811aa9ab3cfc71783350226393c75c8c4727d5534e79f8c1d17b249f471783350226393c9f58eb8a9933d3c9be94b51dee3cfc41994bf29922f440e38d12a99338f47a78f470d2a094c77b8f7b28062e0c9c791431b7a389c99694cf190222f493e87f71e1952e61c492cca97748bc6bd910ea99f3d3ca018c8b271e433c8fc8beb17d243448018ec71aa2120476f8f0d1ea61654a678f0d1ea616545ca8d53001647146f4940319164e3c86791f917d62fa486890031e9e3b1c6a884811dbe3894a5d8e2d12120f241348efd23ee52e475c54bb9c4a3d3c62090d11d8e35442408edf1dee3cfc4d19035199a332c96694bb1e9e31048688ec71aa2120477b8f3f199a332c70f90b71d7a2bbc75f908f029607dc08992f71d7152ee77e8b6316863d2c7688821268614a2a67d4cf1c5a24241e482691dfa47dc75c886b2971533ea018c8b271e433c8fc8beb17d243448018ef71e7e229c7638d5109022e0c6399087211a0cd40898e31261634446968a0504ba0dd47a591f713ce20843c78d36a9732aa4a5c53438ac24dfa9b6d1bb24c952e677b8f3f01f63b1c6a8848128062e0c639930b1e0e169c69654bfa402433c9c78bd11a4e322c72a8f051dee3cfc41994bca96b3d3c7638d5109023b7c77b8f3f166220cc6938e551fa232f465c8ecb24024c4c8678c8b271e3c14a5a94bf277a0554a5c8e0f26da513c7128e2d07ba4d0c45e8f3d05e239ec8c38f5310563bf4a6794baa6873f448f991f504a64ddca688faaa9733b2c90090cf271e3d3ca5a94bf1dee3cfc5988d271caa4c4c6458f05277a268c4198ec71aa2120465e8cb9228236f4a5c8c81117a4d0c178905104ca3894515895718424e4ca648f1ca9733b1c6a884811dbe3f448f994b904a653047d554d180161a04a67d4c1210e533691283352997172c68854c9a7f23d2aa60c4b70b863442a09c1e304fd52fe7658d27297e4c4aa5acecb1a4e39549898c8b1e0a4804867938f1e9e3bdc79f818710663b1c6a88481209632f465c8e3d296a383ca0994bf26da0554712944f1c5a10dc7b68eed298222f4a109050a9833b7c7e891f32982094ca638faaa96b38f47658d271caa4c4c6458f052402433c9c78f4f1d8e35442408edf1dee3cfc4198f7b1fa2))) (q (q (ReplayFast.packedGroup 6 0x54a67a78d2726263b2c7a3869504a63b1c6a884811dbe54a48f98c7f074654aca06932caa5f38f47a78ef71e7e2cc47bd943d246e3b6c09983471c9554b6747908ca81b349c9898ecb1e9e3bdc79f8b31206a3deca018b831c4e502491c91fd1b16363c6cb8d491da224eca8dc2d71f6d54a67a78d2726263b2c7a3869504a643447638d5109023b7c77b8f7b1e7e53e477e80f72a523d3c69393131d963d1c34a82531dee3cfc5988f7b28062e0ca04951b281a47f2a94d32d2a0e13e4a94857f08ea3b6c75c951d2a2a1b3c7f655299a4e4c4c7a78ef71e7e061c81a940317063e8c9d98799077238d476891fd1b3a48d2a95d52b0e7206f4a9490beaa573d3c7638c7318e2435c86d8fcb1ce242fc2999224aa533974912552792763b446cb9317017e48baa92c8bd20a2548ea7882f0aa433d7490a551f98fa42646b68dc11b7a3ae48a0834528b554766208f4f1dee3cfc4d18ccd19963af475f89f91b5249dc31488c3131211ec88d8feeaa3731047a78ec71aa2120476f8ef71e7e2cc47bd8e27287a3b6c2bf8efd2a3321aca70551793f24dfaa8acdab188213c4a89c7d1223554461f18d0b2396376481e52b59e9e3bdc79f8b311ef6500c693940929ae4ad2714caa91c51543673b90871bb60a0c770903caa172aa47cf550f9c6a3db2a1fcf13287d53267a78ef71e7e061c6668ccb26863db2a1fcf4f1dee3cfc5988f7b1a4e3b2c90094b5287e4504a048c8b1caa3c1463e937d051e3f4482594c91e9e3bdc79f8b311ef6349c7659201228250246208c8b1caa3c1463e89a3051e3b1c6a8848120963b047e88e25051203dca6c82530d2a3eaca878e2d0e6e526ca268f1d1dda3d2c6f38821208214a400587f71c6a3cc493e93591ada3aa46c98fbaaa1f38946938ecb240245046208c8b1caa3c147a78ef71e7e268c1478ec71aa212048258ec12a1e38946938ecb240245046208c8b1caa3c147a78ef71e7e061c7638d5126ca526c6f388cd088212d48208edb0fee2e547848ee12a160cd408984571a223b5ca8691f6aa17399c77b8f3f13463b1c6a88481197e32e493e8ed31bb63acc83788211e49543e78e90031e962084294811b1c6a0fa476d8deb20822e54770906f1f8238046fe8eb91a22359409f89e91d5247dc6c9860512c23912a64d4c904a63eaca878cef066a53c4a238e6321922dfc7168539289a494c77680b51bce542c85f550f9a4e3b2c9009141191639547828beb17d231f46f98ccb1a22172c912800b1f9646f485c8bad217e4f7c6da83e31b8a472aa85ce5d208154364f49082a87f3d3c6208c7d26fa3bdc79f89a3209632f465c8dbd287e543445e8e7724fa42641c48b9d05e23b6c7408e4f0fa2369c5d6911b1276088ca858eecaa1b3d3c620943f1b7a322c6938e551d963c1463e8df31dee3cfc59881871ef6412c7608fd11996535ca7182530d2a3eac6f48f0d00161fdc5ca8f531f9649f482b8595175a42fc19a893b0a660f8c3178d1121723bb48e58f751b923aa46a18d290462540aa85c0c30c51540e685908ca9c731f47a78ec71aa2120476f94f91dfa2424a7fc3b9208d53e67a78c411dee3cfc4d18ccd199621aca708ebd1d7e052c0fb902b24ee31547f7543f9b7a322c6938e551d963c1463e8f4f1dee3cfc5988f7b1fa2412c6668ccb1c4a0a2407b94d904a6535c7d58de91e1a1fdc5ca927d1aa61cdc966893b1dda4d0c9cac9a3030e14a416e9256a9af389c9de54d99e9e3b1c6a884811dbe3bdc79f89a3199a332c8688efd1e96208475e94ed1d7d53de9938ddca88f398c84354c99916349c72a8ecb1e0a2fac5f48c7d26fa3d3c7638d5109023b7c77b8f3f051e434480194c91dfa4f7c7da944718fa387c2e280f7208d511e7168475288d4f7e7a78ef71e7e061c8258ccd19961e647768d9d2466078c75e827f27be3afaa64cec71aa2120477b8f3f293638b44668eb926d737040898e76a97f24241dc8fb4a72723c49bf5453816a071473590be9aab35543178fbca96b4df47a78ef71e7e2cc47bd94031706349ca5a945326fa500c5c19393297e52d47a78ef71e7e2cc47bd936b29825024996536b9e9e52d477b8f3f10664dac5e881c71a2552fe8fd938f17a23d3c77b8f3f1066071c6895393a8062e0c9c9937d296a3d3c77b8f3f16623deca5f904f1db65304a1e932ca97f52fc7a78ef726fa52d4a648f3f106653dc6208c811e9e3bdc7638d5109023d1c34a825321a253546458f3f16623deca018b83219e450c8fc8dbd24fa42643fb85591e1a4cb4a1e9239246e3b6c6bf85452072392ca6c8eb8a9ef4e3c5e881c71a2552fea648f4f26fa52d477b8f3f16623deca5f94f7209e3b6ca1e94c1265953de7a78ef71e7e268c41994f717a2071c62094d720bd53de7a78ef71e8e1a541298c8b1e7e2cc4a018b83271e433c8a191f9277a533c9965393a3f64e3c5e88f4f1dee3cfc41981c71a25514ea298f4f1d8e35442408edf1e8e1a5412991f31dee3cfc5988833197a32e464088bd272653dca758f4f1d8e35442408edf1e8e1a5412991f3117a32048688ef71e7e2cc465e8cb9272a4cb4a6094f105e253d2a7bd38f29ee3cf41788f5321323744a1f8e3d298253e2a1fcf4f1dee3cfc5988f7b281241049965393a9d6322c7a78ef71e7e2cc4a018d27228247e49c98e3d2982) (ReplayFast.packedGroup 6 0x3d3c7638d5109023b7ca9891f304a61a547a38ecb24023564a5a937d1dee3cfc598828f1ef6349ca1e8edb10360e2475c91411ad24c62a13d4e3296a2fd47a78ec71aa2120476f953123e6094c34a8f471d964b3c39c8d5926fa3bdc79f8fd1284a509c76592011c163d3c77b8f3f16623dec693904b287a50247138edb228248e46f890611276405aa13cfab2a0e54ac2ca8bd9211a421c2b88e2f21d243fc4e19426a84b35647a78ec71aa2120476f8ef71e7e268c6668ccb1c4a0a2407b8f4b23ea2084a768ebd1d7d54c6a7194b517ea2f945f1937d1e9e3bdc79f89a31d8e35442408f7b1a4e51eca9894252a22541c9ef8c411e9e3bdc79f94b528f62fd49be8ec71aa212046938e25051203dca6c82530d2a3d1c7659201259e392479f89a31d723d2c40d88212a69392678e8e4929c2393c9f887d12a6d4f7ea958cb327be3d3c77b881b2a423b6c72787d12a394f7e75c90d104a61a547a38ecb24024b3c39c81bd244a002c7e590bd27be31047a78ec71aa2120477b8f3f20960e2498e893b1db621aca708eed07d24e529efd14129924fc49ef8e4f1a8e3c72a12cf4f1dee3cfc7bd94b52a623104a3d8bd729c6382c5fa937d1d8e35442408d27284a3d3c77b8f3f1ef652d4a988c4129c62fd49be8ec71fa2349c712828901ee536412986951f563d1ca838ecb0ab2015c2ca9201259e54e46208f4f1dee3cfca5a947b26fa268c7638d510902349c65f8cb91d723d2c76988211c5e270c08d93e91c9e1f44a999140aa733c7472494e11c9e43a43e893f10ae23b6c8a0908f2072483aa12d4252a0e156402b8595211a421c71793e921fe361c6b695391c5e3d3c77b8f3f197e32e44e190951c9e380488d87d11db554e675c920f21a2094c34a8f471d96480496791410e7205746f490611c920ee478e5537aa024502a9acedb0a520fa408d5533a0723b6aa98cb31281a389ca30cd2b246e04cc72555218086547e7029272aa2338b4a5a937d1e9e3b1c6a884811dee3cfc1478fd11a4e4cb47d58ecb04a648048688eb9103609a476d91411b42358483552c984a64b249004fd3a4023ae476590d11fa63d1aa12cf4f1dee3cfca5a947b29c62fd49be8ec71aa212047e88d27197e32e49968e531f563b2c1299201259e434439c8eb9284a304e8a093e91c5e3bfe8438eff1da550967a78ef71e7e061c763904b197e32e46df943fa87e15642ca9095211a38142b890e8a87f3b047358ed5217a401c49d94c3a9863aa2a71d4b517ea4df47a78ec71aa2120476f8ef71e7e20cc7e88cbb197a538ca1f91f31ab2094c34a93911e8e4e3ca948ecb24024b3c05b8f4b02ba1afc86281c51cea122484694252a0e3eaaa12d4b526fa3d3c77b8f3f16623deca1e9501284950fea7194b517ea2f849be8f4f1d8e35442408edf1dee3cfc419940328f650fc9f190cf272247e434a8e53037a094ca83922521a253e427c8559036a002c75c8efd08ea32ec6668cb919964ddc83e907720722d0c85a53e3a71e071ca94526b9e564232a71d4b51e9e3b1c6a884811dbe3bdc79f88331c4a54a49c8869504a647cca5a8bf51c4a538c7a78ef71e7e20cca9493911ca6500c5f090cf23f206f4912800b1b76541c2ac869504a6434465b8c2326fa3b1c6a884811dbe32fc65c8ccb17ae51ec75c94f918823bf423a8ed31c5e270c87f926b1b0a4f8c609910ea8f72f5ca3d54e3a96a3d3c7638d5109023b7c77b8f3f106654a49c8869504a647cca1fcf4f1dee3cfc5988f7b296a50346958e4b0266389c91b540d97ae308c59886e9188e43fc6c28d7d221e050c9175529a7ea4e3aa5ad37d1e9e3bdc69394b52a5252d49be8f4f1d8e35442408edf1dee3cfc598828f1ef63f446938cbd197250349be943f1e9e3bdc8278edb1c7a5472a1fd4b526fa50fc7898f4f18823d1c34a825321a2322c7638d5109023b7c77b8f3f13463dec6668ccb29f23bf407b94e3256a4cb4a8884750afe3ae476d95151a56392c23d86cf2a2e230aa88cf4f18fa37cc7638d5109023bdc6659447066a53546888e4f0fa2172c76d92251bd6002c5ca8f531f9642e47708595217e5444846540da81a413ca608edb287a4cb47d58ecb04a6480486891f3074622f4828951f05e1503663e8c8b1e9e3b1c6a884811dbe32f465c940d1e8e53ac34a92b504a64cb48f983a32a4950367a78c7d19163bdc79f8b31051e3dec6938e5520963b0465e8cb91d96480478294d7281a0e8c45e905105e21d7473d8e6b230a4264a789179105642fc6e88d6d1b9636f47299087219202d4299862f228238b429c92531a163eec6948d931d5150367a78ef71ef63cfc5988c8b1a4e39547658f0529ae480463e8ec71aa2120476f81871fa2412c6668ccb23e635641298fab281a35647a78ec71aa2120476f8ef71e7e268c6668ccb1c4a0a2407b8f4b23ea2084a768ebd1d7d5036a0695211c5a35648018ec71aa23bdc79f828f1a4e0e244a3914123ee263c7fb55219db654844848f0d23ea002c57f8fcb175a24eca308eecaa434504a648eed1bce41040058fcb1e62471c5d690bf0f3218bca90540d9e9e31f46f98ec71aa2120477b8f3f1996511c7178335022634447278eb90b9630fc6d792252236002c5ca8f530fa23f2c85c8ee10b2a3b6c85f908d1bd65442a94d3131d9654a49c1952f2659)) (q (ReplayFast.packedGroup 6 0x54fe6fe9282aa7b45f4204553ba0063d1c76592010902412c7608d271c5a538c75c8a75024a47dc8a08dbd259a24ec8458eed009a3dd47545533a0723ae2a9cc2f11b824262a9bd0691ff554c66e08acb29c642642ac54ff98fa349c31881251dfa53fc8a050dda7c63d3c77b8f7b1e7e4e5ca149461026635fc7258d2b0ec24f92a96d3e31e9e3b1c6a884811dbe3bdc79f8ab31ef632fc65c90391db652d46958e4f1c96381484a8e2d14263cbc2648efca8c34f8c7a78ef71e7e2cc49cb9238a84f3d3c77b8f3f13463dec6668ccb0d8a5294620811b0c5211ec75e8e4b1d7e34ac61987612235502673892689dff23d482f54fd86663ecaa14d3e31e9e3bdc79f8b31272e48daa97d1f9219d52d63b08c4716de5442a71ccbf197237047009094a7c73d3c77b937d27c64e0c71e94e3296a2fd479f8ec7197a32e4a97932d1d964b3ca1494fd18fe0e8c39c8e7d1d0a42fc6108e4f0ffe2e748c08e7b068e3cf476d8e2f2a2153f6a148f4f1dee4df49f193831fa254bc7d5825321a252d49968ecb29c653f477f4e499c923deaa88cda7223550a67a78ef726fa4f8c9c18fd12a5e3eac12990d129c652d47638d5109023cfc65f8cb917ae51eca8e94292a223ae476d8ed3068e0aec67a8144a7bf310437495139b4e544a9f1d3e31e9e538ca5a8bf526fa3bdc79f8b311ef63f4469393df18fe0e8ca95940927be52d45fa937d29c60e8c63f952b1e9e3bdc79f8b311ef6509c765932d1c4e54b4a305427a7be52d45fa937d29c60e8ca138c7f2a563d3c9f18e2d1d8e3bdc79f828f1a4e480496787391c8639f485f8e4f18421ffc7e5952d2302544403985711b5e0bec86e911b1c1a1f4476d83891fee4502a04d0d104a61a547d58f47281250f47658edb24020e248a053dfa7c638b47a794b526fa3bdc79f828f10664f7c7a7937d296a538ca1395311dfe3b2c5fa8ef71e7e2cc47bd8cbd197254dc7a7937d296a538ca1395311dfe3b2c80193e31c5a2fd45f28be31d8e35442408ef71e7e0a3ca018b83197a32e461f952d265a541c1788f3d1c5e1894a148eb9179e2f4c6d7938f04fe446c3e88edb128e0e248fb91430fea3fdaa9bce4f0a4633b479e82f1110e541c77a932d1bfa50f476d53dfa1a2094c34a93911e8e4e3ca948ecb07ba480478e857f1212516c76d552d9e9e30fc9f194b526fa3bdc79f8b311d8e35442408f7b287a389c76d9239103635fc75c82fb22353bfe5fa8ef71e7e20cc7638d51090232ec65e8cb924024b3c867938f2a522f3c05b94291e963cf40ae86bf2845509e9f18f4f29c652d49be8ec71aa2120477b8f7b1e7e349c65e8cb928f6509ca5095112a3a3b6c6f5881b0712410475c800b21a246ec1298e810d2a393c7a393f1256b3b2ca4a551d9e9e3bdc7bd94e52a394f8e9be94e327c60e8c63f8f4f296a2fd477b8f3f16623dec7638c73199a31c466592b526fa538c9f183a31e9e52d45fa8ef71ef63cfc7e88d271dfe434412986951e8e3b2c90092cf29423eac7218e4f18924fc472591410ae254b295ad4210a4654ac7278c491c96405c96790d721b632747658fcb238e474c2ca932d175a4234a1e92b5077224ec6858edb21623f0280bc7390ae242fc84695359cd61652a50cbd71662389c91c92371afa04cc87f94a11c954f8e7a794e3296a2fd49be8ef71e7e20cc7638d5109023dec7e893e32a6a4f8c7a794e3296a2fd45f0937d1d8e35442408ef71ef63cfca019531284238bca1486250a4630745e78eb91c9e4e3c6248daf219e392c88d920123f215c47138ecb211a405c9965535a1a2094c34a93911e8e4e3ca948ecb179e389405b92cf284238bc312852321fe393c6c38d69187e446c7598e2702ba3eac80b908ca7eb4e3c0e393f49dff3d3c77b8f3f296a51ec5eb94e317ea4df47638d51090231cc65f8c7119723bfca148eb9149e3b4c2ac81451cce3274415908f0ae233d4a12ce051de9405ea838594a84332f465c94211e7954c67a794e3296a4df47638d5109023b7c77b8f3f134620cc6668ccb1c4a28ac4ab95291e964e44410869504a63bf4a768ebd1d7d4f8e7a794e3296a4df47638d5109023b7c77b8f3f134620cc6668ccb27c64e4434a825321a23bfc7128a2b12ae3bf47a5882129da4dfaa13cf4f1dee3cfca5a947b29c64df44198ec71aa2120469394271c5a52d49be8f4f1d8e35442408edf1dee3cfc147883328062e0c40d826908ea3b6ca2d92011d963d1c34a82531dfa54c48a18d611b4241aaa13ceb921a2094c34a93911e8e54a4a988ecb04464c7490093e9228154c69c782d32a51516e69391411ac2516aa96d52d1e193bfe77b8f3f28f62f5c7638d51090232fc65c94291dfe3ae2a71d37d1e9e3b1c6a884811dbe3bdc7bd8fd129c638f49c1952f1f56094c8f9951d1c923b6aa71d4b517ea4df47a78ec71aa2120476f8ef71e7e0a3c7e88d2729c654c48f98d5904a6400c34a8f471d96480496794271c5a405c7d59507037a48945ca9057284a54ac6598bd92a6a01fc2ca8e2d296a2fd47a78f471d964b3c9be8ef71e7e10647bd8ec71aa2412c7608ccd1ad243fc71782fb219234ac7278539194a392c93991f71b1a374c6e68dfd1db6496c367875f214e4f7c81255359d72206c1348edb22823584a2d4e49868e0aec9ea53df9b2a3aa280bd4271c5a) (ReplayFast.packedGroup 6 0x1f0c9c7546b9dbe51ac8684fd39c4a32f465c8f3d1c5e3b1c6a884811dee3cfc64084ab1596282c7278c210f864bbc9c78daf1fa6433aa57d55727c63d3c77b8f3f16623deca57955727c63d3c7638d5109023b7c77b8f3f166240d47bd9403170654449cb8253294a1f0c2ea938f1dfa433c8fd93912402394ca4491430ece5042a57cedb287a4cb47659201219e1f0c9c75397a7c63d3c77b8f3f16623dec7e88d270d2a3eac7a393971d9652bca229312a95f3d3c77b8f3f1fa2349c34a8fab1e8e4e44765938f27b64c4aa88d55727c63d3c77b8f3f16623deca018c8b26f71f0c9c790cf240247e476594d72659555e9f18f4f1dee3cfc4d18f7b199a332ca5295572a8a4deca8894af2a0e07141788f4f27c63bdc7bd94a51e7e2acc7638c7318e237ac82087f7226a4b247168fc91c5e54ec6958f09187e4f1ca708f1ca593071427c8f4f1dee3deca528f3f13464efc6958f09187e18a4a708e3527663c72aabd5571db5553676f8d2723e64b24aa6553b9e9e3bdc79f89a31ef63b1c72590e908f637f408d8c2124e552be9bd95452a223d3ca1493e31dee3deca528ec71aa2120476f8d2728c24cb41298ecb21a247cc9009313259e31fc39c94af2a7631fc765920121a23d3c7638d5109023b7c693904b1c5a3ec47a78ef71ef652947638d51090253843189551184230fc75c8f371c9e38048d94fb19dfa16647d88fb51dda0ee4a649140aa773b6c04f87211db2450477e89f30772556aa57cc7f27c63d3c77b8f3f15663b1c6a884811ef63f241c180df1d7234ac7278e4b19da52bc7ec555b9f9642ea8d9c71924e94dee7a793e31dee3deca528f3f13463334665937b236655147a79511284631f49f18ef71ef6529479f89a315663b1c6a88481197a32e46f5904100161fdc5ca8f5323763bec7338d532ab63d3c77b8f7b294a3b1c6a884811dbe3cfc4d181871c5a4efc6958c3f0c52538471a93b31dfa3c7412986952a75556e7e48e2f1e7a09943df85991842046ca70882129fd4deeaab8edaa18331f46938e2d013e1c844ea90831d72434478e82530b321a547da8f4707724ad2a7fcf4b1e3946ceaa28f4f2a22508c5fa93e31dee3deca528ec71aa2120476f8f3f13462acc6938ccd199647cc12986951e8e3b2c9008fe123662fd47a78ec71aa2120476f954523e6094c34a8f471d963f846ac951128464f8c77b8f7b294a3cfc4d18ab3030e37ac820800b0fee2e548348e671aa654ec83694871c621c4c7a58e4b016a53fa8d9cedb2a9a41b475e87131d7e406c7f7554d813e554c8a083d11ce23c32a7fc98b2075508e63e8bf528524f8c7a78ec71aa2120476f8ef71a4e518499682531d9643448f992011fc2508c71694ff1db6027c39091411dfa0ee4aac54239e9e4f8c77b8f7b294a3cfc4d18ab31d8e35442408cbb197a32e47e4906d290e38bc7188f4b0f7e02d4a1155598b323ed2a11d4231e7953fe8688c7d1dbe38b4a988eb90c6253fc2cc8efcaa233d3c9f18ef71ef6529479f89a3199a332ca8895452ab255347a794291ca6541c0e28ec71aa2120476f869504a647cc86893e31dee3deca528f3f156631cc6388deb20821fdc89a8f0921d24efc6fe8ced1c5a49cc7178fc8aa23555c76d4ed9a1a23cfc65f8e2d0e42275475c8ed91c5e1c647278c3f2a213c2677b8f3f13463b1c6a884811a563f7c71b88211e962c2435f903aa77f001c7a78ef71e7e268c7bd8ec71c9643a423d8dfd139638d48375429a7c63d3c77b8f3f13463deca148133039e392c7ef8d2aaab33d3c9f18ef71ef6529479f89a3199a332caac95451e9e4efc640939b2aaa4f8c77b8f7b294a38cc79f89a315663b1c6a88481197a32e46f5904100161fdc5ca8f5323763c248d98ee121822fd47a78ef71e7e20cc9bd90d104a61a547a38ecb2402433ca28938ea1833f248368e2f1c62099479e927d184233b46ed8dc11b7a046c3148d111c9e38dc4108e350b96241c8778eb320de27a42e890c0aab33b6caabcebd1d7e30f44fc8628a107320465f8cb9159653c42ac8ed2a6f73204716953127c63d3c77b8f3f15663b1c6a8848120063ae407f8a75024a4dec74b91f71b7a38c493e9083095627a4688555597ea3d3c77b8f3f10664cb47659201219e51449c755539ab23b7c04f872113aa45048fa8eb91bd20ee47be55519a4e2b4c318953322813fb65b78a791fd9553e4838eb8a8c33d3c34a8f471d9648049f18ef71e7e2cc47bd904b1d823f446938fab2a8e4e5ca14948928c211546c58d7d1b2e4c4c9678ea91dda4504a22873905ae24ec87f8bd91f89547e717838301be3ae4a8f8e4eaa9b3d3c77b8f3f1066349c9c88f472a523b2c98953bf97ea55147a78ec71aa2120476f8ef71e7e20cc8f982530d2a3d1c7659201219e51449c7554ba7c63d3c77b8f3f166220cc7bd954b1e9e3bdc79f88331a4e3954645939b265a3b2c9008f05219e4e9c9c7554baa9654a49c88e53272e50a4a229461026635fc6be8e4b21fe4efc695554b9e9e3bdc79f883328062e0c693931323f63b2c9c7932d285229dc69e539b99164f8c7a78ef71e7e2cc47639403272e4ef48fc90cf27364e3aaa4ce2f1d2d551e5fa93e31e9e3bdc79f8b311fa21a547d58f47272e4ef47658fe0aa8b509c9f14fd99c0a3f6438c9543a37649c2aa0c66f20ed))))) (q (q (q (ReplayFast.packedGroup 6 0x3dec1f28635257554e645e83a318fa32449f18d271d6645046cc95392a6239dc843936f1ba2376c6b68a252a1a41ac7ce8cf513d225846ab55399c5a5262759cdbd071239daa80cc8b1a4e395472693e327b23b2c78292011e7e2cc482989e1228248bc6de8d9b2a0239daaa9cc9127c6393468e900321a2094c34a8c8b1a4e39549ec8ecb1e0a480479f8b3120963b0482989e1228248bc6c58d9b1b1e365c76d8ea91dda0e2416b893b259a3ccc7e150dd9b2e416a9cbd3632096333466583b9127642ac7768d97246a3af43a48d22aa8b22f46408e76a7c7349c7a78ec71dee354479f848127c6551471e939727aa3b6c86e955328c238943e1873b29924e3c75994451e96434412986951e8e3b2c98992cf23161ce47278cf91cf93ace7a78ef72a8a4e5c9f18e3d27aa3b6c86e95531d8e35442408edf1e7e268c7bd8d27199a332c8f982530d2a3d1c7659313231634ac725847b1d7a3afc61e89f91185532671e8f4f1dee4f5476d94611c4a3b1c6a884811dbe40d479f9403170632f465c90cf23f64e449008be10d2a47e412981bd23e6462c7278cfb1e7a0bc47a98e651fb6450c6f394c91da1462e6d394aaaaa74e5c86e8f4f1dee55149ea8edb196e38f49f18ec71aa2120479f8cbd1972518471287c30e764494867938f18fa554ca22918b197a32e461f8da725de38bc4838f3d2a723aca8c5ce4f19f633e479e8e7d05e20f8c84c8dd72315554e7a79545272e4f8c71e8ef727aa3b6c86e94610f86389439d9125219e4e3c63e8f3f15663b1c6a884811a4e32ec65e8d591e9602d485f87ff173a004c10d8e751aa639c486390c52aa6232c7188d3b1fb638bc683cdd124f944966458ef727aa3b6c71e8ec71aa2120476f8f7b1e7e500c65e8cb9240247e47658f470d2a094c86891f31e9632048928cbb197a32e46288c3f1b4e34449778d051a0e38bc7a151259a56393c7258cfb08f61c4c5738f3d224a0bc45878f53213235246e8955585963f6aa30cccd1996518461e8ebd1d7d51867a78ef71e7e268c6668ccb2a2e18a286ed42727c54f567bd87230d624f529b4c72326d1555e7168c810e4218c4aab8edaa72f4f8c7a78ec71aa2120476f939721ba518412990d123e6555486e8f4f26f64e5c7638d5109023b7ca30825323e64344aa28e3d1dee3cfc4d19429265a3b2c96787391de6511473e8f4b18424fe2779d0d11e9e3b1c6a884811dbe3bdc79f89a3199a332c3df85991e963bf441094ed26fd437686e93e31de613244a08e25272e4dec7a78ec71aa2120476f8ef71e7e3f446938fab265a094c76590d11dfa480498993c328f64fa46b68eb92282284ca9683b913e63bec7d14ef3a1ba4decaa28e3d27c63d3c77b8f3f15663b1c6a884811fa2349c7d5932d04a63b2c868920126264b3c80193c3162651ec6b68d611f923a5c75c91411c5a38c41b1952d23ee11841d98ef31a994e5e9bd95451c7a4f8c7a78ec71aa2120476f8ef71e7e2cc481a8f7b28062e0c9cb82532a961f0c2ea938f1dfa433c8fd93912402394ca44943d1a9e450c76d8767281d4dee9f18f4f1d8e35442408edf26f64e6caa3825321a247cca1195559c4a1ceca228f4aa737509c9f1537b99164f8c7a78ef71e7e2cc47bd940326f64e6caaa54318d2a3d2ca18554d85ae3ef29facd2724024c4c86793f4aa231c649b054afa3f64e3aaabd5311d7155169f18f4f1dee3cfc20c8ec71aa212047bd904b1d82349c6668ccb2a8a555c71294af2a223b6c7f6954d18fe511439d85d51e96434478e82530d2a51847a3952b1d9643049008ebd1d7e27e46d4909d1b42367c6ca91411dda3aa41dc92a8aa9b3d3c77b8f7b27c6544476d8fed2a8a52bcaab8e251d8e35442408edf1e7e10644d18cbb199a32f466591f31ab2094ca30954d0e763d2c75e80b51d7e30f44fc8da91186427471b8d8b1d77431c75d9040aa235514a5795571c4a4f8c7a78ec71aa21204693904b2a2231fc39d85d5288a3d2c8688f1d04a61a54a308f471bd63b2c820920100163f2c5d683b90f324504a648eecaa235514a5795571c4a4f8c7a78ec71aa2120476f8ef71e7e349c8f98d5904a61a54a308f471bd63b2c820920100163d4c7e5873b0baa3d2c8fa80b5217e42f46598bd918fa0ee498991412a3e5442a22cc7f1e9e3b1c65d8cbd016a39f485f8ced0ffe39ac87494cb9cea50464c590c6aa23358487f54afaaae3894aa293e31e9e3bdc79f8ab31d8e35442408f7b28062e0c65d8cbd197252bca888edb1fda5044a8382f1038a1564a658f3d1c5e1f0c39d938f219e47ec9c88be10d2a47e412990d11db23d2c69d86bf1c624312a65cec71aa2120476f91f304a61a549c887c3271d50467128ec71aa2120476f8ef7197a32e4a088c810f864e3c86792011d963d1c34a825329963cfc6108ced1a22393c2e58da7244a4bbc0058e2f23764fbaa65ca0b05e23d4ca7892250956532aa08cec71aa2120476f91f304a61a547a38ecb2402433c3e1938eaa235514a5795571c4a4f8c7a78ef71e7e2acc7638d5109023dec65d8c7318e232f465c8deb2082002c3fb8f53237641a4a888f3d1c5e3f4c89a94a50f861cec9c793910d2a094c86890031e961afc86390c5131638c41bd90e91a7647dc38c8a751d7154467638d5109023b7c8f982530d2a3d1c7659201219e) (q (ReplayFast.packedGroup 6 0x27e48b7550da7c631bca5d8c411c7a2fd4a37936321a64e3c5e881c72a1a176479f8ef71ea23b3c8278fa91a8a366c41491912a1d52ee9f18bf528de322c637936321a6349c72a904b1d9e3104a5d951f1c6623443629399271e54ac2ec929f26ea3b2c78292b302f60e74a4891e9276e18a471a916f13f215840a58fa91dda54b46f890c0aa3f4f8c63794bb18824d8c8698ecf1922349ca8f953913ce21ac1118b8f25ca503c6de95531ea24ed48668ef6a81f4e6ca0795530bb24a7c9ba8ddb1b823b2c7ce936f2402391c8a08daf045e454c6cc85932a1d54e6a5d8c4126c6434c7678c8b1a4e3954a9c93e31a4e4e340c394bb27c6412c76094971ea24ed4819940528e2363c6cb9003272e3bb4868954ca71b503c9c655398bb23cfc94f93751dee3b2c7a892011e0a54e479f8ef71ea20e8c45e85d91902310464893e3197a32e46de8eb324ca39dc7d491bb04d2366c0968e8126de48e497184f11c8d54e68a08d992a1e05ec1ce8919284647a48eb862922de27e4a9c8fa8aa3f4f8c6378bf528de322c9b190d31a4e39549c78d4510661ec4414929f26ea46447658f0528464ef2860c93b274716647ac52b399224f8c9b190d3253e347480190d104a61a5469393751d9648048258ec12a1e363c6cb8d991d523bb48a082d712764acaa95c6c511a231049b190d31d9e4f8c5988ab3134648e491b811b1afe31ac9a4952b1d964e8ca58552b91a22cc46938e55277a3c129ccc6c511a231049b190d317a2543494f93751d964e62a86c8331662268c82f92370d9a046a9cdd3e3271a349aa87c5d92472416c1178f0ea71b3d449da94711b324ad2a07cb31030e0a3ca5d8c8126c6434c767903519164f8ca018d27117a0e8ca078ecb28da47e49c691410d2a3664129923920b64344117812d200652c495e950f184a30a418d8509051e32449f18775202a4a8c9cd936b2a1a4dbaa87d52d0afe3ed48438e770f320a0c6e88ddb1da23b84a87906eaa1b2334810caa920414e6e71689471fee1fd48fb540f9916349c72a92a724023c148a095391b3248e482d822f025a4af296bc7991f69554e1d188bd190232f465c927d24ca20ac8dd9415a1923a04a0a554da566094c34a82d71d51525e6de80fb190232449f18cbd197222f41d1927d24ca39dc41591bb1c5a242413483c921923a04a96936f1a222aa450292e51e0e4bd414f8a3d2546355aa11c22f12c63d8a963d3e317ea51bc9c78c8b192231bc3ba84811dbe4b1a6a2c1c717a2344aa0bccbb197228aca4cc90920f952ee9b190d31d9e4f8c5fa946f191632448258ec11a4e32ec65e94bb271e31f4a4c8e250d8a279c435941725ca54b477b80b51ea242fc3ff8b9d1cd645c47bf8e750b2a431c86288cb1316274c2358d11066a49f48438dd11ada372c6e08dbd1c5a15fc9b792631a8a350c68e8d57200643441298695271a51b47548ecb1b1e083c9008f4328464502a4ccc4119164d8c8698d271caa526446891e6a9334f8c5fa946f29764e3c620936321a63b3c6458c911a4e3954a4c93e317ea51bca5d938f18fa31049b190d31d9e40d46458c912806349c59888a71346525c4d185091662061c9f18bf528de52ec9c78c7d26c6434c767903519221dd42408edf1b7a55349f18bf528de52ec9c78c8b1a4e39547268f7b27b2554c7658f5129ae3c12aa6cef71ea23ccca938c4f2a9a2eb434a8b9d04a649f4868811320064dbc68e92d7155254b44848fb4a92f525c7a18f511d96313ca3691f922823664a44922f20b64a54117812d039e29dc6a494b1257e14a46f28c2717de2fc46158e351e724f849728ed1016a552aa4cc5d91e7e4a7c9ba8ef71d963d449008f0529323d4463e8c4119224f8c6de8f33073a164c8f48c4f281e24241c4952d1f5204b49cd54999e8645041ce8593123247a48eb8c4f2932366464893e31a3a400c86882530d2a31f48258ec11c5a4daca07936f1ba235b464f834512c23ea46ab950d06ba430c3028ea8a84724648eb8e44a3cf551c94f93751d963c145f593bd02f60e748b291e723d2046c314882108f645bc7858f63186a1d8495555479662268c91b81cf02354e6e57f8628a81f32449f1936b1cee4dbc71783351c8e36bc1179152aa974d6472f90be989f4d8c6668ccb051203dc972952d104253b49764f3399162fd49f18d271caa412c76093d31e0a400ca3689e1277a4344917822f025a258c1298d8b1b1e365c95e86951d523bb41c482d712764b347998e8ca9773104645936321a6349c72a8bd1038e52ec94f93751d963c14944882923224ef41178963189d52ee6d188331662417c53b88eb29753036a368f04a76f349c900914117ea32449f193b7024a2b2c9b752c7a58e3474a1a8c0caa5b1dd42408edf1fa23bf496890aaa8530d1498c537b83c64c5a6aacdbd18fa382c6aa4f439a4e39549008f0520a64502a98d0031a3a309c5f78bf118564b5c7cc860b04fd55365988f4718fa322c6938e5520963b047658f0513c248bc6c78d971d52553477650cd9c1e320464893e31c9a347479f831b1afe35f46cd90cd1db64dbc6ad9530a82f389464893e31c9a347480190d104a61a546458d271caa4f647658f0524023cfc5988bf528de412c760905313c245049178d8f1b2e3aa477682d7282e4e3c63e8fbc9a774dbca988edaa577) (ReplayFast.packedGroup 6 0x3c3c6d19191232e543c91b811b1af627c48cc540d8ae21ce485f87ff00e645f470693e32976325c63794031706349c7a3869504a643448018d1d281a15c439c90bf0ffe01cc8be89311a92363c91c8e3d025a405c1c492bea81b47f46cc92391c7a405c7168ff6aa1b366491752c7a9764f8c6378d27258e4d8c8698ecf2a1a325c9f1940d28524f8c9b190d31d9e5434a0694712976325c75889a306362cc46378c4128062e0c69390dd271e313ca1f93e727c6325c4d18c4f1a8a14247a3869504a643448018d1d184e30ac6258c4d1a7e40d445381871d0624ec9bd8ed09d0731fc64b93e3197632f465c8e83175a391c3ff80131c9639d47888571282e54b47cc92e515d6431269fcd3f202a2f54a9692d51212003ca3e936ea7cf47f46cc9489245e4a5482d8e3d045e04b470b8d4929624af46148c251c864f9c2b8813f2a9638b440d857f26de4084a96554ba11a4bcc1418e371dc214a471a8fc0a87f4f8ca868c9718de268ca5d8eb121ba4e3c6278d45206a14245988c4128062e0c69395470e7238f4117812d12c64af4a1f91fd1b3248bc94a81cf1a9254042948de517de2fc46128c2b1c6a4f841598ed117b2552a963cf511dee51c47bd8ecb29424c4aa3ec62523cd304e2b092eca87f1ce481a8b31030e0e246f8952720c143764198bd11a25351664b8d44a81b4d8c8698ecf2a1a20cc9f18c6f2976349c765931327ea325c9f18ecb254e347480190d104a61a54a3d936f2402268c598818718824d8c8698ecf1a4e32fc65c9547281a1ce471e812d12c6437495e8ef71036313ca1f8c12a3cf0e8c64b8cbf197a32e47698faf13e63cdc2b891bb1d0243aaa86c9a316624f8c6378c412976368c3ba84811dbe500c69392cb259e3b2ca8093bd246e48e408d91f91af627c474c8bd7221d540611789632961535e4488d6922a135169539436a8532f9ca1b55318eea120476f953121a1526665d8cb929314dd672693d8a733397c90d543f992e412c65f8cb91b7e09a4a1f50dd992e4f8c76592a71a3a400c86882530d2a48048258ec11a4e3dec7278cef1c96437482d8eed1b36363c6cc8edb1d52450440d8931127640e480f8ed50ab14e965f794369d63500c5c191fb27222f9c758551f9a4e480498990cf2a51494e29c9252a85f330468e942ea9774f8c63794bb192250046408bf528de32ec65e951f274a38943e1873b271e556497253a591a24f8c64894011902322c5fa936321a6349c72a8cbb197a4e949cc929f26ea3b2c7828beb277a05ec1ce916522ce47a47b9949125ca1efc05a8e7d217e30843ff811b1cea38dc863551fa6c6434c76793e318de52ec64894011902322c6938e55197a32e4a8f8e25285238949f18c912802320464594031a4e32f465c828f166235146408c8b27c6349c72a8e4d1ef64f647658f0529ae4ef47a88e3d2a01351677b8f51117a414417890991ada36f47a18ecb28da47e48a094891c7a50847169318a853176479f929f26ea3c3c77b8ecb1ea2480478288bd20a24ef41788e7b02f6246484c882b23ae477c6b68dc11b7a4dbc8a08d992852413c7d48d451ed150a69f1940128424324716853925663912a8fd36321a63b3c9f18c6f29763244a008c811916349c72a951f1c7a50a471e936321a63b3c5fa8c91166254348f38ef7209e3d42a14c5d91e7e4a7c9ba8ef71d963d449008f05209e22f49de8fa9073a24648f491d71e660bc484c8d6d1b8236f49b794292281547e9b190d31d9e4f8c63794bb192250046408c8b1a4e3954a8f936321a63b3c9f18c6f29763244a008c811916500c693828f1346543477b8f51117a51f4a3691f91e660bc484c8d6d1b7a4b1c8a083a32a565082a8fcf3f253e4dd477b8ecb1ea2480478288bd1e1e4ef41ce891923d2475c79982f1213235b46de92c722820e8c6cc94211c5a3eeaaacc0b51cfa42fc67687ff29963442a48c3331042033479c52b3931e355a787c5d9045e258c787552b9c5a4c62799cc9128024d8c6668cbd1972332c8288a2b12ae54b4972882129da4bb2a3ed3e316622fd4a378c8b1a4e39547658f051e863ccca3e550d96624d8c8698ecf19162fd49f18d271caa39347bd950d27b23b2c7828f4329ae3ccc7a851e7a7c64ef491c8fe11b363b2c95f9436aa0322f4a8053999916349c72a936321a632445fa93a5253e4dd47658f05277a0e747f493e328de51449c753a5a7c62cc455993bd1fc24e94765550d90664f8ca37938f1a4e395472693d91d964e9c78254018eea120476f8fd123e635649689400a9774f8c63794bb1c7a54343628c4127c62fd4a378c8b26c6434c6938e5520963b3c9cc938f18fa479ca95929f26ea4acc765817b073a3c148f494910c5238b48b7856102963bb4a9687992ab1479e3628c4119164d8c8698d2723ce39529a4cc4726915436a5d93e318de543463e951f1c4a21aca96939b27c631bca5d950d2a3e21aca968c9113ce4b94712904f18fa32ec6668cbd1972332c05a90bf0ffe004c73a8f11236a431409a904720ee1e6485a539b9ea24e6c9db83b90ece411aa9ccb31247248dc6bf8d9b0266446c95e551f98824d8c8698ecf1c7a322c6938e552a8e176479f929f26ea3bdc7658f511e0a413c9de8fa902f60e748f4951ea18311d47d753b79dee3cfc7bd8edb166250f2a8fc6291a8b))) (q (q (ReplayFast.packedGroup 6 0x15c479e90c51c5e4b94471952d1dea4b8ca9c92390bb2366c7d4543d9ea23bdc79f8f7b166250f4a449239246e3b6c8a08d8b1b1e365c70b81331d523bb47258931027e0b5c85082e71e623f0ca42938e9deb15fc1a39016a91b2f3c9f18c6f10662cc491b8a7721455106a80945f192e35345f393e3258e500465d8cbd1972510439c8c7f074639f474290bf18421ffc5ce8e75230239ec62985711e7a4314717862525ca4dbc410811b0e3a2b44a0c8f62a88354049f194bb28be325c7588d4d17ce31bc6d1938f2a522f3c3d8882916b63a0c8c8923924d648daa0ccdaf22a54fae79f93eb1c9d49ae6bd81330286404462d8f62aa034f8ca5d945f192e3ac46a68be726c6434c76792c7280231bc71e9501271e49ac5e78e25283254049358e251a9a4f8ca5d945f192e3ac49c78bcf18de3cfca208f7b1e7e38f46a68be727c64b1ca008c6f197a32e4a178f3d0eba221c73d882b219215c49948e4b19da523477a5441a90a3d42a0ccef71ea23c3c1ee812d045e258ca17952d257a15fca1053bba7c638bc31291511ad24dbaa80ce3d27c635345f3945f28723b2c9008c9726c6434c76792c7280231bc693873918fe54049f1945f18de3dec9dd93e3258e50046378e43045e393a9ddce271ea1540677b8f511e1e04b411789630746390c14792bd037e42fc2b88073202e1ffc8be8e2d071238347fb9140a4d74f8ca5d945f192e3ac46a6936321a63b3c637952910663c3aa2fcd4d17c22f9c9b190d31d9e4f8c63794bb1b46500c96791f91d96433ca3893f71ea22cc4a2f938f179e49ac9f18c6f1a9a4d8c8698ecf29764b3c7658be72a0149ae91c923727b635ec0998143221e316ca58545fa6c6434c7678ecb27ee2cc49f19035258e50046378d2718fe0e8ca2f93e31a9a2f9c9b190d31d9e5404637545fa91248e48a08d8b1b1e365c768893b28be3eda6a6d36321a63b3c9f194bb28062e0c693931323f63b2ca388d4d1ea249ac9b190d31d9e349ca5d93131d964fdc59892c727c651c46a68f51277640d4a008c6f28062e0c39c8c7f11a2522491c91fd1b16363c6cb8d492a0a3b42935d38f0f863b2c9fb89a3166220cc9f18c6f11a248dc0e78a771a7d541616b940d92763f1269fc11b183a417a6a6cd2729764c4c76593f716620a3ca018b8323f64f8c9639401197a32e46a68e251a7e503469f90351a9a349ca5d93131d964fdc59893e318de500c5c195051c7a34fc64b8d4d1c4a349ca5d93131d964f8c6378cbb197a50e41ee80b7025a54b497292bf02ba1afc862857f24d55416a44923923fa362c6cd8d971da250e495f838907ba54b45a19504a81b4e3c39c8c7f281934fe69394bb26263b2c9fb8b311a7e3a62aa3ccc119864322a00c77509023b7c8f98ec32801353669394bb26263b2c9fb8b31051e500c5c191fb1d324b1c9f18cbd1972353464b94012a8e349ca5d931327c63b2c9fb8b31106631bca0c8e3d27c64b1c69394bb26263a64a018b831a9a325ca008ecb27ee229c1478c6f197632f4a1c8c27185604b495f8f3925ca057435f8957218a41a434090c9211a1894716838926de51048fe5419a46e29dc69e5547a71e1ce463f83a3281b3a1485f940d26521ffa79cc8f510423ce26a6cecb27ee2cc469f52c7a9764f8c637936321a6349c76792c71a9a4b1c9f18c6f1882234436295469a9b176494f93f7273a3b2c98992cf1626325c6a68e25099254b45eb8ecb24024d8c8698ecf27c6349c65f8cb927d20e742c991a523ca45446c38d6d1ad23584a50936f2282391c7028a13283239a484a4d4d96264d8c8698ecf27ee3b2c900939d253e17649f48c9716262f5c9f18d27197e32e42c99191234a45443998d871ada35a46b08e971f924dbc8a08e3106c638b46ab83b32942353472387251c0a399c84a537b9d0654a29f4cbd7247248dc6bf8d7d0266408c8808f632943311c8914e8390522d6c8c88e8322a1549e6a18dcb205d4fd65e88d1297df2fbca1c53bb9a4e52ec9898ecb1d324f8c637877509023b7ca0192cb23f24eec9de52c7a6c6434c76794bb27c631bc6938cbb197a4b1c71293f51e7e4fdc77b8ecb1ea2480498992cf219e2f5c64b8c4113ce071c4358f0f25ca4e3ca968aeb02ba43140e28e6b1d9648046d18d27209642f41dc879922823bb4a448c11073a307c8f28245262d440e8c89102a7eb4f8c963886b2a5a071c4f38c6f18822cc4712936321a63b3c9fa8ecb28e23d44a938be72a0248e491b90dd026652c2a93cecb166252ec9f194031706349c65d8cbd1d3247ec9c78d3f192e4b9481a8aeb02ba43140e28e6b28722fbc5f89526a7eb4f8c963886b2a5a279c63788331c4a52ec693920126264b3c9fa8c971a8a4b9457594a128f64f8c64b936f030e349c65d8cbd02ba11d48628faf05a238bc78893e928324502a50cf511dee52847bd4e839afa48e2a93cb31030e52ec9f18c6f28062e0c69390bd2a4e1e648fe93e11da134fea5d93e318de1dd42408edf28064b2c8fc950127794f9e3cc952ca87f399c81c52c7a6c6434c76794bb27c631bc69392c727ee3b2c9898bd726c6434c7678f0f253e3104a14943f02f60e742c991e9023618a423d916f1ec630cc3749152a87f2f5c78785d92a1e48dc6be813322063d043748cef1c8d43763748bd71afe35f497c9102a853) (ReplayFast.packedGroup 6 0x349c65e8cb91c7a540464b8c8b1d624e3ca918e25284a071c0de922500161fdc8dd90691cce3cf471793b71ea23bdca388f3f1d9648049898bcf21fe35a46b0936f22821c6481c8e4f0fa23b6aa91d3e32a02325c6458eb1271e2fdc71e936321a63b3c9638d27197a32e4a918f3f27ee3bdc7658f5126262f945e794852a5654a40de87b116b648948b2916722d24eec0058f7323763cf44ab92e511ea208479c8fd518c20dc491f5485aa02325c9f1936321a6548c94f8d1d20064344129869519163ac49c78d271d9e4fdc7659313179e308c9008f3f1dee3d442ec8e3d258e412c7608cbf19725004a4281bd0f622d6c038922522ba475c3fb8b951cce354ca6b936f28b63b4c71789c322a2391c6c28d6d1aea35f46b08c47212a45048088dd32116401c12281431c1a44229dbce25192e4f8c291913d282202dc9725411997632f435f9410a7372f9ca1c5425a7c6071ca00552ba7c6325c6458eb1271e349c9fb8ecb26262f3c90085d9197e32e4a958b5b00e24eeca6b91d726de516c76981451cce20ac843908f149e15c4a128f76aa57322c9fb8ecb2a3d44268398ea8a8b738b440d826928b63ea2a91d3e32a02325c6458eb1271e20cca8f8ecb17de552c734cd13179a09fc32c8d3ca0434f8c64b8c8b1d624e3c5e888331a25552e5f89438a8fb280413f5485a7c6540464b8c8b1d624e3ca008bd11a25540671e936321a63b3c9f193c9271e5404a428e2528fa5214712950127c64f249c78e3d258e1dd42408edf2806349c65e8cb9051e552c71e9501290a38949f193c9271e349c72a902127c638f49e4938f2a0252141ee952d192220cc71292c7197632f45f6946d1a3a400c86882530d2a39a4a928f511dee02dc21b92e52a4612ac6888e4f0b96262c3e892251db6002c5ca8deb20d246bc82b8ffb218e38c447e8d0b0c5e355c88494bcaa474b1c6408cbd1972548c79e50219e0a3b2ca388f51038e5492aa5d2cb259e3b2ca388f51038e0f74a96947f23f23a645e79014a8fb3cfc9fb8ef71d963d4496792d5838e549280ad42f1e7a50841788e2d12123d4c9e590411ac2362c835547f82aa3b2c9f18e250eea120476f944f28fe347480190d104a61a547a34f9983c6495aa27cbe128062e0c6938e2d1212513c8fe510982aa2fac5f48187258e412c7608bcd04fe108c88488dd017e3aa492b90a11dda498c5a192a8aa4b4b1c6408cbd19725492734d3e327924e3c5e894bca90b54049f193c9271e349c72a948527c64f249c78e3d26c6434c7678d271caa3bd42ec8f3f253e4fdc77b8ecb259e3c1464088bd287a20a45ad8071232e475ca20948d25664b8ca9654859ea23bdca388f3f1d9620cc9d38f04aa731f4472752e3917a32045fa8e3d258e32f465c94f1288e0bc42bf89051f5233b43e88e46a5672f4445e8c811d964804959548d97a222f46408ecb24024f8c515952d256732449638d2729e2156495991411b7a3f86a048f0c9deb4f8c9e4938f2806349c4198ef5134620cc9f193c9271e2fd464088bd287a3f84765947128822f446894ef5aa523a649d391f8a8834b1c9f195231e6550f65fa93e327924e3ca368ecb28a15406a8293e327924e3ca008bd1258e38f49b190d31d9e349c72a94a30bb23cfc94f93f71dee3b2c7a89201259e3c146488bf517d64a240aa87b110522d6c0388fe922ca465c8a4914d23ae31046a68f0b104214a471a83e91f5237ac8208b951dc244341c4857f10364504a9693c126dd54169f193c9271e071ca00510da58e37ac9f18c911a3a400c86882530d2a412c7608fc120de37f4688813f13d23aa46ab88dd041e02548864d4d85661a9462b832b24914ace9f18cbf19724f049b78ed31c5a0af49598ff6a7832fac5f48aa91aca23348a7945504fd4f26a0190cf279251ba9bdcefb001543068608eb8a947142441993e32802500c693952f28de4e3c5e8928923f23f8474c8ecb19223104a2f8d1d2006434412986951e8d517e6128c2b056552ee6bd8d79221d54bea018be12a5e54a2963d3e3258e5004a5d8cbb197a517ca518ecb259e325c9bd873918fe4f047128e7d217e33b43ff8b9d227a39d439d941125c94f069e0839d23d22cc42ec817b27c64b1ca00937b18fe52eca518ecb259e1ce464b945f26c6434c7678cbb197a35343df859925ca54b441094ed22dd353673e90bf19da1ffc7238e751fbe38dc41090c725c94f069f192c728024dec63f94bb29463b2c9678739278235345f38c971a3a400c86882530d2a4804637904b1d82349ca4492392282362c6c78d971d525414776537ba9463b2c90090cf28be4e3c3e18d4d29463b2c90090cf271e2f3c9e0945f17ce4f8c637952926f61ec441480df23224fce9f98f62a783517c9f188d118dd528ea2f8d4d17ce4d8c8698ecf27c631bc9fb94a3166248e491b8d7f1afa04cc9e094b0a8bf35345f393e318de52ec8258ec11a4e517c64b94391d62347476590032402434412986952a0250f4a8093e32976517c64b8eb126c6434c76792c7280231bc65d8cbd197251047128ef528823894a808d4d27c6517c64b936321a63b3c9639401197632f465c8bcf291a176405b92e502ba1afc86288691cf63cf471786250a464dbc7238d691b5e30fc81191229deb4e3c39c8c7f1cfa3a1485f8c210ffe2e7473a91811cf6)) (q (ReplayFast.packedGroup 6 0x547c68993e31d962fbcaa58bcd04fe196469e544fa2ce208479c8fdf11763d8a909c09f1f5152069f1952f192e322c758938f2a024d8c8698ecf258e349c5e8948110661ec45ad919d0bb24a7c9fb80b11d9648049898b1329ae45449b78d871ada35848a08f2f242615647a98e64a9034f8ca978c9719163ac49c78bd11a254dee8a98f62a42740e4a888fa91c8e2dbca504f2f991638cc9b190d31d9e4b1c65f8cb91cca1fdc733913120723ea47978e2d1da6425467f92129e5f3cbc7e48b6f1ec54ace6b3860b1abe4412a97d50126c6434c76793e32806349c9e4938f2a5e4f8c9e4938f2a024d8c8698ecf258e349c72a8cbb19724acc9bd93e3279252049c7537b8bb23cfc94f93f71dee3b2c9678f05192231049d387b1105201c48ce919723ae02c49bd8829232e3104a80936321a63b3c963944f1c7a4da43148aff1f514deea96942f0c5238d48b789f91f5237ac9bd93e31c5a19bc7e4857d26dd4dee9b4904126f631046408c911c664b1c9f186a1149e53c49b88ddb1b8249cc9b78e470afa1114a3a552faa5e4f8ca00936321a63b3c9638d271caa32f465c8c9117ea3204a288d271caa20cca2e8833274d51767828d1327c63b2c9d28bc7179a09fc32c8d3ca8a3176494f93f71d9648047828beb28a21ec4414916522ce3dcc734952d285e524497e85d128ba324471784ab1596391c9b78c3f28e9517679e82f1213237046de936f28ba04948a0552fa59e54bc7658bcf27ee3a6441993a723f139a63d8942f2a5630f48b7552b9052465c3d88629029645baa28cecb17ea5142957d2a9255d4dee9bd9076a85f1784a1754759b5e3a9aa17c4451ec54f068f48352a89f4674058807123b6475c5ad91490f6245945f58c8119223b2c9008bd11c664f8ca27807123ae2d6c64893e31a4e37046de936f27824502a27d3711c5e12ac5658e4726de311c55486310b723c1c7d981651e154dc67659201258e349c825927d0fee41047868de722824dc48c3d44d1dd94bf63ba848125f952064198bd11a254ace9f193c9271e2f44a80936321a63b3c6938e551a2620cc3d8882916b64a7c9fb9165232e45247658f0517d6310496a8f631fbe4edc959552fa7c64f249c794031a4e4b3c76593f7106654bc9449308a76f208478552d58bc211ec08d542d8c624dba886d10d1f5154163908a7920d94ace3b08c4705655316a628ec0a74b32449d25501a58e4f8c693950125663894a828c9719163ac49c7942d27c6541464b8c8b1d624e3c9598e25258e32f465c81c7280206f496a93e32802389465e8cb900161fdc8dd9069276e3cf296ad2251cca12dc2e1932921ce0f743ae952d1e7a2ba49bb542d9ea23bdca388f3f1d960a3c9009313179e071c0de942d27c650046938c8b28e23b2c9898ef71e7e325c65e8cb9001646ec79e8e2f21fe361c6b4936f0e32393c61f911aa85b39947ed91411b163584a16906aaa0b4acc712950127c632f465c93c9271e541496a8f511d8e3bdca388ecb259e2fd464081c707ba54b480a8f3d05e242646de94811c5a461a80ace2f09562b2c727936f28ff30fc9f552d5aa0a4f8c9e4938f256638949b190d31d9e4b1c96a950527c64f249c792b31c4a4b1c3ba84811dbe32f465c883328fe4f8c9e4938f038e4acaa3fd52525960f7405b952d28fe1e8c25b85c3202a3894a018d27179e113474c91f9289e4fd434090e71982330c7bc5015a02a50bc79e875d237639d4a3a90d11d86439a80ad4031a4e3a64a5e91f8a8ff4f8c3ba84811dbe3894a9292cb258e0a3ca018d27197a32e4a3f901528fe3894a928d27280620cc74c94bd23f14b569fb8ecb259e530496a53f59976333465c8ccb1df6471c83b8fa306fa42d2a3fce252a4a4b3c9f1877509023b7c9658d2728062f3c74c947f23f1549696394c12a495416a8292b3a6c6434c76792c727c6349c65e8cb92566325c6458eb1271e4fd4a9581bd1cd220cc3d8882916b63cfc9fb91971dee3b2c7a89313179e4eec8108f3d287a0bc2734d2b327c6325c6458eb1271e547c7658bef2a9639a2810c95714564b94a96882129da45baa95d3f525664d8c8698ecf258e54ac81092b2aa573cfc77b8f51294654aa9fad3e32566325c6458eb1271e54049b190d31d9e4b1c6939401037a2f449fa8f3f27ee3bdc76593132a3e20a45ad807129ae475c9b78f5127ee3b2c90085d9258e32fc65c945b1dea38bc4e191511c8e361c62392f89deb3b4c2ac943d9ea64894a51c4b70b863dda9fad3e3192e322c758938f280220cc9fa55239882046a959d3e31a4e39549e4938f25664b1ca9194a326c6434c7678d271caa50f49f193c9271e4b1ca018d2710663bd4a9794c11d324e9c8fc543d9e7e4fdc77b8ecb259e3c14a608c81117a50f4a469440a5673d4477b94711e7e3b2c41993a71e0952368cb8828aa47528c9f193c9271e5404a9193e327924e3c9b190d31d9e4b1c6938e55291a4f8c9e4938f17a220cc689548d8bb24a7c9fb8ecb259e3c145fa94c1190222f4a1e87b110522d6c0388c41232e475c314948d256654b48b789f91f5215fca2355239ea22f4477b8f3f1066344aa51d3e327924e3ca008bd12a024d8c8698ecf1a4e3954a5193f71d963c145f592890f6220a45ad8c4122ca465c8a48629023620848b78f0b186a1a92a80d2c727c6) (ReplayFast.packedGroup 6 0x50f46ae92cb259e3b2ca3893ff9882268c9b18ccd19964b54a58876125de47c46d68ec49caf1d2472b4ef59d7243429e9cda5221d3576a80943d27c6500c6938e551aba51c4a3691f91e0a4f4c9b190d327c631049d29471206a54044d18ab3030e3b3c693942d1c7a4ff47f5800b172a3f2c7988d531dea4b1c6f5903518fa520476893ff07721d9c96653ffa7c654b426c93949deb4504a398ed127c22fc4a5653d3988240d463e89a327c64d8c6668ccb27a6002c7e59069175a54c42948ef52a5a1e64a2853d3a06a268c0c39363199a332c7f58e3d293618a46098ed09abb50f46938e551d963c146ae93e317ea3b2c9e9900321a2094c34a8beb17d24804a808c7d030e0a3c9638d2720964ffc5f58be91d9648044d181872a02349c825800b1f963cc45d68eb127c6349ca408e2a9d633bb475891411b3a4f849198ef705ba3deca529522a7ff53149b4949b27fe3bb2a20ccbd197212ac6768904a91b367426c9234a6db4b1c9b68f0ca8a3304c7684e459a9255566ef9554a8e74b1c9b190d31d9e4ff46f5950128e615cc7225473a6c6434c76793e32a5a2b4ca3994ac9c8b277490b542da6c63334665811b0c5220848f892fd1d8a123c0a5952ca6db4b1c65e8cb91b7a37a47d38d1119f233ec9b68904a93731f49638dc51bce3f6c7d385331a2242fc67c8e729d633ac4a804e2b8f3238aa6aececb2402540463e8c9115664b1c9f18d271aba1a843df859925fa54b4199949b228236f46f4927d21321fdc2ac8f0d1f4e38f4a164d5da7c62fd476593d320064344129869517d62fa49008187051e4b1ca808d27209635747768e452096540476592011aba3bb40c3828f27c6349c0058efb28a22e546a987f72096540476592011aba3bb463e8e3315664b1c9f18dbd1bd249f4717948d0772123c96692fd1c5a53f2a46c00b238a3cc47e595011ff202d475890baa8a34504a4d944d1eda5144a964e45a98a4da49ff542d9a2241b4a88942ca7ff4ffc9f18bf527a6400c86882530d2a4b1c8258ec11bd23f6c7ba8eaaa7ff45049f0944d27fe3bda758cc4127764e52a62d2c7298a412a6aecc7d258e32dc9f18d271bce357496393e31a4e3f2c79894812282526ca9685731d624ac26aec00b20823f6c7d39037127615cc715d141293654b29eecff71b26101c9ee906aa9372b4ca4d4feb9d964b1c9b18ccd199641046c58de71bbe35247688a8d18264002a1ed3e3287a4b3c76594711ea240d44d192c72a024d8c8698ecf18e631c4620949728b63fac3fb8f530b2a551c89a5253a10e494c864522d8f8a1a0405086d71a4e500c9e58da1259e3b2c20c828f258e4f8c3ba8cbb18e6333465f8c710596435c6a4925f245a33046618ec31c563de48688e2d200647dc5c98d5d1c894be606192349deb4d8c6668ccb02964bb2a98ccbb197a38dc41092fd016a431aa2dd363199a332c71e87a3096e170c31493cf265727e49764feba58e4d8c6668ccb2082362c6f38ed11fd647c47625497a6c6333466580f7051254b497e882129da4bb2a3ace0120dd50f6a8093e3287a3b2ca388f5128ea4b1ca60940327c651b48fc8c7d17ea0a3c6938cbd19720e8c45e9497288e53c473190c9228238b417885391d0234449958d0b244a1fdc5ca927d235e415c6e88d6d1b96498ca2e906aa8eb31049f18ecb28e2540463e8c9113464d8c8698ecf189e51d40058fcb1df642fc05a92e51042046c29483e91c6a516c453850921a254c4801952d1a3a4ecc2bf92bea8b7094c34a8f46a8eb4b1ca608c7d244a41042e585331ba2344485f833528e951768538d931a9151d693e8b9ca87b2fd49f18d271caa480478293d3200643441298695287939a6a808c7d17ea4b1c9b18ccd19963db406185611d7a3b6c691904f2a9322f4a234d3b9c5a540463e8c9127c612d44668d3aa87b4f8ca368beb17d2540463e8c9113464b1c693904b287a002c3fb8b951f963cc477d8d532a92399c9f1946d17d62fa4a808c7d030e0a3c693904b1cd2399ca808c7d20965204776950118fa32449f194752a5a51749638de91922268ca8093e3091e15cc97292cd10421d9c620939502360fa476d545d87722eb2734d1411cd254b4a2e93e328da31f464889a3051e4b1c825848f0ae64b9485d88210c5e310429492b11c6a3bb49d98e2d289951765d6879928ba3bb2aa4cef71ea2310462790bf175a02d431792e5104214a471a93bb22824f847768de7242950f60c392c7209650f44d18187258e412caa494c4a87b3bdc7a894c129894eee9f1904b29020ee477684d92a595176a268f6d28a338b471a93b2a8eb061ca978edb20724dbc55492f526e309fc0f184d924ad55269b18ccd199638f49c193691db6310431489f92701506e6f58edaa4274dac9b74e6999224f8ca4d8e2d096a233476d951fa9c64dbaa40c93b1f863ac631790baaa5f367c43b9234aa034f8c9e495012a5e1f0c9c753c9a19e51bc9e4920117ce50e4765552faa024d8c8698ecf27c6349c65d8cbd2a5e325c6458eb1271e5204a00951f10661ec44148071233a176494f93f722ca465c8eb80b11a3a3b2c801920126262f947b98e69285e54b4909800b237641a4a2792fd0d7e1744862941b1c625522909d2c7037a349c7328fdb2282362c6f58d61242641aaa8fd3e32a5e325c6458eb1271e)))) (q (q (q (ReplayFast.packedGroup 6 0x4f8ca1e940f259e3b2ca3894150d8a3d42a0ad36321a63b3ca0792cf1d964fdc0c393e328e240d4a1e8e252a02500c693886b13ce54b497e90cd279650549f1943d13ce4bf4435952d1c4a54043cc922d00163f2c7f5522da7c650f4a0792cf1d964d8c869886b2a5a4b1ca808de71c4a1e647ac89dd13ce4bf48668ecf27ee41047ed8fa71c7a170c9e7922d016a4972a0ad2131da149767e590bca4274d8c6668ccb18263db2866c3b912123e8c27c8e6b1fd702d485e540fa87a1b14a0750479db63bb404f944ca81f540463e943d1c4a4b1c9b190d31d9e4f8c6938e55197a32e4a07950118fa50f471292c727c6061c8238ecb28e23d44a6089e725fa3fac0058fcb016a42fa7f5d0351fd5411e0c3828f2a0231f4a1e8e2527c6349c72a904b197632e49008f0528da21aca9691092282411c0058fcb1df62eb43cc8eed289a38b483b8e351ed9411e9f1952d28da0a3ca8092c72096411c716944d1dda379c8669040a08f540491f93e32a5a51b45f58be918fa412c823879927c23bb2a07c5d91e7e4fdc77b8ecb1ea2480478294c1281e494c8a089e724264bf4820925d00163d4c45e91bb0b2a5052a1bcc9117e250daa07d3e310d654b29f0c18727c23db477b80c31db5442663e92c71b7a37a41dc9253175a53049b48b9d043649f473891d52211494e78683b91d0d50f6a80936321a63b3c9f18d271caa412ca1e85d9253e4fdc7659201259e3c1463e9253281e494ca80936321a63b3ca1e93f71d964b3c63e8d271caa3c149008f3f1dee4a7c2ec92c727c6412caa692531c6654049b190d31d9e50f49fb8ecb259e31f46938e551e0a4b1c65b8ccd1b7a37a4a9185990ae652147ed800b0fee2e547e5913124fa46bc6a99057236e42ec7be92cd205e18bc1f192110ece2d449568cef1a02496c8e58dc91a51548e79f936321a631049638de91b7a38cca808c7d19223bdc76793f7253e17649f1904b199a332ca9692e300161fdc5ca8fcb1e62471c733913124fa3b8471786a129023bb485884d9284a4da481c952300ca4dbc7168d571552147c7cf8fb323b62362aa6d1412a9a3bdc569949eaa9b54b42b9848f25fa3104199954d247e002c3fb8fcb1e62399c85d862f25623bb4a8f944d09ae29eca17919728595536a80936321a63b3c9f193fd1f5250b404f91970e6641b2a07d40f22825534620955300161fdc7e58e67175a1e647769397289a135c8cf938d285e02c48368fc918d2523aaa6cd2726c6434c76793f71d964804a0791411e7e3bdc94f93e32a5a2b4ca4f53979c5a547c9fa538d89ae29eca1791970235554ea80936321a63b3c91f8fa9013e412caa9949b1dd9433665b8de70f324ed67ed8fa7206d554e061944d1eda4794368549ba58e379ca4d9040a81f38cca808c7d258e4f8c6de8de91882503c79f936321a636f4a808c7d1dee4a7c971952900161fdc7e5906924fa42fc717950127c654c405a852925fa1c748cb8333285e1ccc74b540faa5a0ee48238bad0ece2e7410d927d1ce2475478691099f4e33ec6a04d85a3d2447aa8fcc911c5a0494a8f523fa58e37ac9b49040a93f54a4630894b08fa476ca17919f11b2527a630d363199a332c7f18fd5a3e23b12a94d363199a332c974c14b25d954162ec92c726c6434c76790411f4e38f49b48f411f521c4ca828aff25d152166f48c7d0a660b2c97090baa84b4ff47d4942d201654baa91d03920de37f490852e3a58e37a42ec936321a63b3c7868fa71c7a4da47a08fa90e26541457f872125d31ccc8c99197221b3f3463189ca9abb2b9c7b25253aa024d8c8698ecf287a4fdc76592cf18fa2fd46488d271caa3c149008f3f1dee4a7c2ec92c727c6412c7a894c124a64b1ca6093e31922347480190d104a61a545f58be91d96480477b950126c6434c7678d2701ee54b4a4b8ad1013a47a48eb9009298a1fdc7338d5d258e54049f18c911a3a400c86882530d2a5304a628b951dc2002c8e38f311f961fdc14492fd019a03dca968c7d26c6434c767904b199a332c6de948124fa3bb485887372a5e44326aed1411aba324471688cd096a4dbca718fa89abb515413f8bd50c163572929d253258e3bdc7a894c12a0231f49b190d31d9e4f8c8258dbd1e1a002c3fb8fcb1e6241a493e8bad066a24ec1dc8e471dda54b462393bb2a6214a438e8ad1013a457c8a5900925d1494e8a09253242641040058fcb175a1e64776925d117a4b8ca238e2d0afe11d4a268fa926de29ec06191931ed1494e9b190d3258e3b3c9fb8ecb259e530494f93e31922347480190d104a61a546938e551e0a2fac5f4950118fa176465b8ccb2a5a3ac4820800b0fee10247a98fcb237a45e42ca8bad1b6a37147899252a4bb31f496394c12082002c7e590bf1ea616542049179172a3b848db9057235e1fdc65b8ccd1996494c299862f0686375c6ec8dc924fa0cd46888e2b0afe171401b92632306350c92e4e2ba7ea540ea81903ca4274b1ca608c9127c6412c6f38deb1dda3ea40618f6d231e29eca268e2d068a484a929cc7d1f9642fc1f180b523964a04677833524a53ac66938ecb24024504963904b1d82379c6f58ddf26ca3ea4754918f096a29ec9ee52e9a46a35f46bf8c9126c6434c7678e2f066a044c723936f15524ba26aecd63229d50f69b190d31d9e4f8c3ba84811dbe) (ReplayFast.packedGroup 6 0x32e4665828f030e51ec87f948d26de38bc7768de71cf2002c3fb8b951e62471c73390571da638b47fb93dd1c1a3aa416b9359214206147ae52119a4e50f46458ecb262648445898bd7254e3104712950127c655343df92fd10424acc38e8ad1232e47a4a1791510e663a5c6c388bb223e3d8a959d2a718824b547ef94ed1ea95536693943d19163b2c9899211162638cc5eb8e1f1882389464b950126c6434c76792c727c6412c732954d00161fdc2ec8f3f238a399c77b8ff9256632cc0789425258e50f47328b951aa61fdc8988e670016471c8348f311ea6540439c8de919164d8c8698ecf199a332c7e1921713a63d7481d9039194a2c247ff8f89203e3ddc3c09272a84b3bb4a12903926de41946b490231029411e8ef909ca4234b1c6f48d27287a322c765931317ae387c7128c972a024d8c8698ecf27c6412c6668ccb1cca002c3fb8f31238e399caa685d91e7e3bdc7a88c4f15a20274a6b900926de40e47ae8fa9230e54bc776554da58e50f473287f71cce002c8e38f311bd2349c6458ecb26262f5c6118e1f1882389464b950127c6412c6668ccb134651ec9b790391eba461c7768c1109b2443c1b38528a30f24ec90b521d86ba04fc90e4f2f988a4bda959cd27287a322c765931317ae2c4c5f28be3254e325c963950127c6412c732800b1f963cc4a408eed256609fc0f18f2f030e4f0c6be92329e5f1764a439257145206048c7915129ae1ccc6b68f2f26dd521e9b18ccd19964bb63a492eca87b54049b190d31d9e4f8ca018d27199a332ca1e9487230e4b3c81a8ecb28e24fdc0c389a32a9a54b49088ed1208e4f8ca008c7f258e31cc6389522a08f411c9e555239bd20ee4a915187a90e54049f1943d280231fca0193631a4e39546668ccb206a461c77b9365287a54049f1940118fe521c8c38ef71f66349c825946d1d9648048848c9127c62fb468e900321a2094c34a946d1d9648045f58be9287a5404a00948726c6434c8c38ef71f663b3c6938cbd19721754a948eb127c651b45f6828f15664972758c5d91d624f8ca3694011fd64f04a7e4eb1a2823ac45699505001646ec9168f3d0e3a465c717942f247d4426a96910922823a1c7769213030e463c2ec8a7b2aa6513400587f71cce4e5a9b2d1f91e0a3b2c9cf818726ca3b2c9cf89a3030e4f8c81a940118fe349ca94922d00164db4a4d948b22814d96a9691091d0e4504768904798263db2743c7991d0e526a91fc7331f91461ea1e950127c6500463f94871f66349c72a904b1e7e39349ec828f15663b2c9008f0524ba54b48849141230e349c72693e327b23b2c9009501290e50f4a008fb31e7e0a3c5598e551e0a4974a9691092282412c91f949b208d461e00587f71f96399c5d693970f32461a92ecc9127c6347480190d104a61a545f58be91d96480463f92c720963b0469394fd22822b4ca2693dd1fee3bb47548eab1c1a263c6f3949b05ae355c0058b952376415ca20925d214153f66488c7f27c636f49b6800b0fee3f2c93e90bf1c5e2b2c05a936f25fa18c42a694fca90f3ecc9f1943d280254049b190d31d9e1dd42408edf1c4a1efc2cc92fd2a5a521c9b2948727c65404a1e94010b3254b43df92fd1c4a4d8c6938e55199a332c41092e3293e521c9f19501287a50042cc952d26c6434ca9487bf25fa20846488e251f663b3c6938bed17d22faca3695251a3a3b2c2ec9003240243448a0825315a61a5475895050fee34ec38e916522ce3dcca484d3b9fbe14a44e58e47184238f49fe84ab2a7d4b8e7828ecb273e268c9715365a5964b3c76593f713462084a9494ad13954b8ea7692eca93f521c9f19501287a50042cc952d26c61efc97e88211c4a349c72a8ccd1996527c6de943d27c65404a0087bf25fa4d8c869882119221664a968e251f6631fc76795250bb24b8c3fb927d1c5e12ac5658e4726de111461f8d851fbd527e7828ecb273e268ca7691f11d8936166d78d84aa4b2fac41088a713465244a768f7323c6161aa43d3e32a0250f4a0085992a5a1efc97e8e251f66349c72a8ef728e23cfc7bd8ecb294a20844538ab313463c144e58333019a521c3ea8d369f6754049f1943d280231fc9b190d31d9e500c6938ccd1996503c7d993e32a0250f4a00940f18fe349c72a904b2a4a3d448198ef7280a51c479f90031d960a3c0c390d124023c141298695293e2fac5f48ecb24023cfc4d18187051e3244a8093e3280231fc963904b1d82349c7f593652282379ca4d8d3b00162e549ee8ff72376415c7548eab1c1a263ca2082d7214249746ab549faa5a44248a0949f00163f2c5d687991dda51347168e68a93f3cfc0c39501209648fca4d8edb1dda030c7b64fb3a59e40d4765947127ee3d440c389a32a9a54b4a5f93cb24223b446098f6ca4234f8ca008c7f258e31cc6388de70f32548e5d68fcb264a39baaa6d035259e4b1ca018d2718e631c4a94922d264a39bc6f38de91da252349e54e6f80164f8ca008c7f258e32f465c8fa71fb614cc87390bf198239ba916d3e3280231fc65e8cb91f9646ec83490bf141654c4916525d817234427f5d3e3280231fc65e8cb926da002c7e591bb1e6241a45d690bf141654c49dd922d816a308497e941591c614a2a07d363199a332c71283a30f7e16647a892fd2a5a3bdc4108f3f134653b475e8d22a87b)) (q (ReplayFast.packedGroup 6 0x54a4620952b0a524edc6a652c79e0a3b2ca388ecf27ee3104a948833134614a4a80c5df1e4d50f655486311f3d313e717857d26c23ae2a28c8f12a9b311493b52e1997e32e408982691da554cea998edaa90b37a463e893b290a4aa47ed92e100163cc4a4053e3a7c65534a969451189e50f481a8c8b2a024d8c8698ecf258e500c5c18d2722e651c49fb8d452736061c8fe910124263b428b9d43d2a021ce49f1954d2a5a51448b98c41189e322c693904b197632f47659201262645046118bd728d242fc85e8cb30f323bb46ce93e1001641a468285d91e7e3bdc6b494d713ce1b1497e94db1ea14f86825950127c65534a9692c7189e50f439c9469217a1e647768c11192e3b2c9538d1d20064344129869522e6349c645931317ae2f945f18c2328a248048a081bd18824d8c8698ecf1d8239e49128deb1bbe38f49f08ea90bb23dd47d481812346030c80886a32a41440639c8de70f3239e472e90bc9ad34d8c6668ccb182534166088187221e0914919552186ce230aa34d43d192e4f8c76592a71a3a400c86882530d2a349c645931328a248048a08d612a9a54b462792c720963b0465d8ccd1972332c009821b1e2246d47388e791bce37ac6ef8eed216a3aa483b8e2d28d229ec8c78f74aa9b4b1ca1e903527c655346a28d2728a2322ca018b83273647f49b190d31d9e4fdc0c3948d1da2379c4d194712a5245cc4358c41189e540473c800b20d254c4294554d9a4e51447659201228245ccaa68f3f1dee54a42ec943d2a021ce496381bd19164c4c5eb8c2310d63104627904b2a42349ca1e8c8b1d964c4c8b98bd710d631046279501258e4f8c3ff821b1cea39c4a988e791bce3412a90d0bf1966535c73c92251bce38f47768d050c5230441b3901115a1535e693943d19164c4ca289201228235848b98bd71882313c64b950126c6434c76792c727c632fc65c800b0fee3d4c8348e672a6214a456894d722a24dbc7178b130dd23b4c7a88e470b865482a28d1731882313ca1e903519164b1ca80936321a63b3c9f187391cca39bc0058bd91f9641a485e953112760ee4a96886b1a0a51c49fb8d452a5248a69ca8ed09a0b349c8258ecb1dda4c4c60884d9184614a4568809d2022402412292569cdf1ce47328e5d217d45ce627943d192e4b1ca8093e3199a50040de873918fe39f485f8cad19da1ffc5ce821b1f9644f48b98ec91ce239bc7e78de71bbe341491486aca43b0ee490853dd9ce248928bccdcb1a85313ea80936321a63b3c9f18ccd1996389462794010f7e166497e952d104245e4a3893f7134653b48f88ec4a2f33894627950127c650041d187bf25fa1664a96941b104250f45fb8c8b26c6434c7678d271d9648049898be317ca45e479f8ef72a524eec38e809d22c2475c8ed93dd26c6434c7678e25189e4f8ca8094010f7e4bf441083a30b3254b4a0d91791e7e3bdca9493bb013a402438e8d27287a322c765931317ca2f8c63f92c7209639940058fcb1e6252047769257246a078c6be827f22de2f4c3fd91e0a7bb45045698ff727ba394414f8a3d24754eee2ec8fdf1396391c2f08cef1e8145e6a1e8c9727c63b2c9538d1d2006434412986951a4e322c9898be517c648047128c4f2a0250041d187bf25fa1664a96941b0e724b1c0de904b1d823334665828f030e45e462793e32a0250043df92fd10421664a968e25134653b41d1941b1fbe3b2c9538c7f287a1ce49638e6500163f2c79890bb2776272c2f08f54a2f345046b08ad3291a3fdc9ee906b1dda38347548d8b05ae39e40058b9508123cc48e3905722f245f49ac90a1243a3d72a0dc82126c633346658f511dee3cfc4d194ed1d7a348a627ce25287a40d4963950126c6434c76793e3199a332c6208c4f2a5a15cc07b848f25fa06f4410941b1d9651c49fb8f51134614a408d8e351c7a4ff49128deb00163cc490b9450a83754049f18c4f2a5a123c97e88210ae63104712943d1916325c9638d27254e48049898bd728362c4c6b4936f242245046b091512201506ea8093e3189e54b424792fd104203dc6208e25287a325c7a88ef71e7e268ca3d941b0a52046c9b7800b1c6a0fa477d93b30cde3b6aa0dd2c72a024f8c24792e51042310408d85291c7a0fa4a0d9040a42337a47328f871ef935a65898bd7188235a4a6b9101a2022b44a17811a989f313c9f1921128e254049b190d31d9e4fdc4d194971ea22acc0c39529287a35146208e25206a322c96394031706349c6668ccb285a06f42948e3d05ba48948f8800b1d8a3cc40fb92771afe361c80093c31da251cc8fe4c6195a63182627d3e3242251c4a80936321a63b3c9fb89a3292e3d44a948c411c4a50f464b92c7199a332ca168e6527fa1fdc73391f120723b149b781f725ed525e7129496a4233894a1e8c8b1a4e3b2c953920126262f5c90891411ac2313c5898ad322a244042a0942f1f91313e693943d19163b2c9899201242245046b08c9727c64a9c68e900321a2094c34a8bd71c4a4b1ca80936321a63b3c8258cbf197206f439c954d0bb23cfc77b8f51189e2b4404e94d722a2475c804936f1c5e1ba4a468e471dda170c6f394c520ba10247698e2d13c63fdc706917caa9b50f496381bd1a4e322c76593131ac22f8c5f28c9727c64a9c68e900321a2094c34a8bd71c3e412c7608ccd197e) (ReplayFast.packedGroup 6 0x52ec7088e371ebd34b600792f4a55f37a4a018d2716864aba827c7f7101237a4765936321a63b3c9fb89a328e23c3471e86291c6a54a46b4952d1da22d0c90b4ebb9d964d8c8698ecf27ee268c41981c7188251c45e88cbb197a54a4793935f0a5218a4704827f1c6e38f450092fd12ae3aea73bc8bd190236f49328a2b121239dc82793f4989f4f8ca018d271caa33346658f4f1d8e3bdc7bd8d511e7e40d424089a31dbe313c6968c4f1e9e3bdc76394cf27c6500c6938e5518e631c462081c726ba313c7a781c717a23bdc79f88331d414d768fc8f0522823b2c9ae8f4f1d963d1c34a82531dee3dec64088bd1b7a49f43fb838f1db238f47138f0d26593b667a78ec71aa2120476f8ef71e7e268c65d8cb929c218a477e8e351456242483b535d9d32436c2578e71265a4e0c7864d2da6fa0f4c2db88c123f23c148a08ecb1e8e4cb434a8de904a63104a5294e10c523bf471a8ebd1d7e15844fc8ed11db63ace5a1876727f539de71989091b7a39da627cf4f1d8e35442408ef71ef6533c9f1940317064e3c8679143240247e47658be118123d1c8fd86951b7a094c8688c4f1e9e4e3c86792011d963d1c34a825321a2533ca018b8323f22f848fd8c811b7a3b1c6a884811dee3cfc71988bd24ce426479b82f125c23ae47598f4f271e433c9008ecb1e8e1a5412990d11d8e35442409403170647e45f091fb1b7a533c64093e3117a499c79b92e11d7230146048beb17d2389451589571e9e3b1c6a884811dbe4e3c86792011d963d1c34a82531dfa2aa48688f4b1dee3cfc45380fb28062e0c63992f51a5a28f469b8fa5153e4d72759d4411c9e545476d8e491d65313e9be8339265a37a462094a5189e38bc2558acb27d63ae2627cf4f1dee3deca5286c521a2320479f8ab31d8e3544240927d24ce1fdc79b90411f4e4da46888edb189e3b6481f54cfa7c6500c9b190d31a4e533c70791731d963534a6791731d96383c9f194031a4e3d3c7638ef71aa23cfc24088331dbe3d1c34a825321a2539c526871b0d3e189c5e8937d265a47e474c94f91dfa54740e38edb1e4e15fc47a92c729a1539e7a794cf22e63b2c7a3869504a63b1c6a884811dbe3bdc70793e328062e0c9c790cf23f22f844e3811723f64cb49be94c129f23bf4a8e8c4129ce510ca684d4da7923b3ca38938f27ee293438d869f0c4e2f444198f5118de47e474c8c91286e4e94a608d4d2a5a071c7d68f2704fe23d49c592fd26de2d8c23a94b69a9b20cc5e882d327123eb413f542d9e4e23d497e52c796c63d2aa66d4c11ea65334a78552b914e28f487b82dd1a6d45ce9f18d271caa480478290cf0c4e4e3aa67d4031a4e533c8b994cf27924e3c5e8952b28064d8c8698d271caa4b1ca96942d1d9e51c49fb8c41038e20cc284945f1d4247e47828d4d038e4d8c8698ecf27ee310481a89a328e232ec65c8909245224249f18d27095e341474c8ded16864b347c69498a45331bca2d8f0d00163beca4c9077168638d4914542d97a24f8c6938e551d964b3c78288c10a4e31bca6d8f511dee3cfc0e388331d41536e6f48dbd1be6332c48494c11e1a002c3fb8b951ea646bc6a990571dc21654845908d210e328419a8d112502172c715825d1a1637646e692611a521b2489b54d7848a52ea682d36321a63b3c9fb9471206a3b446cb8da317a24d8c6668ccb1a0a47c46228ec4a58f533c9e4938f17a24d8c8698d271caa0b4c96354cfaa564f8ca018d271e9e3b1c77b8d511e7e12044198edf299e535ca678bd11e9e3b1c6a884811dbe3bdc79f8833206a3deca958d271caa32ec65c94f92a3a3104a1381c71db64df472483891be23a847828ecb1e8e1a541298efd27c24cb4820800b1df641dc71a89dd2451535e9e59141240247e476588c10a4e3d1c9be932d0d2a094ca6b8efd29a215fca8e8edaa9af2f441698ea0a7c3268c5988e2702360d9c0e794bb246151a67a594d591ea3c9aa67cf4f1d8e35442408edf1dee3cfc59890351ef654ac9f1940317064e3c8679143240247e47658be1180e3d1c8fd869504a64344a7c8efd2a3a509c76d937d1c920e246f894cf265a389ca6a9231210e363c6cb86811a923b4479882d71686486a9dbcd9f1db5484e3a4937eaa57500c693952b1c4a500c5c18d271e9e3bdc79f883324263894a7c8f4f1dee509c9be8ec71aa2120476f8f3f1066349c72a93b717a23a847828ecb1e8e1a5412990d11dfa2d8c7a588f51e4d4ede71294f91e9e3bdca13937d2a3a3b6c7248c411d8e35442408edf1e7e268c7bd940317064e3c867920123f23b2c5f08f4723f61a5412990d11dfa533c5b1932d1e96389c9fc5213a28645049c791f917a23a82a95d3c9271e45cc5e88e2526c6434c6938e552a5654b4909952b2a5a2f4471293e326c6434c60288c1276e3d447678a1916c64bf4a3493e311823d442938c6f1bd22f44825946d298241045ca8d53259a2d0c7508eed1052465c62088211ad214a2a34d2cf1d964fdc4198f26a4273c147658ecf28e24fdc2848c4128be3534765936321a63b3c9fb88331c4a2d8c97e88f51e4d45ce9e59141240247e4a368eca9a9b4ffc7a853b797a24f8c6028e251dee3cfc4198f26aa572f44712936321a6349c72a92c7a58e2f449f18be117d6230475088330f6220a45ad8f3f22ca465c8a4914d1dee))) (q (q (ReplayFast.packedGroup 6 0x349c9968fab1d96094c90090d1228236f473b92651dfa46eca7793eea1074df44608339271e433c8a192011b7a3b2c7a3932d0d2a094c86894a521063d3c77b8f7b294a320479f8ab31d8e354424085d52aae5384a30903f187e3b6c7178d2b27aa4264a9d50839dfa420c712873b224a3c3400591bb1fa54efe8fc8f05219e4504765938f1b7a53ac7a3937d0d2a0f4c2db8253265a43448f98c81294a51848418edb1dfa4f54a708f0d187e1fdc9df8e4ea55f4b3c9e590db1d9639c49578f4f1dee4f8ca018b8317c247ec9c78527118251fa957d1f9219e3a649c7884f095e51fa9aec77527925004240938f1dbe4d74a0093e32806349c72a8c91206a4abc648940127c6349c5f6946d0a4e230468e8ecb18de400c90090d12282094c6de8de90d2a3f847a88ef72926534c71e9014a9a750047f08f511dee3cfc0c38de91b7a3204648904b1d823c343fb8b9524fa354c82b8ee109562b2c6888e4f26de172c80a8c3f0fa23b6ca698f511dee3cfc9b18ccd19964e0475e8d23132a4bdaa69d52d0ece4b345a18eed1eea3aa409f8fc1207a38d46e694d324ad4abe8fc8f0522823b2c6de939f28e2268c9578dbd2802320445e92651cee46eca9683dd1e654abe7a883d30b6e31bc6f4949309562b2c688936f1f4e2e548d78d53255e4f8c1e9939f01f651c49b18ccd199654a43188f9f132a3f52957d52d255e3b446b4952aa6bb4b2c96793cb206a3b2ca38935d1d964d8c8698ecf27ee51c481a940127c632f465c8527118231bc7a88de91f424f8c2938c6f11823d446018c0517d62fa44d18833280254a41ee8ea31d4209fc60e945b0a523c3471b882105ba002c7a992fd21ee41a42ca89570b4e551c7df8ffaa6bb47e474c8bfd109e12bc7a88c6f1bd23e849b190d31d9e4fdc4d1883328e2333466583dd1e4e177ca7691f11d892f6e1ad8f269f4354b451589091f4251bc27c838f1df63d4c73d8fa71e7a3304873546f92123b2c9b190d31d9e4fdc0c393e31976333465c8ccb293241dc5a18e351da2304491a92572a5635e4122873123e2443c627cc3d1d893efe2358d56aa57061c419939524ae30744398f26a927320465e8cb924fa49943fb91bb1f4e524c13254d39c2234a29c0d363199a332c0a593809fc336f464088bd29823f82a3fd32d26fa4e0c78653bf895649f2841cde91b7a32047a78ec71aa2120477b94611db64f543b38f0d21061fdc7a98eb924fa4efc71784ab28fe34aaa6dd3e3180a301c6048beb17d23d3c7638d5109023b7c77b8f3f114e248c0c38833299e3f44693904b1ab247cc12986951e8e3b2c90090cf22824e3c29388c11f564df46f4938320822e546a994db27c623049be8f4f1dee4e0c6f49041172a354c8d7800b20d210243fb8dbd180a3cfc4198ec71aa21204a6993e3180630146048beb17d220cc1ad952b1e4e2f3413f54d39e960f747938bd929a649f419a8d111c9e172c4c58a050fa23fec8c18edb0e6e04fc4f492612115536e8fa8909259a2d0c77694db1c4a2d8c7938f4b183a30545e68821272a09fc1168d3703863efaa67d3e326c6434ca678c4f1c1e45cc7658ecf27ee20cc97a8c9117ea3204a378c4f22e63b2c7a78f470d2a094c8688ec71aa2120476f8ef726c6434c76793f71066383ca6793e3280632045ed8ecb1e9e4f8c4e38c03022e4cb49ae937c97b747e4867938f149a1a7c5e8937d265a4e0c45e935d17b6071c7af8f271dfa2f245de8a2b04fe53a49c59464a8df40d4a379471286e4e949c78a4d0d3e2f447a88c6f117a53040e38f271cc653c4178947d27c62f44765936321a63b3c9fb8833038e3c9c34f8c6f28e229347a880fb030e5234a9493891da209fc6f38bc11d760114728547daa5a28aca7490c9288211d4688936f140a4e2ca3e92fca5eb4f8ca018d2725ea4f8ca018b8317c2189ca5752f5a3f2433c74c92e18e364e3a9aececb1dee4e0c45e8c811e8e1a5412990d11d8e35442408edf26c6434c76793f7051e4d747078a2b29d238b423a857f1d723b6c6b28da1213d4d7677e886b1ebf3b2c7a3869504a643447638d51090240d49b190d31d9e4fdc07d81871c1e387ca468ed11bce410400587f71e6246f493e8db71b82485c75c8e352a172334a854c4fa99e4f8ca018d271caa313c9e4938f1ebe313c9e4938f299e4f8ca018d271caa4d74a678c4f27924e3c5e8936321a64b849e4938f27c6149c6378d2728da320445e94c11d9648048a08de91b7a49f43fb9040a5c34b3c7658ecf27ee071c4198ea0a6bb47e478291411d9651c462081c726ba4d8c8698ecf27ee03ec41981c728e22f446489437274a320445e8dbd24ce3cdc970936f1cee54b455495291e4e4bd47d28bc104fd4d7674c8be317ca2fec2578c6f1bd23aeca968909145637a4765936321a63b3c9fb89a3199a332c7d0935d1c7a12dc3d1862926564f3a9aecde918e631c482087f71ea61654aa391349ebf3d7c5e893e311823d4477b8f3f1066071c7504f5fa3f23c148a08ecb28e23d441e985b7109e31bc74c8c91190236f481a8c41209e49f42558acb1a224dbc5e893e307a616dc6378c411d964d8c8698ecf27ee03ec41994711e4e38247af952928793d7ea968de91f4e2e546a991af001646fc81a8ecb26c6434c76793f71346061c2e592af1da235a491a92570a52) (ReplayFast.packedGroup 6 0x165485e8bdf218a0294846532f9b1e4cbaabacd01226d55ce6cd905b2472009c7b155719b2255c279ac9091c1e2d0c79a4d5d8e263572a5ec627297955c64b99232a9372f546b384af293643c2a6dcde929b62d0c798894d1ef94a566c79294aadf3a5469a4e9b9d3644fa82cd5551bbe4162ab6c4f1263d417682e90929f0f34b475c4f5b837a3d6c6f48f86a45f380c9025103a20648baab5c7d720dd55a670580f71212418274dce9b23fd559e622910e9cd31664734556596e62a0489d55639b2e278491755619d523b02aafcc4127f155763378e0121213bfe09e8efea3674d745d84d818c162f5472b8d809f6331044359366a78f310426c9367201648d2945d28b1ee93c2651491a3285e1a8c08d52c9a6ba2ec2a47c761294139a677180131cd639fc75681d71cd14e3662086c50235467e06683331ec9547e6f3936b1cfe52ba945d14f030148666f68dc51d5e3b548c69219211224cc9454e698056438a72bc60b17aa311472b54d5827a535269dc9e1293f149c91752e39cfe43aaa45cf3b2aad526e4198bd721fe2624689536d9bd23e9a9cbcd891662392c713902ca89b149c94455538fd23bdaa82cf77134652742ea95049d0f256c91f8d13274e2f3c98455018c52272c60e9500a7534ea47a5523f9182213c984522d9eee268c3e1949d2a0b18a44e58c3f187a11ec7aa525d9b2249729e0c82113953de64848f931d1e3de2a7ec3b91d564d8a627cc13272a47c462752ed83c64bb492b4f399c4a174479c8f4a9fd7148ca9f55459b7a551292eca8d20013ac615783391e0544263ba84811c4a1efc2cc8f4b2156208426c89ca9f67149c2578f02a6cb23044279154a96f002c83490c4a8d338942e894689b0345bc879519b9052463c5ad8d6f246648d4122919b186230d48cc8d81229d54aea9590d1296e400a69fce250ba23d2c47a88211a7d4dce9b98664aa473aa47558bbda2e23dfc5de4f339e66551aa12c11701364c22959d1f9159e3a62a62cced226d51ce61088c30366046a8b9d06b1576430a94ac45522e64a529e1cc89212152de3ba84811dbe341468e8c9919362ec49ae94b71dca1a527c6d4d11dca1a529aed35d176a3a72682d29d1d963d1c7728694a96f3954a5b8be717c23d1c68e8ecb192e3c12914cceb01122042a5bd4d11a3a2fb47a394439d964a92a68cc911d9a4c4aa73d2c72666325464994e6a58f323c64694e7a6ba2ec26a6c6d110ea3fa4a7a544990662cc4a244ed99c4a255ca3452a5a54a3952995c0b71e713e9645e8f931b825022a9ed53d1f2552be5ca8fdaa6f31cec9bc4ebb979a055431390a297832f34a5e539998fe16643cc93991dc54e266c98407218551f641093baa4774c548c7882928f145865ca8fda9cc7344c224906aa3c736dc958536b9bce4daa857c1432021362679f8ef6a32735bc4ce91dd229a45148c9924718b2315c6c48717215e1fec8f150afa49e42bc61a9074a74b1c6c5e98d6f1ac2308c6ce93a51eea06048c7914522a2453c4148a7b214653d483588eb133a398c80853a59b3a1c6c5e98bab1ac22f849d290a310e648cc514918f22c229ec91d4e639872493a9d2cd6117c21ec4038916123ae48ea98acd9d26294cfe6c98407267d4dae9b592b0a8cb486c9b5c37d2429341e5d68fb71a0e2e7276bce2d119a4dac76b54e98f463ea25decd291a860324931523ba0d6430c55d923a9ebf204413285d11c413efe6c9860521853fee6408dc1159649f27d0c187246954ae79d8ff51d3e4074aab935d1761534ea6990ba9fab31fc1d18baca6c731fca3f94d39f9637a40058fdaa927391c0138fa8a8ff16645d6555baab6002a778cceb0e163bc2a77cf3b29de44faa7acbcf2146344c475895b1ace35bc611914d22a253d48088c5b248d53ce5f08f3b29e53f4e4ad93a6a24b35aca7a4f879f0e40ba93fcd7324fd4b9e97392f4aa773a6c97a55579caa53be97391fea9e73a6c7204fd1881e43c2841c571096e5422a6dcb4325614efe6df826920f14abe38c9272a9eb103c8a74bdb91ea2f6aa7dc1d11e81500e6c792949e671e8c7ae539f9ada36fc878840f1dad54268468381211d405e39c8c7f074642fc7358595202e542484352f5a3fe34baa06cded281945ce4079230a6bb4c0474e5013a602404a96dce9b25a54ae695c8b8317da2f9c96d54cfa7c632f465c94cf26ba45cc97a8ecb273e268c799935d25ea32446a884811dbe45cc765939f1346533c9f19403199a32f465c8ccb1e8e1a5412990d123e63204a7d8c911aa2120476f8f470d2a094c8f98c8121a24f8c65e8cb9138e045c996937d299a0bc4a7a54fba3f2433c9c78a4d0d3e4df499694cd05e241447128a2b12ae3bf47a5882129da53ea799d3c9280251c49c78c81149a1a7c7a88c6f299a0bc47998e2520a14d76a6793e32806349c65e8cb926ba4f8ca018d2718e631c47a78ec71dee4abc7a78ec71aa2120476f8ef71ef6533c9f194031a4e39549df8f4f1d8e35442408edf1dee3deca6793e328062e0c60494db2106536c6408f4f1d8e35442408edf1dee533c9f18d27197a32e445e8fd128062e0c8679143240253ac7654fd1a71e149c7e89383299a0bc48288265145633b468885cb244a1fdc93e8dbd228248047658f470d2a094ca7990d09fa33d3c45e8c811d8e35442408edf1fa2)) (q (ReplayFast.packedGroup 6 0x4a2c76f91951f8e46549458edf1c823b047c68edf1dca1a547208ff320262f346b18d6f2a56547c7f992c6aa3f547c6c99389184653cc38d8f4721a23bb480194471bce13e47888eaf1a3d511ea23871b1846364c5e68d631ade387ca348833051e43fc8518d1320d60344475899d221e316c61c9250a8d31c6c6118d93179a358c6b78f611b1251a46c485d91c36400c6118d931ac635bc5d58e1f0f6220a45ad8071228a45448eb90c322e641ac8c98e2d01fe037c12b924f1e3e30e48fb91f12022157c0eb88eb06ce491483b5469a8d2428c47a88eb1e96349470d8c3923e244440eb89f723ae41dc716906aa88f43c48a790f50bb236245ad88750d5251a485188f511d63d2c8cc8c3d187e3afc78f870b0056511a9c4cee50d2a34bc7828f471d953f1e90592c71c823b9476086952216547c7c6510b9dca1a5432c910b1a5e1c6c6b08fc72712475c038510b9e0a3d1c7655251a48e493c8f5d1eb085d511e8b9906b23ee38b432990769a3f52bc6dcc43f26d5547e7208ec11e8e547c77651639a920bc47a99554a32b387c7f9901325163b7c5f0862702aa46547f98be125163b7c77291631fe6404c6b186271d7601c48eb8fbf1dbe3b9434a8f4717c254ac6dc90d11a3e2f346b18ebb16b6453c4198d890d5201c48eb85d90c4e32447c08c912006358c5f08f61288e47c46928fbb1fee085c9908d8b1b42263c75c8fa923ee3fec36a854f1c0219bc30890969a3f4bd4760951f1dd9458e7d592c725cd465690592c703de4b9c97a8ee51f563b0434a8f471dda547c6c988dd170a465426b86d122ba458c8b68f651fd2347c59993a70cce49428cacff71f7e35d48398795232a442c4298128a2173fa48f68053221652f49d38495182a199c2b5822d18d24902a8fcea91d560b5ca8f5207a40e036a6dcd01d1d3e4d745d8528b9dbe4a2c76f8db91dbe3fd486895991d8243e47c695a31ebd36e689f8ee50d2a4e146dc91411fe64c0476f8ee50d2a5692945d28b1dbe567472a8d771dbe395470e8e551dbe54aca4591ff1dca434477e8ec10d2a4e14acf8db89c3b3874aab8be12b4638fc5148181231e20a453d8ee50d2a3d1c7659313191e32345d88f3b1dfa2fa45db938506ea078c0f7916d219e3fc431393a70bca515271fcbe9262a413471f4d779f1a3b048ff528ba27e3b9434a9385251645047f9930117c24a6a945cf051e8e3b2a96cc7491a49567e6b18d9d17c23a64640959f030e28a40c0918f1b12457453d86a91f7638b44668ad31d7247bc6e08acb24ce49f479b87f725b2555475f8ea90e921fec3028a8d20e64a2c6bb8c1d2509567e6408d631b3a304491a8f752b3e1d247558ea91f76377c4668ad31d723e94acb559d9fe6404cace95a9258e34bc77286951b7156a67f9959d1b3a56a45e6919b1d7556a60aa86271fe6482c963931503c607bc9738a29231e3cec8b6882914f63bf49d385e51fed569e6e38ceb239556965f08f471d96480494d55a397ca2fac962d2c525493e3674a8ee51f553d7e7af8e551dbe38746ce8edf2a562fa45f08f8d2b42061c514918f0bb236248ae8a7b1dca1a547a38ecb26264cec00595551d52181454690731aea511c7dd55a1a62a3dd403a904d1f1636cc867800b240255546a48eca9ebf39546ce8edf2a56358c77286951ebe061c8c785d91b1236e453d8be11f763d1c7c68ecb288e4c4a7afcedf1dca1a5472a8f751b723b7c772869517c23d1c7548ecb2aaa4c4c99d800aa88f32046478e2d0d523d8477c8ecf288e3ae46e0832715963fec934926524ce1fdc8dd91c31e6e3d7c8498ced1ba63e9c67a5447990238b4092834523de3ea451588bd0f46511aacdd081147641ea6dccf051e8e3b2a70ecf051d963b9495b559f975e0a3c26b86d110ea36246928c33186a4a1c6af8c1b22ad491670f916322ce491471285d11a6e3d2a87ccedf2b323b047fa90d11b3a384c7f990132602567487c8ff32026567476f95991d824c04a958ee50d2a567c70e8ff3202656746ce8e131eea48d46dc8e351ac62f3470f8ebb0c4e3aa45ad80712aaa45148a791d70016386c61a906b237a3bec9278e2d024a565c515959a9b733fcc7a38ecb1e0a4b1c6974e1d9f563a5287cd20b258e4c540f192e71dca28a48c78fab0d2a45745f98a7b1052196431381ef1a7a430c7fb90f91c4a35d46b28e2d1c3a3ae419390731d563aa46ef94af235a3c446dc907ca0e72374839559f9452463c4148ebb17e556769d2923b2415566e6dc907eab3347fc7208e5517c22fac96392f49feb53cc79d8ff52aae4b1c97355979d6e47bcacaccc91d79564e6df9138ab232814864558f97ae359c9af558d9946407aac5c5712a115626410938ca6130ce41579308a7db311c9f655879822061c6208c132b0b443c1229000a9f7311c62a9284a9271764a498fa919de53ea7e2cc7d1f89560e72d9214ab0308f451e8e50aaff31fc1d190beaafb3104435950f1e1e0e748f48628aaf731fca3f52e99346310443592e9205618a472591f11c8e3b1462a81f724ed45866f793cea83b416ca0e9238a567271c95954e98f662ef276bc4b529d23b5a7e2cde70f324dac7e28e7f0a664582abcc86b1e1e4f1aabbcc971a3a410c39c81bd18223104609901106ce14a446189e71c7a3d9c7e7815d00163d4c7e591c320d2) (ReplayFast.packedGroup 6 0x4bea8b4c7d122d14fe63fd92faa123434c763952b1e8e1a547728edf1f8e38b476791e115661aa46798cf11c3602240c88ebf208a30f497d814b279e49dc40d816f14ae36b48f78eeb1c8e52742ea8e4b021e4244836551f9bda485a8d6d4591df93f1e763952b1a4a434c7e38ec72a563b3c8f089a30d523b0c6798cf1187a46b4a8f8e2507461efc8f7949d27f2434c6788cf31d9e2fe40a59504a7f33bf49fc8d18aa3f326c64c951f187a3f1c8a791e11936326478092f7235a326c64c814b208a1a547a38ecb264e2ecc74e8bb0a5ef4f1497b551f9dca1a547a38ecb264e2ecc74e8bb0a78b4f148dc80daa35b40d4763952b1ec247c461e8fc7235a453c8f08c9b1932166436a9133176246e4404935d01b64c9c7658f470d2a3b947808db1278a49dc2b093359da237bca68c799242d4f166638cc11c362e6479e4fc7aa563b1c3548fc723de4f14a68914f266a1a547a38c9b19323b2c9938bb31d3a2ec299acc3d23c23b945dc90451e022aa499a4fc7a9a230f48a78c9b1932478c34a8f471d964c9c5d98e9d1761478e8698cf119e63b3ca4e91e113463b945dc8f010d8a4fb496a93b8a9a33b1c692952aa78b03dc6618cc1193632648428db30d01507e6798cf1283d46b68698ec72a563b3c6798cf1279e46b48698cf319e23b1ca958ecf279e453c8f08cc71982326c64c8bb123724d7406d93271d963d1c34a8ee51e02349497d8e1b132a2e649e29044a35b3494636d0d31d9e47844d18cf319e235c461e8da925f627e463691ad23c2268c64d8c991b4a1f4488d88c313120d9c5dc910f0d2a3004a6891b2a35b391c72592418d9e3f4e23d88c298db27e461e91e1134633cc678902b20364ee28b4ce470d9e392a848cc97192242448698ecf17f233cc6788c971922026c08b8d2f1e0a3b2c7a38695208a052ca825091a60a3b2c7a38695208a052c6625193a07a336c8374cc5a1a63b3c5fc8cf319e25412a04c5612469453e7ca90d3206a3b1ca958f61229e47c4a048ecf23c2061c6798cf1198a330464d8c99192e32448998bb11b662024308935d13e64c9c7698ecb1c363d1c34a904523264f3c70090911ba236fc9e5948d1da22a0490a8ce5212d464e97d91e0a20b1fec0c38749246a35fc6be90f5a4ee3074878554d83ee55328a7cec71a4a54aaa57d227087e4852aaec1a3291137766638cc118fe2412a0ed1e1166233cc6788d9728395026a0490351f2a54ac76386a923de3d848f0828f19e633c46628cc11936326464b8c9122662ec46d990d5101218449ae89f31da6386c55e8ebf199e4c8470a93271d963d1c6ee8695279e3b94700955d1dbe37446b68dbf2672425c9e58ed10a9e50946ce91731dd5377697d91e0a64f395464b8c9127a147868698cf319e23ddc76750fd99be1ab297dcc3d1b524bea70accf319e238d436a93cf1b5230f493b555f93ce557aa04c0f71986330464d8c99226620ac84253019bd61e8c8204d4d900e41ba885d1b11e6e322476950139fe6404a8f6ce551f1a3b048ff5391a7224e3a807cf811dee1aa299fcbeb17d223747df8d751ac64cfc80752e798fe31f48f994f3a9e63cec9734bb5a03a3a7c5d8935d1e76555a5d7cde71c4a4df47a8940528e240cc76390031d9641f485592d1299e4b3c63e886b1ab2238c97280b5217e39f43ff821b1ce233b47d39180a5a340cc83e90ab2792379c71281bd1fb6002c7e583dd271e1ce485f8c7f10d6500283ed40520064344129869528e23b2c9008d8908323b1c81993c927c6412c7608ef71a4e32ec65c8de71c4a40dc98992cf037a44047ed938f00161c6c7988efb22824dac5a1921105ae3d6483e936f1d5238d44ee8e2d16a23b6c6ab8dab1b2a222483150379bce32dc64594cf0f3231f45d6821b1ce23e9c82090371fb53be66f3927d0fee3e9a762d0051ec254ac6658ec4a1a74014869952b1df23d8296dcc971f2a3244981504397063e5681a8f94a00b401480190d120864b4496d4bb397662ebc5da920aa32b4a2c76f8ff3202646548f6910b23da46549458edf1c823b047c68edf1fe6404c6a68e411fe64c04a048e1517ea32046468c91196e3b7c77286951d822f346b190fd1d2a3d1c8f08f3b1dda434477e8dc51bce103c75c8dc115963fec84c92670fee4c9c7d390411bba33dc87454099fe64c047208ec117ea320476f8ee50d2a2f346b190fd1d2a3aa48f08f3b21a23bf42078eb91b822b2ca044d4d9a9a3b7c77286951c823b047a394af1dd9442e90592c7221639047728ec10d2a3e347208ec11e8e52bc7764e63a03a3a7c8d94d4d9b263b9434a8e411d822f346b18d6f1d2a3d1c79d8ecb1dfa3c146978c230e3635348358ad3119a398c8a790f51abe2d6c21791052146491c4758c5b2331398e6b18d930e3635348358ad322e6430c6118bcd1cc620a45ad807123264542731cbcd1ac6398aa04d4092aa947b68ca8ff320264a2c76f8be10c4e05548f691951fe6404c6b18ebb179a2d6c8a78edf106636245f0952b22d23fcc9635169a5ce3cec77e87fb1a4947b690592c703de4b9c97a8ee51f563cec76086951dfa3d1c77694af11ba2e148f684d70da245748b4916d1eca3fa451e85a718da3f4c92051ed9f7e3fdc6ba933f0f2a3fa48f685e5274d52be6f38ea91d560b5ca5791ad1cfe478a8cacff32026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54a48f890ab1d8a1e647ac89f922c14c9e80290d3264e325c7e394cf1d8e3d3c7678cbb199a32e466591e113462fe46798cf118824ba431790ab0f3242f43ff80131cea3c44a988f251a35326e8f88ec4a64f434c8028c9719223f1c9678ecb1d8e3b3c7a794cf199a47844d18bf9292e4ffc6a54fc79f8e1a547a38ecb264e326c5d98c991d3a2ec296dc5dd21bd4cd638592049f8f3f1c99a92da9a9b3cc46a65335a1a63b1c99a952b1d9e1aa46798cf11a3e3b2c74391ef293a349470a93351c6a54ac7b08ec71936326489991f110124ce270ad1e11662362c6f3932d0b6e48e2743cc9b193246e47434cc7979a0f746894e87a1a63b1ca958e871d9e47843548cf319e2331c6618cc101b60a0c70a90452122434c7638e15208a0a0ca958e87261e3b9476791e1106633cc6788cc31982071c77f90cb0afe4f3c8a790d32a563b3c6798cf1198633046369169279e15fca0e90caa1232ee451590cb1e7a15fc70d870b279e4bec75f4eff97a22d8c77f8d189c2b434c1688b951d8e54ac9878d1f1d964cd476791e1106638541ee8c6d283e4cb46f38f93212236e45e88d129b7338dc7728cc719862ee429988211a32255c82450919d8e54ac70a83dd23c2268c4198529183a344a8b4ccf319e245a2743ce3d1d8e54ac74390d31d8e54ac9878d1f1d964cd476791e1166233cc67890911c6a453c9e78def0f464cb4a018db91a914246869952b1c7a347c7658ee51dbe3b3c6798cf118da3894848800b0d020e1496c8e3d23c210646798cf11c763c84ab5910ca5b34b649e74e87a08a38541ee8c6c9b734cd464d8c9926b244cc404530f9f2a434c68f8ecb266a3b1ca958ecf19e633c464d8c99192e32445d8913326ba20243fb930f265a379c9808f93298e4f3c71e914f18da0f746dc9044aad738b42e295551f9a3bac4448d48a123326c64c8db2a5b3330c6608c9b193215fc8428db30d01347e64d93271766326474e8bb09d1f3a3c9805335a06a326c99a8ed1264e2ecc64c8e9d1761544e61f9512a21b330c6609084a66b434c7678cf319e24cd47ca910d1f8e3b1ca958f6123c2061c64d8c99192e32445d892db22664d7430893271d96347c7ca8c9919362ec49ae93271d963d1c34a8ec7226620ac7e392db2a5647840c388330d52330c6608c9719224b6464c8c9b17624d749938ecb1be254ac7e392db212255ac6a491e1030e3dd296cd04525b23a1c91a91ef1b2e4cb43d1908e9a3f4f2c6ce9091246a47c471a8fc111ca3dd46a45335a79e4cd4a95523f8596489a97bcc3518723caaa0ed0d31d8e3b94a958ecf23c2268c3548cf319e23894a0e952b1ec23b1c66491f0a83b3afc61e86290a5252748f78b6310423462848d0d31f2a4c9c7658ec71d9e1aa464b8c91212234948f787a3265a4c3ca0e4d25a1a63b3c5fc8cf319e248b2ab5cc9b193244cc30890d5288e333c6ff956aa88f239436a8fc0a21b434c7678cf319e244349e794471a4a3e547e3952b23c220cc76386a9192e32446ce92f71d963d1c34a923f27960e243b391ef208a3a1c96d523f993632645d98e9d17614bde64d8c99264e2ecc74e8bb09a4b40d47688c9b264e2ecc64c8e9d1761511ea238d2523c2061c91a4d25a06a326c64c8ed1264e2ecc74e8bb0a88f40d4a2390d319e633c4763952b1d9e44349e786a91a4a47bc2bf92d9208a1a547a38ecb25ed511e76892f69a4b3f1c96d92f721a640d46798cf11d8e54ac767910d279e326c64c8ecb1da23d1c34a8ee51dbe34943a490450cde1d9c3d38f011dd6511c7ca91e1051e325c648923f279635948b9544797663a745d852dba5b6326c64c9389a52e2ec297bcc9b264e2ecc64c8e9d1761443681a952b193632645d8935d264e3b4499acd9f23c2061c763923506da3492ac9ce072b254f166b190f09e5735bc0c3923524ae35fc6bc824524ee2eec88751e3830e367c91a4c6da3c2268c7638629187a34927e3cc9b1f8e3b2c9938bb319323a745d850918ac234928a7c9f91a493f1e8698fc71d8e54ac76786a919e633c47a38695229e2ee462090911c2a411463693cf0afe19bc8f15091a1a63b1ca958f470d2a453c5dc8c411dca3f1c76791e113461aa46798cf1198e330c66090911c7a52748f78f2b21a654ac76386a919e233cc767949d23de38f46618cc11936326471290c91b661a02795c5291c6e208468c8289016a43247959048a3c7478c8f74c6d9d8e54ac6368d249c2b052c6925091a1a63b1ca958bb918823b3c8f089a30d5233cc678862910d61b14692904523de31b42bf93cea29f3b1ca958d2521a63b1c7a386951dca453c8488f012a563b3c7b091e119e633c461e8db123e233148228e15193632649e24e15a5f649dc70a93cf0ac240d464d8c9922662ec4404935d266a4c9a662cdb1187a26546eec14b24ed453e8698ec72a563d1c34a8ecf0d522fe46798cf1074616648f790451a4a052ca825091a1a63b1ca958f470d2a3f1c76786a919e633c464d8c992122453c86990911d8e54ac7e38e2d1d9e478420c89a30d5233cc6788cc71982326c64c949d1bba3b1ca958f470d2a3f1c33790451a4a052c6624ddda79e46e406d8ddd1e7a33ac36294b51d7e391c4fc910d1c95453e8f7881b08ea4f3c822914f23120bc28a7d1e11d8e1aa46638cc11bba3cf46758ebf03ee) (q (ReplayFast.packedGroup 6 0x434471581871976333465c857f20ee42348438e3524ae3844a718ca90ae2329c0ae90bf243e32ac35654e39f8e3e5469391411aa212049e591f929c622f45f48beb2616504a715d37d27b231fc85f8739279651047278c3f25de3fecaa74cf39a3a400c86882530d2a33ca9d9cbf9246a38d42b08ebd27663afc2bf94711a463b2ca4a4e81a06a268c1478e71144a2e5477091af20ae002c77d904b1a4e32ec65c8eed1da235149008f4f22823bdc7a38c971ef61a549be82530afe434483b908d210e38d47408e2b0ae23434685825d1f3a3734931945c9f3b3f1c80193e30afe42346a884811a4e3954715857104ba380478291f71d72300c4b08d65213d3a067e390d1001646ec3fb8d5109023b7c65e8cb91c9644f4740833523e64b3c23d8c4102ba14a44f38f4aa7eb3f1c81a8187051e3f2c6a884811a4e395482593f51c5a4ad47768ed11a8a48047a791411dee3d1c64b8edb0d2a4df46d0825308ea43446488eb918fe359485f8fbb0e723c12940c5d91b124a7c7a78ecf1a8a4fdc6b48ecb240245046ce8c9717f23d4451481812012479404e8a2d250215fc23a8fa926de3da43678f9ca503434c6c48ecf27ee3b2c64b8f51208239c45128b951dc2002c7e587f7196e332c84690872502434c6c48ecf27ee3b2c64b8f5124023d3c94f93e31a4e33346388ccb1916329c74c957f18462ff4abb9400a5034b3c63e88bd066a42fc9408f7707c638ac6ec91ca9fb340d47d78d271e9e362477b818727064f549be92b51da252527d7d0352096349c7d790d31a4e33346658fd9228248047658ecf27ee061c991932d1b2e4d0c91a4faf9dda3b449009141181a4cb2991d0d31d9e4fdc0c38c6f28e2365c5fc4fd9999a332c6ce8fd9030e2fe491a85611d7a3afc6378c0d28e23b2a7ecd0d31b123d3c7678c6f27ee3b2c6064f9d8fa23d8aa4acc97292933ce693938522814f667e38d5109023b7ca1391f2a56b434c7678d27276e3bdc5fc8cc31b3a4ad29dbd3b719e1330e7e38f4f17f2367c95f8d1d2006434412986951e8d39b681a90d31a4e362c6f58e6d21a63f1c6f58d8b1ba6412c66190d3206a377c6f58d8b1ba64f8c6938ecf27ee061c5fc8ef71e8e51c476d869504a643446488c7f25f23b446a4920127b234ac3e88c3f1b4e33cc7e38c3f0fa2369c88d8e2f1ba637446a88481197e32f465c926529e246ec2ac8f3d2136545475c53d99f8e434c76793f70832354424093e31c9a4f647bd8edb1e8e392c367869518922c3c1298e4f21a2324463f8f9d19da4df47ec80c126463ae2661cecb1dda4a9c64b8cf11dee3d3c5fc8d691ea23b3c68e81871452060480491e50bb202745168fa919861f4461f8da71ed2427431488c322a64dbc716822b12ee38bc7d78d5708d63d9a661d0d31d9e391c7b18f9d0d9e500423d8cc29cdb45049008ecb1da233c47678ef727ee061c5fc4cc39882230a678cf3f030e4be476d4cf3a2362ffc74c4bf99e9e35146b4923499233f1c6a884811dbe54748f94c97a7c6349c04d8117254930369f18d27159e271c95254439a4e4f8c0d1809b022e4cb4a214d45a06a349c72a904b1dda3b446a28c0d259d3a3e63792b39f2a4f8c9598d269d8f4f2c9cd91fc9f8f434c7ca90351f8e3b1c7a78e8f28023b3c64b8c91259e533c9f18d2717f233cc6788cc3284a4f2c73690d31f2a3b1c7e38f4f1a4e4f8c6488c9719864c2463792cf1d963b3c5fc94ad1d1e533ca00877509023b7c8f089a3030e3b0c8688cc11ad2442492e916327dd39b6768893b1cda166485595292a0939b664b8fc7299e3b1c7a78e8f280231fc3ba84811dbe3b0c6608e6d27dd330e81a8c971f8e533c7638f4f1d1e500463f877509023b7c64892cf1d9647840c38ec319e633c46618cc11ea2503c9f782f1110e39ec7358f5323aa20ac85f90852a8e14cc54c8f212aaa3f6c6a48de71eea3b42747d005206a3f1c64b8c91259e3b1c7a794cf1976333465c8ccb17f233cc6788e8f1c4a4c9c71a886b0d8a304c8558f511da21e6468d8f5901ce3bec6f78de723aa1a047909546a64f3e5464b8c911f8e349c99392e927954c9e86990351f2a325c7e394cf19224b3c9938ed11d1e38947638f4f0eea120476793e31a4e478420c8ec321a22fe46798cf119863304a128f51283e31bc6f3886b21561e647ac89dd279e45a47b490c0a83f3e547e393e31a4e325c64892b2a64f3e547e38d2723c2061c64b8c9125d23db49e552e9a00a434c64b8fc7299e3a3c7128ec71e9e3b3c6668ccb23c22fe46798cf125d21b144f390ab1ea2433497e4f2f97323cba747d0d3206a40147e38ccd19963b1c7478d4b192e324496793271da23b2c7678f4f23c2268c5fc8c41182652b43144e8fa1a640d48028c9719223f1c96793271da23b1c7678f4f299e333466591e1134633cc6788cc319823a3c8699035200a325c6488fc7259e4c9c7688ec71d9e333466591e113463104609941f0c513a3e6378c411826525c3148e3d22d2432474793cea64f434c7638fc71d9e3d3c64b94cf199a47844d18bf919e633c49938c4122c2434c7638fc7192e32449678ecb1d9e3d3c8f08bf927fd45867a8949722c23f1c6668ccb1bce516c0058e711e62471c512921526d63ccaa2dd0d31bce3f1c7638ecf23c2268ca2d9040a2c331bca0f86291c6a) (ReplayFast.packedGroup 6 0x10247338ee12aa240e475c8e6f09922aa46968d151e0e3a0471a85a723ee01947e0906f13d24602737cd5109023b7c77e90d11e9e36246938e5523e631fca228e6f28d63d2ca928f04a9d735442408edf1f5e0ee482592e51dda35147a78f470d2a094c77e90d11dee36247688ccd19964df4a7592e5216153ae76d93931d7a3afc6d4954d29d647cc9678e432a723b1a8c0cdfd23013456264943ca06b4f8c9d98d26a7a743446a884811dbe3b1c8f95393999a332c9c953d7871237c46df90390ab2399c76a882b211642348438ca502264b3a858cd4526fa3ebc1c48d5109023b7c1dc904b1dda3d3c7a3869504a63bf48688d892af233346658ebd1d7e331475c903928ee27cc8e390b0a8ef37c4a3b9038a233301460190f6a5cb55e47d783b926e24b9287acccd19960db49bf53719e9e35442408edf26e23bf412986951e8e333466590f51d7a3afa87acd890ac23b2c0c3923524ae35fc6be81e31d024bdc87a4fe18c163a02909cccd1996484a9b8cf4f1dee3dec6c489a3030e35442408edf199a332ca978edb1d7a3afc3a49105198648d492b8d7f03c6553416e8e811d963d1c99686951e1a094c73890d123e651149b88d5109023b7c7a3869504a647cc6398c71071253ac80b90daa6e33d2c9be88e3294a272a740ccf31c5609fa68ece1124ad4b967d783b92a5a55e49728fc7077254b479f8e4d1a3a400c86882530d2a3d1c7408fc71c9a347480190d104a61a547a38ecb1e7e061c1dc952d1a4e39549b88be317c22f9478284d9246a495c6cb81e318de3f8473752e59dee4b948064d85877a2f8449f500d9d9e4fdc7658e2b19e64a7ca438c11201a3b3c9fb8ecb0bb2521c6668cbd19723c3400587f71f9646ec8348d851c5633cca438ccd199621ac62095310a520274804923525da35f46c0827e9b0b500479e953118fe282c7178e6f217e308468092cf016a391c8288ffb25fa352c9b788e3277611146c2500d98de368c6cb8f0f246a40340c09009123248c48168143223230fc808500f9f8e4f5c8074f819f8e3e04807934f27a63cfa7cacfc7201d4bb69769004a84b3e54a124c4f989e4012971cfc725c54c0e7ca93029827304c8024d4b9a96401280bcfc7202d51be81a946ea09f40d482753379f8e3e043548c211dee3cfc99b8d1503ee4d046d6814b24ed4dbe7e3936ea7973e549e54ee99f8e1dd4774934d23dd434e7e38d149a47348c802529fa53e434a8a1d043228532767e38c9ca1af3f1c86b517b9f8e45ea8fccf9523f13b4681a8ed0a1b33f1c86c4cf59f8e33d2873cfc721cd43ae7e390eaa1d33f1c87451819f8e4602653cfc72279436e7e390daa3f7410c8fd4d579f8e355a89acfc7226932a67e38f80a3fb410c8fe4ecf9d9e434aa71cfc71a3935467e38d50a5cb3bdca438187246a365c6378f0d00163f2c8028fc71dee521c0c392351afe333466591f11d8a5534a008c7f217e02d462788e325c938ae6938be317d24a92679cd2717ca2fac9524e819d96061c69384d9246a495c6cb8c6f1e1a002c8dd8e81254a4c4c5f48beb18fa061c26c92351afa495c65e8cb903c609fc2ea935f28024e546108a0aa6bf2f549af4e819d96349c72a8be317c22f947828e6f03c63f8613f8c7f2b1e50029b8cecb1a4e4a949898be917d6061c9b89005199a061c75e8ccb220a348c26c92351afa365c6378fe128ae5002661cd97246955e67e390351a4e55e477b8d89198638f47d783b91aa2120476f93e320963a047e38d272aae36244d18b31030e3bdc71e8d5109023b7c9f18cf3199a332c26c923524ae365c16e8c6f27ea230a679d52d1dfa094c9db86951f5639247a38d9724624df47658c071a9e4a92740ceed1da235149968f470d2a094c8688efd2a3247cc76394451db63d2c72488e326fa549474052b9a8561a529d9c2af06724a92740c2af2549546662095189d8f3f1c6a88481288a518495ac8e31e954fd675e900b987a3afaabcd0d3198638f47d783b927c6349c72a8f4f1d9e3514637952d1b2e521c91a818720124fdc48c809d1d9648c46038f052af2500439c81cf28e639f2661cfaf0772330c8058fc71f5e0ee471e8d5109023b7c8258ef727ea3bb46a28f4727064f5434a937d1db6094c77e85d528c1402e7a78d452a5a4a9c9b4d4871c7a4da46248c3f2016061c4d1925705ba230a805d0d3200a521c7678e3d199a17647a084b70e46352c7d485d52a5e402c3145369a1a64014a438ecf1c7a33349b48c53256a434c80294871d9e33343d186b12a0a352a95ad2b50b86352c2ea8ec7134602742ec90092a5e3ea2763c47b13954da68698fc71d9e3d8c514952f257a1c8c35881bea56b3ddc7a2818725f3367c97c53f59dee4a069ea93b6998740d47688cc31dee4f549db4cc39e9e54b481a90d3200a3b2c76793f7030e3b446668ccb19861e8c6a585d5189d3ebe8698f952086349c7d792811fb235149fa8ecb1d9e51c49fb8187256a2fe49b48d9d1d8d4fd68698fd91a8a3ebc69392012282367464b93f527aa33c29facef717f23d44767818729454a068698fc71a4e39b4820800b237a36d49409005030e39c4512800b23923bec8df91bb1f961fdc6938ccd19964fd474093b31f8e349c6ce92b919e63f1c7ca8d271b3a45049008ecb1afe399c6a884811e9e3bdc7a3869504a6))) (q (q (ReplayFast.packedGroup 6 0x538c7659003240243448a082530d2a3aa4a6c87bf0b324bf4a968ecf27ee3b2c6668ccb10424eec38e8ad1013a40249768e8122de1fec61e9284a9b33894a0095550fee2e547338d5320724dbc2be92cd2a5a50f4554863129b136167a88d850aee465ca4b52cd8ae61d9c80f92cd12624b3a7d7cfcf2b1235146378e251f5e351470f95791f423b2aabccd451f9e1364abc8ecf1c4a4a9ca3e8187246951f65fc8a2920120274a3e8e25278e525ca1790b4a8fb50041d187bf216a51f497e4fafaa5a03dc24785730b324bf4a008d271976333465c8ccb1f5e40cc6c495531dee55e44d18cf12abe158471a8deb1c7a3af48208d23001652b477d8ecb2102480464b876722813ebe6668d4b1d9e35a4a11d235030e402404e947caaf336240c39234a9b33d5c8a583ceab133f3cac49035209653647768fd91b2e38949f18d272af23f3cac4904b29b23bb47ec8d97254e38949f183a301ee5004a9684d9278e330c3db9422aaf33d446c48ef716623dec7139231180e4a945fe95790b323ebaabccef71ef63624a008c4127c13ebe85a952ca9b340d4712958726fa3d1c07b82890d2a536412955899f9e3b2c7688fd91d9e4fdc4d18d9728e23e8407b848f0b323d4497e940111a25622606cd27240230348a04fa1aa5a51c476794871f424fda85acccd19963d446c48187246a1d2485a4fcf9f9e3ebc6a28d972af24f8c693900d18fe4c8c90092a7206a30348a09005259e39dc0c390092846362404e87b71ea25634a968fb10e72073ca398e7c9cef39dc7d78d451f9e4c8c693900d200a4b3c6069201228240d463f95791976333465c8ccb1dee479c71a92e50ac2030c68d8edb1d7a13e46f88d231daa3dc46518fe4a3cf3f3c7d78d451b2e48d273bcfcf1f5e35146cb8bf8ab1b52644848fe52b1a13e2802cd27181a48048a09035254e35146cb93e317ea4a946039005199a332c97285611cee42d2802d235284728a48048919284648c285acebd1a45561e95394e32006434412986951e8d4c8e7e78faf1a8a38649918eca9f6b47e474c500d9f9e3ebc6a28e19280240347e78faf1a8a365c6d195791a4e32ec6668cb919963ed45ec95871d9648046068e6f2282004c8da8f111f46346c3b390b4a01b4b94a96900d26463b2a806c86b1882365c6939201181a45049e393951c7a36248065587a802333466594711d9e4fdcac390049f5f3f3c70c8d5109023b7c8258d271e9e362477b89a31ef6389c7ec8eed1da23ebc7a39201181a4df434a914104a643448f38d271f9e3f647688c0d2402450470c8faf26fa55e465d8cb918fe4c7471a92e51a3639dc4848d14a63b3d3c8258fcf1fb23bb47a3869504a6349c7688c0d2402450470c8faf26fa3bdc7bd8e272af23334665931d1d7a3afa8f3d1f32abe54647a590cd1df94c768688f4f1b12268c6a884811dbe31cc6388c3d118618a44bb8f4b288a54647978efd263a3ae47d18e770c4a479c8bd890e9fb33d3c77b8f7b1c4e36244d18b31030e365c918934320024e5c6958c3f15f6230a9a1cccd19964d0a5e5cbcb178e443a7f7cf4f1b12061c6cb90f520022cc405f9231004e07447f74cf598e631c410d8bad217a31f439c90da9f9f55e48258fcf1dda3b446a2932d1cde086c7e58e7119ea3f64736904099eb39c46f48e791e1a4db49678cf518fa36f467d92649cdf2eb485e8c7d1cdd345627c8fe5259e563676a958c9f9f3f3c6c481871a2a33346658fb517b23dd475e928118de3afc2b08c3d246a535c92b52819f6a31f4abc8c7318e24a0485e8739259e45ec76584091c894a067da8c7d2af232ec6398ccd18e232e466587ff0026086c8bd8f11236a39c40de92809f9f3454abc8cbb199a32e46658f4f1d9e31bc7e78ccb199a313c6658ccd1826061c92b89a31e9e4f8c94686c50e760fc4a0092fd05ba02d4aa888c2a51b332c6668c13030e48d46ce8e0b27c6361433181610aee098c6658ccd1826061c91a8d791afe495c60893e3048a45bc61e928d20224bdc3f893709f9f4fdc7658fb518fa4b3c39c81bd217a004c10d8f11236a39c4940cd1b1f464a047e74fb5aaf232ec6668cb919962eb47da80131e2246d468d858521694a063c090b4aaa3308473e4d159c164f8c9728d151c164f8c6c48ef7030e268c91a92571af23674aa88c411b12061c91a8d9d1afe268c77b8e0b27c63dec940886b26ce5534a528d8523424452aa8c24505ba3dec94095511b0a52942ea89ca9a2b3d3ca968c6f1a2a3b3c69385d527a64a7c9fb93691d9648048068c972281345668a818727a648d492b948d10d635e46c282452aa134567679579253e4fdc9b48ecb201a39b4820800b1f962eb485e8c7d1cdf1ce4967500d9e9e40329e9cccd1996313aaa8cc1127c6098c0b0916f220a30f4887937197fa4a4a940cd89030e48d46ce8d272aae3bdc6a884811dbe54b477e82530d2a3eac7a392811d9648049b89140a9d7330c77652e59aa2120476f904b199a332c9728ccd199613640a5937f1a894b96a968efd04a61a547a393431dd93ebe8258eed1da240d49965579aaf23ebc1dc8d5109023b7c82592e51dda3b446a292011e9e362477b8f4701f61a5412990d11dfa400ca7595511e9e3bdc7bd8d8901f6333466587211fda4e4c9e98fe326fd554676d8df1206a4cb478687f7172a) (ReplayFast.packedGroup 6 0x45e67938bbf24ad50f63129086a5c3533c64593e31a4e480498990cf25c24502a99cf4f1b1220cc7a48fcf299e322c9f18d272a6650f49be8f4f1b12061c70f8f491f9e533c6a88481199a332c909925d1986352499683d51bc63f6c0058b95237a354c7fe93bf1d723af47978ebeaa673b44a994f5ba99e322c9f18d2724024c4c86784af271d56267a78ef71ef6389ca8c5533a4024c4c8678bfd271e0b4c7d6958f1d0150f67a78d8901f6061c77b8f491f9e533c6a884811f5e1324768921319864cb40de8de91fb61fdc733943d2a5e54caa16d3e317f64d7ca1650219e9e36247a48fcf299e35442408ccd199606f46f48fdb00162e548de8d531ffa4efc75c8f2f1d7a3afa7a4cd271f9e533c6458d5109023b7c9f1904b197632f47a48fcf20424d0c7e790211e9e36240c3925d2b12349ca678c8b1aa2120476f8ccd19964bb47658f471a921a541ea82531dfa330c91a92571d7a4cb46c58d9d1c22078c75f8fdb220a002c5ca91bd20ae3ff4a1691fd126245e47ad4f499dda3b446a2920126263ebc7a790cf1e8e2ff49be8d891dee4e3c34a88330e3612bc1299141265a43448f993832a0e07149fa8efd1db22f6ca6ed4dd1e954fd62ca8de9145624247a493f4a85b2f8c5f2827ea5db4f8c693931317f62ff47a78d89030e3334665925703c63af47408ebf25ee43c2810d589299e322c9f18d27279254b49c790212b121364a965021a042322c9f18d2720663624a1c8833030e3b2c92b931310e62ff41ee8f26a043408476793c918e6333466593f72a962fbc0c392ed23e23e2c8828ec4a0433b2c989900b095e31ba805d3c9271e5004a678c8b27c6349c90092a726263ebc5fe871b1ea245048058e2512ae4bf45ed87b11052465c7e39020a01739947388a25001641a48dd8f53280232f465c8f3d0a4643a425b85712822542497e8e2d07920d6c5ed8d5700e20a7c8ed8e50ab13533cac4900b1e9e3b3c9e4938f285a402c7a793c9271e3b3ca6793e3199a3ebc2db8a4d1d964cb4aa993f7037a39946f48187172a102482b8d53236e35a492e8d49126234743b388ff16a23d6c6e58d43214e18bc8be925aa85b3d446b48c8b27c6349ca168a2b19164f8c6939007030e4fdc765920126261c6c8a089091bd239947a48e711eee28948415007837a412c7608d2724ba401c0de8c8b1a4e4e6c6a48f6d1bbe55548fe8b9512124f4a803cecb24024a9ca718f6d200645048688de91cca094c5ca869520ae354c803542d98de12bc9898ecb27ee061c661517d9a1645f2805d03320161a5412990d12006538c9a1903320161a5412990d12006538ca679589285a4df477b8d89030e5364819900b0d2a094c868900329c6533cac4942d26fa3bdc64593e31a4e38b49728edb0ece4eec6ce8d84a77736240c39234a9b35364a67925d1f5e3b2c6a483d519164f8c6f293bb299e49747d78ecb1a920f5464593e318e63a2442782af01364a5c729955329924b329ddd1fb271e16dc5268e532aa64f5496654d99db6367c91a52cda44a50fe5ca93d3a0ae354c68e4fafa99e322c9f18d2724024c4c8678fae9a3b24c468e5553a99e322c9f18d271b0b47f48a18faf909e4e3a972cef71ef6362420c8ccd1996367c7f6909d1d7a36a475f542da0661a5412990d12006538c6c481871dee4d0ca16857f1db6367c91a542da0661a5412990d12006538c5158ef719163f6472993832842541c291859527eb562c874500bab12533c64593e31a4e4e447a38ecb262612bc8058d271e8e3b2c90093e319164c4c38d9141109e2ff46c4818720963b040de8de91cca002c5ca8efb20ae354c9fa8d89030e412c7608cbb197228ac48490071c6a41da9fad37d280a4fd46c488331dee38d4a16876701863b6a9fad25d1d5224c468e8d8908323bdc70f8e2d11fe1d9c6ad902f1db6372c6cf8dab214e38e4831500b98de4d0c9f18c8b1a4e3d1c765931317fa308c6c48187182233346659257048a3af4805910e9a3b3474845542d997632e483b8e250ba250b2ac4cd27299e555c6458d5109023b7c9f1904b1d8250048f98f4f04a6362434a818727223d1c76592012626213c38d84af26fa45047d58de91cca06f45ca90571aa64d0c803c90924ba3aa449890071a3b372c68e8d429f9f3544240904b1f9e3894ac48f4f1b123bdc4d18f7b27ea4b9407b848f26fa5294a1393d91ab2094c7a5869510423d1c4e593431dd94b969fa95891e9e3bdc7bd8d8913463f3c7128d510902333466592e51f5e56246668ccb187a3af475f4faf8a5218a48158821294a392c75e937d1a563afc1448c551e963c74aa68d58a7eb56247a78ef71ef636244d18fcf1c4a333466583a30b324df497294a527ea18a2ac4d5891f9e38946938d4518de3ebc6bf8d8b1afa367c6c88d9d1b0a3624aa994052006434412986951e8e3b2c900914127a60e8c3df859925fa54b4972818724ae268c6668ccb1042078c29494ed13963af47408c1d1a4638f487893fd2082103c3fb943f26dd4f4e6938d451f5e36747e795891afe362c6be8d9f1b223614a02900321a2094c34a8f471d9648048a0904b1d823aa46c48ef718de3894aaa8b951aa64f4c9668edaa7a750046208d4525ca4e526c2cd6918de382c9f18d851c4a4f4a6c2cd851d9e38948258ec11a4e176494f93f71f52)) (q (ReplayFast.packedGroup 6 0x54547275037a99e50fc6a884811dbe33cc7658d27286e3d3c7a3869504a635a477e87991dee3d2476d8be517d647e474c8c7d21a23dec65e8cb923e651142cc947f1e9640dc5ce8e531cf6389c82894610e764df26f1cbad2727398468d4d69a99e33cc7658d27286e3d1c34a825321a235442408edf1ad2349c6798ecb286e3d3c77b8f491db64e4c76793f7199a332ca028ebd1d7d35a68f9944517f33d2c879c8212a9550166d4954ca043349c6798ecb286e1754a304f499aa2120476f8cf31d96349ca1b8f470d2a094ca678c131dfa53e47a44c13a87e37bc6798ecb1a4e50dc7a3869504a61e644ee857f1eb24df42cc93d89e9350fc6f78cf31d96349ca1b8f470d2a094c8688d5109023b7c8f994451e962084aa58efd0f3227749d1554b9a4e33cc76594371d9e4fdc4d18ccd1996238ca76937ea88b1efca22543797d62f94a1b954b1f6950d695f8f4729c650d27e7cc6f0d3e47f26a2d36f23e23cbc762543fa87e3d3c6a28fcf27924e3c7a48c41038e332c6668c13204220cca0290f317f2495c793804129754086a028ccb287e3d3c6a28ccd182640847e78d692a5a3b3ca67904b1d82176494f93f71f52538c76590031f5e3d6c97090d11ea231bc6f8876704a61e8c34a8bf91b223aa435d8de2a80b3d247e7943f1e9e4f249c781c71882332c6a28ccd1826304476790f3299e322c6938187030240249fb809d00e23b2c2949313184640442ab8f26a0434084514916f287e3f3c7679021030e4fdc765900900e206046668f4f1a8a50149e4938f21e63d246228da9250a10a474081c71f594086666943f1e9e3514a028d9f246950161b68c9aa87f35a47e794cf20963b048198d891dee061ca1f94051f9e40849be8fa1299e3ebc765932d1e9250fc7688bbf26ea554c7868b951aa2120476f8d691e8e1a5412992e51df950166a2952d280a50e48018ecb21a23d6c970825318de1a5491a8d9f1b223aa435d8de91db64f543b38de39bc62e549105375a99e322c9f18c7326ea3a22972cd89030e3bdc92e8d490d76378c716876725ca3b6a5dfcd89134638f462086c50c514086a1f8d8913463d247e790211c7a2efc9c88c41286540868108ef71ef650fc6c489a31e923f3ca678d510902412c7cb9021287e36247a48d510902333466592ed1e8e1a5412990d11fb211d475c8f2f1d7a3afa7ecd2ed1e8e50fc6c481871dee49746a48fd91bbe37947298fef1db53f669768fd9265a50fc6c4818724ba352416593d325da3d1c34a825321a24084a1f8d8913463d247e78d5109023f64996922100164ddc7128b6327593e5e7768ed11e8e48047ad92e10d2a433c9968253271e37a48688c41038e40ac2948e4b1c6e20842b88f971e96002c5b19536a867071c31453d3a5da3d1c810943f1b12061c7e794cf121249746a483d51bc62e547328fd91ca5378e6f193d2a5db50fc7e794cf19163b2c97654878b2a423484385710a4643a2a16cc8b28594086a1f8d691a4e3f3caab8d5109023b7c77e8f1d04a61a547a38ecb1eb64b848108faaa87f35a46a884811dbe50fca438d8921e635a47a48d271f9e533caab8c8b27c6412c6668ccb2866434412986951e8e3b2c77693131f5e3d6c9708e8117f63eac69690f1186a356ca1990d104a61a547a3904b26863bb26add40526de356c8bc8ef7270638d477b9477276d45e675e8d22a87f3bf4a9682530d2a3d1ca1f5433a0663f3c80194e3286650fc7a38bbf26fa3ebc9a18ed0a86740cc80194e3290e38d477b8d891e923f3c6a88481209650cc8bc90332006538c7e795332066400ca718e351b12061c77b8fcf299e37a487a90332006538ca438e351dee36247a48d51090224249a18ed11d02547476d94771f0d43d69be8faf1d963b4487a8edb0ece41045ca8d531dc241bc6ed8f75211624c46a455339ca63d6c9a18ed0a2f33d1c7658eed1f5e3a0487a937d1db634b44849178a8673f3c97093431da12efe77b8fcf2706394c7ad8fd91da150fe82593431dd945e6a3b8eb8a6eb026c52693749f43533c64593e318e63a242db82af26e9521e6c4883321e63d247e7948721e63d247e78fa122f24d0c9e45179838e4e3aa43ced12402433c9c781c71f5950b6a8393f4a1e73d247e794cf19164f8c6398e8917a22ff49bad1fb252d3e8677b8fa11d964d0c9ba4fa19b1220cc7e79201219e3eb49c74d699e923f3ca678c8b1a4e35a49e4938f17a20b4c7d08ecb262643cc6c488331f5a50b2879d3e31f9e533c6458d271f423b2c9898bfb1ad235149e4938f1e922f448798f491ad235147e793c9271e533c6458d271f423b2c989948722f217647d78f51254e538c80190d104a61a547ad8c6f25c20b4c5e8943f201201c47d6543f9d9e521c6f4904b1d8254bcab88fa91d523aac7328389287d43ce7408e570c1645bc879517985a62f44419818722f250b27d0cd691a8a3f3c9e4938f1e920b4c5e88e1f299e3e84aa58bef1d9e51c46be93f7290e4d7c419818724ae09fc5df8f269ad335a47a394331e9e36240c388331e923f3ca678c8b1a4e54cc9708ed1242634747e78f4f1b1254cc9708ed12426061c7b691429a3b4e3c5e882d31e4e48d492b8d9d177e50b48fe4d699e9e36240c388331e923f3ca678c8b27c6412c6938ecb1dda48049899213219e2ff4a16938f05a6) (ReplayFast.packedGroup 6 0x540c904880917b23104a1f8ef71ef636249f18c731d12304c9f08f5b038e3b2c94b947123f654745678edb27b2450aa41d2b927c252ce6378fab29f2094a95ccd5109023b7c0e3886b25724e42609d43f1dee31bc996951d1d963b6c97093d993ba52de5a1951ea8173104a1f8ef71ef6349caab8d891aa2120476f8e2527c231bc7d5932d2a3a54641298ecb1db63bf46f780f713ba15fca0592e0a9c3354424092fd1e96546478e5503991631f4a674ca19f5648367658c0ca9f335442408edf29f12fe6a1f8def19de2fe4a1f8d272aae35442408edf1ea64cf47d18c8b241a1ce485e8799127650ac7658c0d1f5653e41294bf980ae16540038bf91942483c40d8e012a052fe6a1f8def1a4e31cc63890c9210e15c41c494cf18fa4b3c8bd93cb1d961024959933d265953e6a7c8efca85735442408edf1e8e4cb434a958928553e8e6398c71299e31f464e55199f4654625e4d43f1bde35442408edf0afe3bf41298fa71f553246a158faaa86f32ec65e94369f47310477b8f7b1b12268ca6f902b1f46392c62a8d2a9f473334665954d26fd537e6668ccb29bd50de5028e2299e7310465d8cbd2abe046c97e8e3708f6388c5028e4aa84f509c9be4f499e9235442408cf31d96349ca1b8f470d2a094c8688fa31e9632445e48fa126fa05745fc8cbb197a1afc8628d5109023b7c6798ecb1a4e50dc7a78f470d2a094c1688f1129c22f946938f49191647ec648938f27c62f2434f91fd19e63b2ca1b8fa126fa52dc9ec54e19dfa21a473d8c9117923e849be8be51e92322c8fd938f27b22fe477b8f7b197a32e4713958907ba538479e8c3f0a46393aa5bd43f1686505a5e4cd51090233cc7658d27286e3d3c7a3869504a643447d18f4b17f22f947a48c8b23f632449c78ef7287e32ec65e932d1bce2f243e1937d0d7e06f40ae9383296e48825e4cbe51e92322c8fd8c91271e33cc7658ecf27ee20cc5e48bc71e4d3e8e5f28f49191647ec648938f016e3e8aab3cd712acd3e8e6798ecb17ca3d2464591fb19224e3c76793f710662f245e38f26a7b333cc7658f470d2a094c6a884811dbe47cc5f28f49191647ec648938f038e3d246798ecb17ca322c8fd8c91271e3b3c9fb883317922f1c7934bf999e63b2c7678c9117ca3d246458e2523f64e3c9fb883317922f1c7934c919a4e33cc76594371aa2120476f8f470d2a094c6488efd29f22fe2648cc9119e63b2c69394371e8e1a5412980f70b324f649be4c91a87e33cc7658d27286e3d3c7a3869504a6434477b8f7b1d9e4fdc4d18d5109023b7c6488fa31dfa1e646098edb29663d2ca418e4b1a56369c6518cf31d96349ca1b8f4f1dee3deca418e4b1a5632446a884811dbe3d1c34a82531f463bf460987d11db5328e6518e2d1e92322c6798ecb1a4e3d1c34a825321a2400c76793f708322f94a1f8d510902242423a85c523fa3ae48fb8da11ed2409471a88891eb237846a44ca3a6fa328c7ac8e35104243caa41cd51090233cc7658d27286e3d3c7a3869504a64344a598f4b1dee324476f8fa31dfa304c76d943f0f3238b47a48c8b20063b3c9fb841917ca520c6798ecb1a4e50dc7a78ef71ef63b3c9fb8419134650fc7f68ca31eb238d47e68c6321e5520e9be890908ea17148fe8eb923ee36848808dab0ebe394c0e89024a1e71cec4e54ca39e92322c6938be5287e379c6f6944323f952ce6798ecb1a4e50dc7a78ef7192235442408edf1e8e1a541298fa31dfa304c76d943f0f3238b47a490d120063dec76793f7083232ec65e8cb915d642f43ff80131cea3c448628d1b02ba2c241bd8e3526fa392c8fb8fed29653e8e6798ecb1a4e50dca7c8bf999e63b2c69394371e8e1a5412990d11aa2120476f91f3288a2fe2648d43f1e92322c6798ecb1a4e3d1c34a825321a22f946a884811dbe32ec65e8c9123fa24ec7d18c7f25ae2eb477e87ff002639d46a9901f194a328c86290f31e953e8ea1f8be51a4e3d246458c9123fa24ec6798ecb286e3d1c34a82531aa2120476f91f30e7242f40098f111f4653e477e4c91a87e33cc7658d27286e3d3c7a3869504a63bdc6a884811dbe32446938cf31d9650dc7a78f470d2a094c77b8d5109023b7c63f92d71dfa520c71e8ec727aa4e0c76d902126f93b1e71e8cf31d96349ca1b8f4f1e8e1a5412990d11dee510c9be95191c923b1c76d548399e63b2c6939437287e3d24a418c7f1e92002c7e58739217d520ea639443202e4df2648d1f329f2324477e8edb0f32520a7a4cd5109023b7c6798ecb1a4e50dc7a3869504a6533c5f28beb23f23a6463e8f491ad24b5c77e954b2a3235a481b8f49299e2f946938beb23f23a6463e8cf31d9650dc7a78ef71ef638f4a528e2726fa5524996554b9aa2120476f8cf31d96349ca1b8f470d2a094ca678be517d647e474c8c7d1e9235a496b8efd206e4344a228f4b1042552a6b4d037299e33cc7658d27286e3d1c34a82531c4a3bca81bcf49299e2f946938beb23f23a6463e8cf31d9650dc7a3869504a635442408edf23e653e49ec8efd26fa03dc96bd2d7287d3d266938cf31d9650dc7a78f470d2a094c77b8f491db6324481b94cf287e35442408edf19e63b2c69394371e9e3d1c34a82531ad23bf43cc8ef71e923b6c5f28beb23f23a6463e90d11d9e4fdc2cc947f173a39ec7fd94411d72)))) (q (q (q (ReplayFast.packedGroup 6 0x4f7c77b92b91db652cc8fb9427287e3dec65d8cbd1c4a279c362886b175e4bf4a968c6f016a1e646cd90bd272e532c3ff53dfa7be4c4c9528c07180631bca429141192e31f4a968aff280a3af46914c7da87e379c63e87991f8a10fc317955b1fb5300e6c48b311c4e4f866cd9230a57352cc8fb942728e23b2c77b92b92a5a21ac8fb94271dee50fca388ecb29664ae4a96920118823dec6c489a320664f8c69393e117ea4a946028c0321ee3bdc7bd8d891346389c81a93810c5143de63794851fca45040058c9728b241a49c0941b1d0214a481592fd1c6e0b7472580b5207643dc47e94f8a7c350fc6f794b323ee509ca388ecb18823c4c77b8f7b1b124f8c69392cf26262ff45ff93e118de39e400587f71e62399c832952d13ba5342a7cc5a71aad3f967f2943ea57350fc6f789dd0f324fec90b87671e6230340058c6f1fcb4f54a6350658a1231042599201284e349c6668ccb20ca07dc9b790392282325c75e8d22a96747dca1394711d964f246208f131dee3dec6c48509287e4f8c69394cf27624e3c7ad92e11916002c3fb8b9517a2071c6378ded1b764c4c73391b71dc232dc5ff84b327be3b6c9ea8eef207227749b78aa92a594f7e6208d8913464f7c6958e4b08f61b3c08d51f798823bdc7bd8d89134647dca598fe5257253e47988efb2a3a50fc6c489a31aa2120465d8cb91bde27742bf921720ee2d0c7128b6325c214a4765882128623d1aa8ecedb2a3a539467954f9a57252cc789943f1dee002c9d8951d1db62774a7c53b1a8e23b2ca7052b99fca52cc8fb8c41287e36244d18ef701ee4b5c3cc94bf0afe2eb476d87ff2a3a39d4a3895311d9614a4606907d18dd3f96a5991f71e2650fc6c489a31dee32ec65c8e351fca38d4a5991f71e2650fc77b8f7b1b12268c6e28d51090232ec65c8ccb1e623bec95c951d1db637bc724857f28ca485c9d890770d922d0c7128b6325c23b2c7a3869504a6434485c94cf191650fc77b951d1db637bc6208f7b1b12268c6778dfd1c9641bc23d80070236541c7138c12a1733d2c85c955f2396389c65b932ca5733bec7988e35296647dca1f8ef71ef636244d194711d9633cc71383e918de3b6c6f3857f242e4ec45a192e09fcb002ca7c8edb2a3a0fa4a38955f1d964bf45b194e1016a1e647f28d1aa9c3533c7ad92e11cca31baa7cc8070d021e5ca1f8def1c9215fc9fd906f0f3237f470094cf21ce322c2b8920f211d33ce9e490691f96557c97e8b6319e64bc40e3938ea96747dc789943f1dee52cc65b8de72706531c00587f7172a46dc77094f92a5a538471a8aff1dde3b6aa70d4f92a5a21aca1f8ef729664e0ca63800b20d232dc8fb8c411e263dec6c489a31b8a332c294902b1c6e208472594e119de281485c903b07c6472aa7cd43f1dee52cc9c194c71ce228945ca8ee1236e002c8e290691f961fdc6f38cb723ee31047898d8913465474a7c8edb04a61a547a38ecb1dde38d495c8f1323ee52cc65b943f1bce3bdc9c194c700161fdc5ca91b71dc2547476d8eef1c6a41a47e58c411ef636244d18d51090254646a884811c4a279c43592f129fd5466a8c852920563c7471b88211c963d2c1449436a5734ae485b852927b22084a704eef9e6250fc6e28ccb242a4d643649137217233bc6fe90711dde41ba85bd1311cce50fc6e294cf25c242dc645815d0d7e0e2481c903b211e1f2caba920ea7b34bc4a6792e102ba4f62a59d43f1dee3dec69395571b12268c5988d51090252cc713955f20c23104a8e8d9b2a5a48c44358aff2815418676d8def1c924184a1595891d963c747ad8c0d1aaa3d2a830cef71c9250fc6f7947125fa3b2c7ad8c0d1aab382c14480b512760e246aa9061259d502e0e78528a3ef310477b8f7b1b12268c5ec91f71c7a39249c1955f1db6502ca41951d28e231bc97e8ecb27c2303443590cd2a5947dea818bd9188250fc77b8f7b1b12268c65d8c7318e232e48fb950318823c4ca1f8d8913463bdc7988dbb28ea03dc1448e2501e25384aaf88210a5238d41f492171bde3b6aa3acf132a0636ec8348fcb17b23104a1f8ef71ef6349caab8d891346142481993e328ea3c4ca818dbb1f9650fc77b8f7b1a4e555ca8e8edb17f2392c23d91c90b2a3e8ca838739217a1e6449d94f92856094c65051c99dee3dec7e58bf91c9631247278dfd1df632cca1f8d272aae36ec8e4943b1bfa349caab83890afe00dca7c927304a6541ca158ca0a877421c9d8943b29f2001c8e982532a0e33d4a158fab12764832a1dd43f1bde31046c489a31aa2120476f8037276241bc71a852913ce21ac77e8f1d04a63d2c34a815d1e8e50ea8e4cdbb287e37bc8e49069237e3f2c6558d272aae32ec6668cbd211a0e242bf894729f2094c34a8f471d96303473792cf1f56289c0de94c7218a54f45ca921f235e1ab416b922aa8eb51c4a7195311d96400c737931321a21e6449d8bff04a63c74606886b20ca3eac679852926de379ca6383e91c6a2e5476d8ee1103651d28fbd0d700161a04a63940b29061ce48fb8799217a1ffc0098e751e22346c71a89dd1db65474a988ca318dd47dea058c411dee3dec69395571b12354424094b327c2279c435952d1e3a5474a158f4b1db63b2c0ae93d91819328e71388c2a7b30e24846548397b2310477b8f7b1a4e555c6c494831e26) (ReplayFast.packedGroup 6 0x312423d8e4f139633b42918dfd1c4a550c9f753919dee47dc81992b32722533ca1f8cbd1972379c0de93831fb6541c3fb8b9505e216540da8d531b6e50b4a9e8571194a43a467685231e7a4a0c4f18ddb211536dea1f8de7299e06f47ed800b237a3cc40da859505e21fdc6668ccb270e36dca0a92a92562485c659862f1eba48ac2b88feb21d15056a1f8de7299e06f47ed8b95235e002c8de8f310fee32dc6e28ccd199636dc95492b1242e18bc3648f5d239633b4653857128294e46a678d272aae50fc6a884811dbe4f8c65d8cbd1f564cb472982531d964e44868931325c22fec5fe94211c7a392476d94611c4a02dc1ee8f4b1dfa1afc0ae8b43218a3c54a0b5421a1a247dca1f8d5109023b7ca1090331dee3dec6c489a31066354424094df07ba3eb4a808ed91d0253948788edb081e4f5c75c54219dfa28ac4848b432842505c291838f1df6329c340958a97934df47d78fa126ea529476595531e8e4cb46f68e650d2a002c3fb825323763cc48348e67226243445e491b7207236fc76d951128c2329c712873b28223d2a8dbd37d199a332c8db8e252aa146de868943f1aa2120476f8cbb197a32e479e923d19de392c23d89cb0e7617547a58efd0d7e431c4e994649b7735648f982530d2a3d1c9c88ecb26263ebc7ad92e117fa4df47d58e65196e4e0c00587f7172a39c48348dbb236e3b8451295271aa2120465d8cbd1c4a02dca6e5527aa4e47148348fcb287e4b846f68d5109023b7c8f982530d2a4e446ac8eef13ba47d485b8bdb2095549e76d94e528c1412e9ec8f4a979350fc6a884811dbe38d4a6f951f29532d0c77e5517aa2e230aa9ed43f1bce06f47ed800b1e623334665950907123d7490b9215046218bca9e522ba87e379c7ed8b95235e50529c3d43f1bce533c0de8fdb172a46bc0058f31197a32e4a328a2b270e0b5c3178f3d0b8a00dc915953ca82b54f4a84894724554ace81991f7287e349c77b8d5109023b7c9f18c7318e24acc81991f7287e3bdc7bd8d272aae36244d18e131aa2120476f94151ab247cc12986951e8e3b2ca54937d179240cc8fb8d5109023b7ca0a91f304a652a49be86951ab21ce4a1f8ef71ef6349caab8d8913462cc48258ec11bda24eca93943f127637b439c8d8913463bdc7098d5109023b7c6668ccb1cf24e0c00587f7172a39c4ab48f31238e44c46a98a2523ea461c9df8d471eba483c65383890ae2423aa93cfab1c4e549ca1f893b1bda35442408fcb1e6242f48c38e25051238d49e08f4aaa4f2534173932f1d520f5416b89312a4d2f266068fab1bce39e49c1800b0fee39c48349131144a3a148fa94df1a8e2f247278ca729ca30fc2b88edb28e24324846881b241d2f2681991f71aa2120476f91f304a652a49be8d590e7250fc6c489a31dee384c65d8cbd29be351c7278c3f0c52230c71289771c6e2f22959d2cf21b2436c89a8ecb1cfe39c45ce8f470d2a094c8f98c7f29024f2ca1292b326fa4cb49c194c6a8e3389414493a89d0b50fc07b91009793431c7a554a98d2a3d1c7659033287e3bdc7bd8d272aae36244d18ccd19965294a4a90351bda24ec7d58e79001639c47988cf5230e389471a95518c5230f49bf54158e7240cca1f8c7f282a1ce48198ef71ef6554471e94a529ca4df476d8389202d5546a1f8ded18fe24ec85d80131cfe461c71a8b9d1cf640cc8fb8ef71ef636244d18ccd197a32e4665955108f63af47258ebf1a5630f46d6911b0c5238bca5455519396230c7129550a82b50545e4903323ee1ce46c48ef7199a32f465c8ccb07463a14abf8e7d1c9e2e746108e7b1e7a38bc88d8dad1d7a3afaa0ad37d289652546f38e791d96002c7a38fcb0d2a42fc1298e251de55256a4a8d26a897349c9f19443228247f490082af28952f2681991f7288a1ce4a1f8ef71ef6349caab8d89134635442408cbd197238f4a528e2729ca4df476d83a31d0a405cabf8def1cfa1ffc10d8c21265239c499e8fab04a62f2486894df1e962084a0a5033a3ee50fc77b8f7b1b122cc4819904b1d8251c4a7194011d96400c86882530d2a48446378e271eb6303463f93b1287e51c4765921118de3d6c606893b23ee500463f90351dee3dec713940f1f8e4052a07cdbd281e341c3178f6aa7634b3c39c940d05ae4cbc7545211a8e23b2c8fb9401242251c476591f7280240cca7193c91b1220cc77b943f27c6349c9d8943f1bce51c4765920123ee50046938c7f25a250fc6f3903329c6400c86882530d2a51c4765920123ee3bdc7bd8d890832412c7608d27290a450464b8fe52802503c63f943f197a32e47e591bb25e2414497e8baf28353f960058fe52aaa531c7d38edb1d5238f47258aff284d4b46967873925a239e40058fcb1e6242fcabf94810f7e450497e8c9728354ec6a6793b1271e4b8464592d10fee4c4c7338c2317f62ff47d68e811ade4e7c8789345081e30fc9b795111c9d4846a969211287e379ca388ecb037a3f6c0058fcb20fa4b843cc957aa423533c63e92cea0fb412c760903329c6400c86882530d2a50fc6f381bd1fb6002c798946505ae3aa483e8ef71ef6362420c89a316864844a8f936f1c6a277476d8d951b56539483a8629161e30f461f8f54a84f12d45878fcca3ef3bdc7bd8d89287e4f8c6938ccd199647dca1394711d964804a5992b91db6)) (q (ReplayFast.packedGroup 6 0x3d3ca0086c51882268c07d852918c22084a98952d091e4bf26a0cc6f055e068c46891fd0c52557c6f6893b1c6a54a497e952d091e3d626a2c62927fa40e46a25325a87e379c8fb8d891e9e31cc6388e352a52547ca968f3127f6002c1c287671cca4db4a6393251a8147de6c48f4f1d9e50fc64594cf23ee50046208de32a061b149da8ecb27ee03ec4d1862911a231bca428c7d28da3184a9655039bc636247a791f72802310464594cf17ea3b3c6938e5527c63d44a818e25292e0a2407b89a30e3a2b4404e92fd2a5a4fdc8b39149229a20847658f05180a302469b8a3d22de3a040fb8bd5252212cc6d68db12491540e6c48f511bc63d3c8fb9401188250fc64594cf2a0647443cc952d10d6538c4d18529104254c4a2992fca9c736247a791f72802322ca67943f1ea247443cc952d10d624ec6f18c412a063b3c69385d9253e4fdca718ecb240230348a08c6f1dae5304a6694c7038a002ca988fcb0a524bc404e92fd23b656047f08f9ea76b322ca67943f292a40d4a428c6ea3a3378c6c48f4f23ee5004620943f1916533ca818ecf199a332c5d68cf50ffe2e740098f171ce247448b88e751aa64ed4a988c6f1f7a378c64594cf2a0636247a78ecf297e4b5c6068e2d08ea15fc765944326dd3ef6a96886b0a52268c9fb8ecb181a547c7de92c31eb9510ea1a93f71b3636ac09684192139378ea1f8c8b299e540c6c48f4f197632e471a95292a5a1e646f18d891e9e47dc64594cf2a5254b463e8c6f287e1e6471a94011d9e510c81a88d128da3b2c6f693f71eb2268c247955f25f9378e7a880f71bc547dea1f8c8b299e540c6c48f4f1976333465c91f71a9632fc64594cf2a0632ec65e8e250d8a1cecaac92fc997f32fc71a95292a5a16643cc939328fd32fe6c48f4f197e4dbc66691f71a963b3c77c8d891e9e32fc9b78ccd23ee352c4d18d111916533c7a78ccd288631f4a968cc523e23b12688cd1128d93be62ec93f71d96525481a8dbd18de3be471784ab1c8e111461f8daf22a62b44688cc8b299e3d3ca1f8ccd290a31bc4688629187a326aa36cc8b1a4e52548a08ecb28da47e277cd43f1bce540c6f98dc518e649a49338ef91ce23444a638fdb19ee0b2ca7b4cbf999a36248fb8d4b2a063d3c7678cbf19722b2c6e09361213231bc2ac903511a23b4c84d8ecb1c5a363470093f7286a10646cd909ca3ef322ca6795031b123d3c767943f197e32f465c88bd074647dc7fd87992a5a54a48198c8b299e50fc6c48f4f1ff61e64a9691f7117a3b3c6668dc126de35b417890512a065304a78505198de303476593f7198a47c47624d6d9b123d3c6e0936f1ada322ca67943f1ff61e64a96952923ee0e8ca818ecf1a4e32f465c9051288221ac5548d1118a649f47659201254e4504a85894b079e457c7b1914b2ad940ce9329099237615648289441188221ac6888ef918de303476593f724fa268c9b786291da604b440d9434a4fb322c69393f728da03ec8fc950b22813fee8fb8c8b299e0e8c45e943f2a0636247a78ecf199a32f465c8bad173a004c10d8e7b1ff649f473f8e7120a251049b78dd1242e344471a8fa718de303476593f71e5e47c476251f7917a50fc64594cf2a0636f493e893b173a3f526a8c93b1aa150969f18d27284a4f2a6a8c1bd18fe1ce4a695361aa0650fc5658dc121323be42ac93611a214ed6a1f8de71916533c6f993b5298d3626a1f8ef71ef636244d18dc51aa2120476f8cbd23ee40cc9598df31916540ca67937d2566322ca67950323ee50fc69395571b122cc465e8cb91ab24acc64594cf2a0637cc81991f7287e3bdc7bd8d272aae36244d18dc51aa2120476f8cbd19725394a2283a3117a3d2c828882105e2221c7578e6b299a426485f8bad1ba218bc1f18799242a32d471a8c21118614a471388e3192153969598c8b299e47dca1f8d272aae3bdc6a884811dbe47cc12986951e8e3b2ca728edb1bde3924a5c8ef729ca3b6c7248d27256647dc6a884811dbe47cc12986951e8e3b2c64594cf2a0637cc819943f2aae36244d18b31199a332c7e58f3129023d0c7d58c7d299a47d42ca94df27b235442408e2511c6412a9ecd3d928e230f49bf53d99f9650fc6e28d5109024f6485f8f4b07c620848e58c210a5152e64a6800b298e3eac606893b297135668688d5904a60e8c34a90511e8e0bc47658eaf1cd65334a408f431f554df69be94a51806094c86891f3288a3d2c410873b1fbe046c7798e4f184212ac73e83e326e5300e64594cf1a4e555ca1f86951e8e3b2ca4a9035290a3eaaa72d3e31a4e4acc5fa91f71aa2120476f91f304a61a547a38ecb254a301c64594cf2a0640cca1f8ef71ef6555ca728c0328c23eac712938318fa531c8fa800b11c63f2c9788f4aa56740cc8fb8ef71ef6349caab8d89106635442408edf27c64acca678dbb2566533c81991f7287e3bdc7bd8d89134635442408bc92566533c81991f7287e3bdc7bd8d8913462cc46a884811dbe4e447138f5b265e3b2c7a38d490d2a378416b825321a2550c77b8f7b1c4e40cc6c489a3199a332c6cd8c03272e073c6958c3f2a2d550e76d8e492a8650fc6a884811dbe38d4a6f92151dfa3abc515857f290d550eaa18ef71c920f546c489a31aa212046958571027e30fc46186291c6e20847128f6f1e9629a4a0855439c96) (ReplayFast.packedGroup 6 0x3d46a4a92f51e8e3bb2a4acbe11e8e3bb47204e8d98ee37b43178e8d1012105c798894d292a3a2463b8c85226552568178c831b7a45ea7b0cf612a573a24a9551f7972a3b848374f4f8d924852a00cd9b03a240b28fed14117c62fa48fe8c8b23f14d666f093589c5313c47144e899d123c4ca004d898fa23ea2744ce89280236247a791f7292a3d449e48ecf27c6349c65d8cbd25fa3a24a1f8d89292a3d448fb8f4f27923b3c9f18d27104232e4a67938f25c23b2c9fb939b1066268ca94952d18de50046c494951ea23d3c74493c9104232e49c78ecf25c23b2c9fb8833134654a4a968a2b299e31c400591bb1df651bc9c34c6f98de1a7c75991fd025a37b44848b43139638d49fd52fda5fa255c9e594cf271e4b840ae86bf1d9643149fb939b038a41a441989a31d5e3d4c3408c7118de1a7c8fe8d412a0238f4096908d071250d2a94c8211b1254a45ed8c1d0a514b866c48f4f299e5004a4a8f5125c253847ad800b081239c47a98c6f1e62471c5128d41265215c425b93f52a794ca699485c327ea402ca964cb99d1250046c494951ea247dc7a78ecf27c6349c65e8cb9074631cc6108ced25ae3b2c95392cf26261ce4a4c957f17fe54b43ff8b9d043654a49948e7b1ce231c42948c531e7a31bc4d1871d15a218947878f6328324dba638d43f1bce06f47ed52d79b1252547a89401074631fc7a78ecf27ee268c294811b2a520fa4a9694350afe4b5a639cc7f18e631c465e8cb9141639f4178873919393a26a1f94011b1252547a88f4f27923b3c65d8c73197a32e47448e25219a52fc8668e2528023624a4a8f5123ee3d3c9e493e31a4e32ec65e93cb299e4e3c0ae86bf07ba4314a9681c510d20b447a98e7b1e225384a378ecb270e4e6c7e754bfa5fa02dc47192972a5a31fc3cc94bf25ae2eb471684750afe2e74009821b26de39ec7888e711e7a346c5748e35298e31bc60694431d954f2ea1f8d27197632f465c80b518fe4bc43ff8b9d0026086c73a8e7b1cfe39c486390c51e7a274c0ae823b1f864f2a866ce25287e50046c494951ea247dc7a793c91a4e32ec6398cbd1d12071c43589e7252e54b497e80b518fe43343cc929925ae1ffc10d8e751ce243140ae813527974f2ca638e8ea8033624a4a8f5123ee3d3c9e4943f197631cc6388cbd1d1250046668e25038e21ac4f392972a5a4bf405a8799217a1ffc73a90c502ba45ea666cd891e9e500462094951ea247dc9e48ecf1a4e31cc6668e8928720d9c410847b25fa47c47628d7128be3d249f18c2317fa2ffc8cc839108e63982a2fd3131d964fdca2f8bd917a24a5c14494532a61517e284945f2ace3694a5854399b123d3ca008c4123ee52547a893c927c6349c6398ccd1d1250e476592cf26262ff45ff91f11d8a3e0c6c48f4f23ee38ac9f18d2728723b2c9898bfd2802310470592e129c2002c7988d4129aa14a27c1d297293254b4a7681f71f062b42a4cd43f0f3252626a0cf4f287e38d4a948d412a3d50e66c48f4f28023104a1f94951ea24f2476793f70a12268c294811b1c6a54a41f4952d286a37bc2bf93fb0f32533c9c78bd1287138ae6938be317d238ac74c91f917de3b2aa4cd4991d0a30346375439a8be50e2a6ace0b299e2fdc7a493e313461c7456886a323d24a7c8b29149233a43eca6a8bff1cc33c2c159549981ee52647308e6e9d6750fc693939b286a47f46f78eb2a92b36247a793c91d9e4f8ca4a94cf1f5e4e3c76583d327ee1424a12943f1b123d3ca4a8fa118de4dd4aa98e33264a36246669039187a47c476250399b123d3ca4a8fa118de4dd4aa994cf1cca1fdc733800b20d23b3c7d78ecb27ee268c9f193c9271e0f4c65d8ccd197a14a43148e3710424ff497e91f120721afc8638ec526de1744662952ca84b50046208bd128be50e2759d43f13ba3aca992d529264a35065a1952ca92b50fc71991f71b123d3c76793e31a4e52548fb8d891e9e3b3ca1f93f713463504a128d411d9e4fdca1f8d891e9e24ec7ac944b1b123d3c7ac952d0baa35049d18ecf27ee268ca1f91f718e631c441089cb1c7a234463794c71aa2561aa25d2fd0f7e4a64a258f4f2a5a50fc49d8c7f199a332c5d68b9d0026399c8da8f5d20724dbc66291f11d89512e0098e7f2a3d5096a12944b220250fc6f38c7f1e9e33342ea87391cf2002c7e590bf0f7e4bf441094ed19354406a9685992201525676592a7259e4c4ca4a903517fe37b449d8c6f18c250049928739037a39e462086c529a6002c3fb8b951ce232cc7989069238a471c6a98cf5230e3f0c4e9921d2262399c6c48f4f28024f8c8fb8d2726262ffc5fe92cf1d9e33346658e1f1ff23d7481d903920ca32945848fff203e3e247bb878125054876a96848f243a25244ee92fd26de407c9fe83b30c52355c8f48a75137a413e1a9903e98c33544a1f55879ce2436a7accd891a824e8ca1f893b1bda31fc76793f708323d3c2cc8f5925ae3edc4ee8e2d14264ff4a1a936f1b5642746cd8c6f087e4d8a9d1d43f127637b47a78e352a524e8ca964d419d9e4fdc4d1943f23ee36247a793e31a4e500462086c51a8236247a794010d8a310476793f71346561ca1f8e33199a318449d904f1cce4c946a24c61a87e379c76793f723ee36247a78d27284a4e6c73c91fd00163cc48348c611c6a54a49f3921698c3))) (q (q (ReplayFast.packedGroup 6 0x20ac84352eba5d654aa80bc6d523e2343c2408edf1e7e268c71a90170daa47c46778f7b1c963cfc4d18c411c6a40ac3eb86d523e2161471a8e25038e1b149ae8c5119de3cfc4d18e4d1c6a32a478f8e4b1d7a565436a8c451ec21b3c7e9535d890247c479f8ebd2a563a248098ebf23de3cbcaab8f3b21a23ae44e1935caa8b3a2477250afa7a2404a9aed0870b2a3d4c98050179d12310429481c723da404a687cebd1c9a32a2ab9cc93191a3b3676693d0a22b3a2479d95571cc5543e6298f771d9d53ae883893b29d544a6776949523fe32546498e5525914b1695292c71a5e3c14635cc9519264b22781d2a523664b1c7815107830e3b3c787952b1d12061c2ec8f3f1d9e441c804891928023ea40998c531eee4a7c7ca84811dbe3b9434a8f4718d6311c04e902d246e362c6cc92c51d1254ac88381332012246491b902d1b32362c0c38f3f1d9e314c7bb85d928023ea46fe929f1f2a120476f8ee50d2a3d1c6358c47013a468c5f08bf70672302429391ef057611ec8948e392a1e38d44618c3d22294b1696282af095e47bc15d95731c6a11ec4618c41187a3afc5b98d351dda525474a91ff1a1e3cec72a838923e6405c80955739d1254ac0c38f3f1d9e441c6298f77188e4b1415791ef057612bc6fe929f1f2a120476f8ee50d2a3d1c765920118d62ecc64a8c932ae645049ae8bb0aae73a246498c95071241bc6d9880697672fd4a4a93d1260a404c1c48d4d230d543e765920120e2201c798950f18b23a647a8918720253166744933aaa1f3b2c9009141258e34ca883c187253e28a47b1910718b6315c7679009123206046d1950f1d1254ac8048919030e3cfc94f8a291ec6441c62b932f18b631646358bb31f2a120476f8ee50d2a3d1cab98ecf1e823b2c9008c47013a468c5f08bf713c24ef4745852723de42bc74483471dca1a541c48c191c6a18a471291f1222a2a0493d8f512ade2624aa291f31e7542be8a092c71a65543e9628bff180248dca878d7b215d306660c90132ac64b1c97a55639e8e3b047768ea9230e04fc79888071f8130667448f471d96395498991ff1d823aa409f8fc12676201a883c187253e28a47b18ecf201224648f29107258a27849d98f0f187e447a883c187253e28a47b19107030e3b3c60c8f0f2ac5441e0c38ecf201224648d18f0f187e441ca875561aac247faab1d0091232061c94f8a291ec64ecc8d18c3f22454ece6bf8c55246130660c38bfb253e28a47b191a31b461edc1eb8455250e30646d691149833468c60c8180aae7061c94f8a291ec63b3c80489190bb2468c0c08da329263ea49978d9b1b4e55cc9439231180e4b145fd8bff1833455c60c9122a58b3a240c38f3f253e3e542408edf1dca1a547a38ecb1dee28a45ee8bf2a20f35fc8914c17a3664b1c98350fb9be237bc89f8eed23fd2ecea9581871e7e4a7c5148f63188e2ecc87d8dad23fa3afa87dc187253e28a47b190fb1ac236648048919030228a46d1940329124a1c62b9157182e441a87dce89030e3bdc79f929f1f2a120476f90091232479482990fa97673a240c38ef71e7e4a7c7ca84811dbe47944e38acf21f743ec9628bb297bb2fa45ee4c6b830e3b3c804891918d6365ca874c6b830e3b3c635818727662ffc8d191151d9e17648f28cef1c8e310c6d68f0f223d31ae7a08187234644546cb8ecf2012027448c8f0f187a15849188c6b11854ece9d981871dee4a7c5d98d971d9e402448c8a2917e6301c7879230a7673a24a9581871e7e4a7c7ca84811dbe3b9434a8f471d96365c6238ecf27663a2472a81871e7e468c88a91f1253e3e542408edf1dca1a547a38ecb2402365c76791e5145a402448c85d92ac62f8478293550c224ebc629905b1eee2b3c8a0909529263ea49188da906da319c83a53af9d12061c79f8e55253e3e542408edf1dca1a547a38ecb2ac62f847828c95192636cc8d1911524023b3c8f28a291e823d8c6218dad275e2ffc567911f22825424a4953af830e365c76790091232543a9d9d1ef27664eba84ac2bb1bfa37c41c49192a3fb3cfc66491f0aac7402448c92a52ac6061c6cb8ecf201224646038f0f24613bde7448f3f253e3e542408edf2b463fca8d9cc95192646ca5eed2a517654d4e623935323e1539e6778f411d9d317662e8f62a787403c9dccc4b189a4ee295fc36d1b3e48d2990cc27184a40fa7b0cf6126423b6c95f8f94aa830c9caa050d3aa56332475f90d31c9a311a6e8cfc120de153c6e893c29f6b2f9c5f68fb49c673dd475450299c3240a2ab6cc4b2ad941661659058aa8b38ccaa2531f98964c7aa28cda903ee51428c3cded230d3e2e8268f8a97e32fc4a73528797ba4a1a93fcc8724fd2f7e63d8bde9c4331ec71051f19ec23bdc8f84c479dee1aa2a27caf3289d4c466769310981f0ce460755939b8e564a89ecfc7227951fe63f947ea9231ceca485379819a4de28f1c36d23c54d8e1dc9362a1bb311c86e518b93b6462aa55c44529554f6e25793daa5df30fc977529ba53647f45d9520b9fe6482a963cff3258d4efe3228fc0aa133a241a383891be215c46458c93192a33bc4a6832313e61e5c34088072a124234847920f1b7e4efc700908b20de0ecc1e68c89212a33546fd918904954f469e88e549a8732146438d42ab2b32a4aca90d2a79332a43548e4f1ded) (ReplayFast.packedGroup 6 0x4fce79f8f2d23e13a0e05b88f5232253d469e51919d1253d49ee84811dbe3b9434a8f471ec63b2c4149191277a4b145e78e82a89f54aca7a93dd09023b7c5da91f31e7e3d8c7c88efd21a2311c77b929f1c4a17445158f4b23de23d48ce86a30ee234fc7b9944f0f61467674494f527ba120476f8ee50d2a3d1c765919d234a417c9de8bcf2589480e6758e07240544964fc92fea4f746a493d515d8ac24bfa6b3ce8927ba120476f8ee50d2a3d1c7659201260a45046354cc3a20e330c2b092fe9f733a245da93dd09023b7c7c88efd23e63b9434a8f471d9648048678c1f26b23ee46478c8d17ea322c9638d67176244cc962924702f624645ce8ec122ba475c8928ea9252e53d49f98b43267e45026b3ce891d9e3c3c9638e5523fe3b049ee84811dbe3b9434a8f471d962fd496289e1191e32348998809265e48c47548d9726b244a27dcce8927ba120476f8bb523e63d8c7c88efd183e4d6477286951e8e3b2c7dc8c9519262fdc635935521aa4b1472a8b9d23fe4494760937b1d52363c22a932f073a164c744952b1fd22f3ca7a8bb527ba120476f8f911dfa368c8f98f3f1dca1a547a38ecb196648048678c471d9e3bdc2ec90a311d619647c58d6f1ace357c80891031872316c75f8ef11c8d3ee67448bb527ba120476f8f911dfa307c77286951e8e3b2c9e88fb914de4ce47568ded0f324c14809869f2a563a249ee84811dbe2ed47b18f3f1dca1a547c88efd183e4d649238ec11d524cbc48c91d7073a3fa48f4817b22ba3d1c7658c471d9e17646648a6f26723afc7568def1bda1e647d4930526f64cfc9628bcf214630f44fc85df11853ee679f91f0a7e7307c79f8ead14de47c2778ce031de137ee7448dfaa48f47fc9838e55258d53d674493dd09023b7c77286951e8e3b2c293914d895e4b12892c5990f3231fc771862f1d5946267448cd527ba120476f8ee50d2a3d1c7659013215e55cc6479188983f3cfc607c1d723e13e4674493dd09023b7c77286951e8e3b2c7c88c0f26f6307c9628527224a0e747f483dd274d44962938f632779307e74493dd09023b7c77286951e8e3b2c6598f91181e4dec2578c1f224a45345ad8cc6a24b3a249ee84811dbe3b9434a8f91181e4dec2578f471d9632cc60f8bcf2402433c77b8f8b0cb2428c7b18e82a29b359c2578bcf1d9e453489294f522a23a0c62b939d248d49ae3228f769d072d6c3d88da3253e48e491b926b1d05307e744839d1fd2164c5e793dd09023b7c77286951e8e3b2c90090cf1dee53d485186591f153d8e7878ecea6f73a249ee84811dbe3b9434a8f471d9648048679013215e55cc693cc95252e2ec2607ce892a563e449ee84811dbe2ed48f98f3f1dca1a547a38c471d9e17647878cbb181e47bc1d18d2719763b3c7878e0b1b460e748f4937b1ec630fc461836725fe35c46d68d17183e1fec9494f639d9e3c3c65d839d23d205ec94f8f6308f6230c61e92fe9a4f349c97f8c3f27e63cfc7678f0f1b4635c46d691f11f722ffc5fe9153223e307c56895209f733a2499793dd09023b7c5da91f318fe3b9434a8f471d96480496292f513c23ee476092311fa63aa46c58d9729d61f1c7db91289a4f391ca738ced0a4640b4a008d8b1b2e3ea489491f105762a04a9f880926714dee7678f0f19760e748f4817b253e4dec7b1847b118630f497f537b873a47a42c98ecf1e1e368c61f88c306ce4bfc6b88dad183e30048a953f39d123b3c7878da327ba120476f8ee50d2a3d1c76585d924724ef491b8d7f1af64b140a181cf0266539c7238c3f11862b448a98c012021303e7448cbb1d9e3c3c9ee84811dbe3b9434a8f471d964a7c2ea8cbd0e3a2b4435191e9234a0d4c60793e3258a0abc06f93f2981f3a248d28ecf1e1e4f742408edf1dca1a547a38ecb253e303c9628d4f055e35fc6be9237204604cc60e937aa7c70ce49de543fa13a4bf66d492fe976b3a2480e8e9f29164b227c8ce8927ba120476f8ee50d2a3d1c7658bf5258a323c5d88c8d2402433c7678f0f1f223a2465d8ecf1e1e4f742408edf176a47cc64090d1191e32348dc801325fa0e74a1f8e892a5638949ee84811dbe3cfc5da91f321a23b9434a8f471d962fd49628c8f1762323490090cf188e3bdc0bd839d22ca459c7f48f7327c64a5c1d187bf1a4e47baa1fd1e9197a238c9788f4aa5fb3a249ee84811dbe2ed48f98c811dca1a547a38ecb17ea4b144f08c8f191a44cc40491b90026480491890531b2e3f4ca4091289f234a5c2938f9107ba4f8a65ec629187a4bfa65dc14b25fd349ea488f4aa7c73a249ee84811dbe3b9434a8f471d962fd496281550a4e34f26fdcc8f191a462266ace89192a324c8c44c67a20e330aacad3af2b294d4e9a9952aa75f54ac7269352a5ff54ac79f91fd188e3afa9eecf3f253e3e52934cc81117a4f7493451299dda47fc72a9129258e4bd294dd201228244fc94d91b325fd3f4e6999535a2824b1a659cbe317d24b12773ce891dce32546498db29dcf3a2476893331ea23e547738694a6bb20ac7449354a02f3a2471e8e3519de1b542c287d723e23dec7258c5f0bc2258c80b92eb26ba37ac82091cd00154d7674491f11a1e120476f8f3f134631047c68ec11fce14a48688e2513ce3d2c9ae8335260e057484691cd0d014d769ae8cb3210e54d4978535daa7e)) (q (ReplayFast.packedGroup 6 0x310c84e8c5d20c54db69b695551e1a3ddc7a08ea91c7a1ac423d8fa9161e365489292ff1e1330f46d488c319ca41d29d4ce211e793ce63e8901b213a33968ef809cab270a5c6fc4dcba38646ec13288110de6388267fce891bd22e546a98dd9190632148458c870fee44c40058f31196e3ee49ee84811dbe2ed48f98ee50d2a3d1c67f8e892a562ed49ee84811dbe37646418b951aa637a4642902f211623fc77e8c8720ae002c8de8f3f1cca491c7608fb923e643447728695188e384c7fe8dcb0fee44c40058fcb1bd232dc6e395a72b2644e41f18e03217e0e0491e4dcb9d7e1d246e587491bae54ac61e9009030238bc9ee84811e7e311c76785d9250a265475c87190c4a391c8f784452241372e7ba92571d563aa47088d4299ff44a46e2913919fe125c91e83891fba3d3ead38cd31e9d375e9ee84811d9e17646d48db11f5205bc75c4dd99d1254ac00591bf23761fdc79f8e65248e3b046f48cb727ba120476f8bb523e6434477286951e8e311c7678db318f231ec63b95a723e23afc6ec8dd71b9636fc89b90fd1d7230846768ea91b623ddc2e581eb0d5a29bc6738ce52252457492e818120124a1404e89951dfa3ce471793a89bb33a24a958f3f188e4f742408edf176a47cc65b800b1b6631e4ad38ebf23e231dc8df8e65248e3b048688ee50d2a3d1c76785d91bb233bc2e581eb1c8e1ab46d68c4314de339c67287c722523aa47848e2f1e723bf43a48f750302454c94289951d72189422291ee9e1354ac74487f724fe3cfc9ee84811dbe3b9434a8e65248e3b047548c47176a47cc65b800b1b6631e4ad38ebf188636b463d91bb1bd23c247448c431b5a002c6d98c7b23761fdc9ee84811dbe2ed48f990d11d9e17643a48f7503024024942809d1c36265479e82651d72389465891391c02406c7d44f099dfa38cc0c09009013a45749d44dd99d1254ac79f8c4727ba120476f8bb523e632dc0058db318f2569c75f91f118ee31ec8dd87f71cca491c7608de91dca1a547a38ecf253e3ddc7a08ced226e37146ec8dc9225243f47548d911e123a24a958f3f27ba120476f8ee50d2a491c7608ea91b222ed48f98ced188e3afc8f88b951dc2354c8688ecf0bb21c642918cfb1d7247bc6d88cb5172a46bc6a9800b238246ec8f98e2d23464ab492f51a3a05e23fc7ba8efd1bf2468c3a48995141611f47128f9e996b41e48c98cb52a563cfc6238ebf1b6247c476785d911fe464c7d492bf13aa367c1b692dc996b3ea47ba8efd11e2275496e4f098cca09949418e251476170c77e8cbb187a11ec8f78f0924693ce674485d91d9e33bc72385cb18ee31ec00590691ea639949238ec11f724f742408edf176a47cc8688ee50d2a3bdc9b1937b1c6628a40c0916522ce454c7b98e3d21de38c479c90c726563d2a9d4d3dd09023b7c8f990d1250a386c79e8e250ba24ea287ecb9520ae002c8df82cb0f8e43f469452dd94f24794516909c9ccb3a249aa87f71cc93ee67448cc327ba120476f8bb523e63b3c6478c8d258e4cec64091b923da002c7dc8e8925ba4f742408edf1dca1a547a38cb52252322c9238ec119864b1c8f68bb523e6434476592011dee3d7c8a052ddaa563a249ee84811dbe3b9434a8f47196a44a466192c723da322c9238ec1191e32348dc80132676002c4a686d71d962fd49628bb523e632048688cb32402433c77b929f1dfa4b747448c8f191a40643ac933b001646e46408ecf1f7236d296ed2dd2516450494c90bb2b3e5554ad08f4b1c123e2c7548a29147a2e140f7916ca5bb322c6f48dbd2aaa4b727dccdbd26da499c2558f76996b3a249ee84811dbe330c96391ed191e323499d800b21aa2ed48f98c811be63b3c6e28de71fb63e9c2ee8f7719da32d2661ce8927ba120476f8ee50d2a3d1c66191291f7220247b18c8f191a44ca7b1ce892a564f742408edf176a47cc79f8ee50d2a3d1c66191291f723d8c798868110124d547c88efd21a23b2c6598c471efa1e645a1937b260a53d4a2791911d063664a448f4b0b2624648eb93191c5a45cc744952b1c5a52240bd8f3f27ba120476f8ee50d2a3d1c7659201219e311c77b89e1178205549d38f8b03de4d6c7b28d651c6215ac75c91ef0c4a42128b9d2c51ac22f3c8b98d1322a23c8c71780d123de11ac84253199d1253d49ee84811dbe3b9434a8f471d9632cc90090cf1dee4c647fb8d631ac23e2c0f792c49efb3a249ee84811dbe2ed477286951e8e330c8948fb91d5e3d8c27c8f31129a20249aa8f911dfa43447658ecf0bb23df474493dd09023b7c5da91f31dca1a547a38cc322523ee473f80131f2251fc77e4f7da6f653d47be8e8929ea4f742408edf176a47cc77286951e8e330c8948fb91d5e3d8c27c8f911dfa307c8688ecf0bb252241ce891923d23fa48eb8d3f20fe3a249ee84811dbe2ed48f98ee50d2a3d1c66191291f723abc7b194f529120e747f490d11f223bf48f48d3f1232477c8eb8d9920f654ac27c8c1f27ba120476f91f321a23cfc62383271a36480c8f88ebf13ee36a47a588212a563cfc6239125213a230c7168c3d1f0a3afa83dceb9068a359498c507f9f5241fc60f93dd1e7e359498c8e2d12c241ec791855f23e141fe75c83270cde41fa7bed3051bda3df475c944f1d063d2c9f98e2d0ece3ea46cd8dab247224648ef91252139) (ReplayFast.packedGroup 6 0x51c48f78ecf19fe3ddc2ec8e471e723ee49b68d6727ba120476f8bb523e6379c84592071f5236845b7809f213a477c6214f73a25248ec8048c42a28b0604417923b2252379c84592071f5236848a2554f9f1a47b4760911198d64c1a8fece892a563cfc623947123de17647678cff1c8e3ddc9ee84811dbe2ed48f990d11dca1a547a391fd2252379c61f8445240e444438e8ad12a9e3a24a958f390bb23cfc7678cff1c8e311ca3891ef27ba120476f8bb523e63b9434a8f4723fa44a46f38c4323ae3bdc8b28f7322ce111461f8fb926da359c66190d11d9632cc94f91531c5e037c962931317ee52448ca8f4b18fe1efc05a92291d7e3a2408b8f3f27ba120476f8ee50d2a3d1c7659201219e3bdc94891f114de4e6477e8ad30ff651547c5554faa9e454a888d52b1d12176479f8ecf19fe391c623947123de4f742408edf176a47cc77286951e8e47f48948445187e3ce47dc90d10c5217543e1873b1dfa4dec7a591f10f3231fc05a8a6f1cd1481ea958cb71e7e311c76785d91b1a369c6d68fa91d7e3ff4675917b267948a667580891c0e481c9144c43a5fe35c462151fdaa563cfc623947123de17647678cff1c8e3ce47dc936d1ace304491d8181201247f46218ebea28b2dbc04f909c988736b46219285013a45146d284450c52230c8a985d506ce241c8888bbb249951c67448f3f1d9e33fc7bb85cb0bb2391c79c8fb926da359c9ee84811dbe2ed48f990d11dca1a547a384b728e24e94a388f3f1d9e33fc7bb85cb1bce3e4c0058f31267247c29d2d129274a48ec63f83a32012489404e800b172a3f2c8de8ee1175a4bc46da8f4b104230fc46191f10fa23ea42bf93bea8e351c47448ecf19fe17647238f391f724db46b393dd09023b7c5da8ee50d2a3d1c80491df247644a48458c1f1f523bf46d08da7096a1f4484e5471813a3a247678cff1eee172c2ec8e471e723ee49b68d6719864f742408edf176a47cc8688ee50d2a3d1c765929f28e23cfc7678cff1eee12dc2e585d91c8e3ce49b693dd09023b7c5da91f321a2384c9d28c7f074648940058fcb237a2eb49788db51e96208461f91f111861b546c45471a252379c8458c1f1f263ea477e800b0fee3f2c9aa93d1232a30fca3887d118fe18a497892b499ff33fc744952b1e7e4f742408edf1dca1a547a38fb926da359c79c90d7225248ec8f28a2d1b3a539c6238ecf0bb237ac7d4943f1d12374c6e793dd09023b7c5da91f326da3b9434a8f4721ae44a49d28c7f19da32dc1d185c30a4649c47e591cb07c642faa1fd1ef013e29e4a1f4cff9d1254ac79f93dd09023b7c77286951e8e3ee49b68d671e72435c894923b201202745148d9d176a47cc67694e7188e3b3c94f85d923fa3afc67f87f708f630f482388c3285e1b3c8f78feb1f5133fea958e891e7e311c8fe8ebf27ba120476f936d1dca1a547a390d722523ce47dc8d671b3a539c23d9047208143862f088c299cb027c53c8da9213948ee6ce9234a08f54ac61e8f3f188e3b3c2ec8e3d0b861ac446191ef1f5202746d4809f208d45ee6e3917aa74b3a247dc8d6719864f742408edf176a47cc77286951e8e3b2c6599201219e3bdc94f937b25162fdc96293a524763e2a86bcbb51e723ee49b68d671e7e435c8f8952b1bce3cfca738c4719924ce475f847b187a4f742408edf1d9e176484581d71f523bf46d08da90d9e12d4672909ca1af3a246f38dc527ba120476f8bb523e633b47dc936d1ace32dc6618ee50d2a3d1c765929f10123cc49aa800b27a2465463f913718f2177486b92271906321c67b90e099cb33944614f399d124f742408edf1e7e3b9434a8f4723e23ce48ae91289e733a2471a8fb926da359c66193dd09023b7c5da91f31dca1a547a38ecb1d9e4a7c2ec8de7267229bc4048f31197644949aa800b1dfa3ea49e88ffd232a489c29993989ffb3b3c39186b11eed4cd66758dff2669422e79f902f950247c28bdc7f71d4a32be6418c872271376675790e4a6db3a2473292471d824f742408edf1dca1a5476785d926da54ac7448f3f1cca491c7608de9196e3ee45da90d127ba120476f8ee50d2a311c76785d900161fdc5ca84091e6246f46a98dd918ea32bc973917b26f6320c6428c87227240bc8458d8d1c5a23fc77e8ffd23fa47c475f8a6f267238d4ab28cdb1f52416461e83dd1d52365479c8e4729ce38148158eb915a226549424dd99d122e546a9800b237a1fdc73292471d8237a465b93dd09023b7c5da91f31dca1a547a38dd919063214643902f211623fc67f8dd72a563a2467f8bb527ba120476f8dd919062e546a98de9190a40bc84588ff1dfa38b4643800b23823cc47e587f71e7e39949238ec1196e3ee48f98ee50d2a311c76785d91b8a520489c937b1b1a372c7988cb71e9d372e8f88ebf14de4ce471a956519b63ea482c83dd1d523654ac98dcb19da3ce47234dd7a2523ff46eb8dc719d644e466b8dca9baf54ac9ee84811dbe23fc77e8e2d001647046f491f321a23cfc6238ecf253e176475f87491bae37e4744952b27ba120476f8efd1e7e311c75f874923e2002c8e08fcb0fee32dc8f990d11dca1a547678cad196244e4ac99423238646ec1cf80b52751508e85f90fd1c4a0e8c3df8ea923de3d2c6c894229bf3372c70d8df902de3ea4a978d9f145206048f29285145a))))) (q (q (q (ReplayFast.packedGroup 6 0xe2494d4fb9a3fe39546354bb3868e15c42578acf17ea38649ee84811dbe3b9434a8f471d9648045d98ec11d2a3cec7dc8389126242949bd4fb99f72450477e90130afe03dc9ae908c976747fc72a8c6aa14b33549aa8595036e4294846839f203d42963d090a49c8312bc5678bf517c23b3c2ec8d9b1b2e3ea472085d91d9e366c7d48d971b1612bc56793dd09023b7c77286951e8e3b2c66194e71bfa0aec620955f1e1211ec461811b1c6a38945d995831d823a5479d90d11dfa3d2c827815d20de3ad48464e419eee302c8ff8e411caa31aa605c34727ba120476f8ee50d2a3d1c7658ec11dda3aa4845813f1816201c7988d39215e461c9824c0ba7ba120476f8ee50d2a3d1c7658fc107124a6a69ccc93192a36cc4034eb5a3a62892ac1d1ff1caa31aa86ececf1986176491c923721ba04cca738e46a7d3330c94f8b13055e4fa2784cecf198621ac65d8f0f1979395e6618e5725fd305e6f79338a3af37ac99e536da6da330c620924115a24bfc813cc45204d51c69ee84811dbe3e348f694709f73387c9ee84811dbe3b9489f8e9b23fe3ee47d552fd9c0a270c9415029a7ba120476f8ee50d2a37a46ef95609e733cfca738cc327ba120476f8ee50d2a3d1c6238ecf0bb2310423d8f39205247f47d486cf118602748ef8fd723de4bf470f94e70bb23b3c8fe8fa91fae330c620847b0d9e230c04e91df23ba2b4438e91d7182e3c2497f51d79e724f742408edf1dca1a547a3912929ce3bdc6618c4108f6176476791fd1f521b3c461871d27ba120476f8ee50d2a3d1c7658bdd253e2fcc5738fd72052307c8eb8b0f2b06379c6f08eb4ab072fdc79f8c4723de4f742408edf1dca1a5458791f1248e3b047c68ea92946175cac19040a5fb4bf489493dd09023b7c8ab8d3919863104a73847b0d9e230c56893dd09023b7c6058efd176934e67c68ec11a71302ea518cc31e7e4f742408c470a6a3ae470289c3204e3afc67492830fee531a813cda9215307dc94252fd8d9e4bf28abd0d12229305e6118c1719861d7c97f8da9250a42748ab8b991ac242a275acfab1d69475e70f94e70d9e330c62088c3013a477c8ee91d723d23f3483a9027224e36ac2528c0b1812430c8544fd79986310479f94e708f6176476791fd1f521b3c461809d23be2b4438e8f391bea4f742408edf1dca1a547a38ecb1dee4a7c7eb8cc30d8a539c2ec8ecf23fa3ea43678c4108f6230c04e91df182e47a41a98ad10e3a308c5898c6522ae36a497f4fd797ba2fcc57387131fae2c3c3af928725fe47c46d4928519ca427470d81f7173238b488a929b1dfa44a48688ded1686307c7918eb90abe38146df9081231a13e2632d02717f6319474b4c179ae24bfa8fed4e71986310481493dd09023b7c8fe8ffd1f1a47b47608c16a3fb3ce4a738cc3188240a46b38dfd27ba120476f8ee50d2a3d1c7659201219e3bdc8fe8f3929ce330c62090292a9e37f4a7391451bde4864837904f21a244528a2d3dd09023b7c77286951e8e44a28feccff211647f483790711c5a233c8a291151966434477e8f8b1e4621ac2d3902b232e394297ad2c725e9321e77b929f022e321a8a2cdfd211647f48378e2d29ce330c62093dd09023b7c5da8efd10d6182c815809d23b63e7a8fec0071ea64f742408edf1a723b04a638f8c99ff4f742408edf1dca1a547a391289acf4f742408edf1bd637bc7c68d34990f026c5f952199bde4f742408edf100e001c7988f531a723b047c6936b087e489a827ccc318824f742408f3f188e38b42bf866f0f4e47bc75c8f230bc21b1496a857d021e47a4827554f9e7e553aa95cdf11bfa41bc0038f531e1940a60999028a5cf3a249734e699d1239a28cace892329568e74495a2a67f3a2499f54f39d1253caacbd5972a5547b674491ec9f1b3a247c6528b9d124a2aab2ce892ac9522e744948a9a0b3a2468254ef9d1253ba9aace8926a94d2e744934aa6773a2499d4eb79d6e54aa8dcce8923712ee67448bb8a3df47bca954ee59d123b92871ce8921c53e6e7448f9aa2773a2489d51cd9d124732667ce89199d435674490d49d7f3afca954db39d1236ca822ce89208944ce74491329e773a2479d4fe79d123f9a8c6cdc5231a321c90c4f39aa56176479f8ecf29ce3ce47d4847b198631046238d670a521b148f782bb2a563a2479f8c4719863104a73847b1ace14a436291ef1d9e230c787886b0bb23ce47d493dd09023b7c5da8efd0afe405c67f8f8d23da51c67608c6b248d33fe6fe8deb20de001c7a990409acf02748049234aa6b54d46b34f3988f6330c62086cf118602748049234a4ff33b49415225837a4892a51d4a31d9d44e693f9138aa9f1b548f84f8f9d9e3c3c6cd912524623e3c461502593aa40927dcce8927ba120476f8ee50d2a3d1c7768fb92a9d465e8cb806aaac3558489f522f99da1c2c9175157a2ae41d45879286a6db23c497f4fb99d124f742408edf1dca1a547a38ec11dda3a547dc8efd1e754bf697e909caa9f441c6cb92349f731d2497f4cc39d124f742408edf19863ee4aa78e892a563ee49ee84811dbe2ed48f98f3f1dca1a547a38c471d9e17649b68d671e7233fc7bb8e4728e247bc8fe91451d1254ac79f8c4728e247bc2ec8ecf19fe391c79c8fb926da359c9ee84811dbe3b9434a8f471ee654ac8fe8f3f188e) (q (ReplayFast.packedGroup 6 0x2c3c6cf91f11d5244a42eb94da982b32ec92b509797f651c49ee84811dbe3b9434a8f471d9e176471a915d224a44a47d48ffd2432425a8add15b15ce2fdc5fd8bdd27ba120476f8ee50d2a3d1c7659201219e330c77b8c1517aa14ac88a8f8b28e2491c1ba8ec1045a078c5e18bc5170a44a46ae8ea9190e21fc954929b1e0e52a29ceccc30d8a45248a38c4117f62f749ee84811dbe3b9434a8f471d9648048678ef7253e4e748ac92d508f61c748ad916725fe408c6439365182a2f5c5ea9155222a3e2c94d8bf715ce3014a389247045a3b0478981e3178a2e1489493791d524aa47858b43255607dc77e536597ba4a7c77b902326ca330c3628c41273a456496a871d190e4bfc2ec8ecf1c8e2fec9ee84811dbe3b9434a8f471d964fa479c8d7f1b164a1470d81f71732445494d947121a23bf475c8e05142636fc9bd92ff19864fa462085d91d9e4e747238f391afe4a145cc93dd090244548688eb903ee3b7c77e8bfb28e23b9434a8f471d961b1494f915925aa1c745ee9023190e4a6c8f48353013a47748b3847b2292451c77b8ae71f921c4c8938af11f5242b47fe868d1d264de478582b2a6f745545fa937b077241e40db83d11cce39c48498cfb1e194fa666186c518824bfc8a48c351e2612ca811d2ff19861b14620929f273a456496a91e906a61a8c2ec8ecf1c8e45248a38bdd1dee3a5c38988bb22aa3c2c5eb85b9204630d46be8f38a73b330c62091531b5a4bfa604d54f21163bf469a8f3b1d293f267e48c09207d3c268378d03212d2fee7678cc3253e2fec784939d27d20e748d291e918821b1496a862922b24bfc619948ea7d33b3c784939d17f62f7477b929f27c64fa48aa4f099e7e311c8f78ecf1e1e3c22a9ad3dd09023b7c77286951e8e44a485e95349c53445486893dd09023b7c77286951e8e3b2c6618e2d0712206c94d8eb91aca38a2a49cef717ba4f742408edf1dca1a547a38ecb2402433c7c58df11bde4a6c98a912897bb4f742408edf1dca1a547a38ecb17c62f72784cbfb27ba120476f8ee50d2a3d1c7658ecf19863bdc94f85d918823c2435191e9234a524c88393dd09023b7c77286951e8e397ca149128a9273ea4a49940113c245646d3911f0dd22f748aa4e5f9e121a8c8d28cc318822fec6d18e5f1ade2f5480894a1038e53d4a4a919ca943330c5ea8bb521a2422c9ee84811dbe528477e860b217a54d46b191a69cbf2ed4868908b1c82330c6208bfb27ba120476f8ee50d2a3d1c7658ecf0bb2397ca508efd197646245da93dd09023b7c5fd8cc3188243448458e5f29423bf465d8e131e121a8c8d2932f1dca1a547a38ecb1d9e31447bb957d1d9e31447bb8bb521a24f742408edf1dca1a547a38ecb1966422c7098e41265e2fec9008cc31dee4a7c37484f122aa3ae4829881b18323f4aabed1531afe4eccabe8e1713c23c0c5fa8acf1f72302c98351899c8e47f46cc9189253552563269236aa6b4f742408edf1dca1a547a38ecb240254d285ed08b1c8246269358807000e3cc48c391889e13330c6208bfb27ba120476f8ee50d2a3d1c76785d91e1242f47848cc318824f742408edf1dca1a547a38ecf0bb25254a87813308f63e3c461811b1f5238d48ae81c71bfa53cc89454959986525421492fea92b2fec94f91591e1252542ec8f3f1d9e44947d48e4122ba38d494f91591e82330c62093dd09023b7c77286951e8e4bfc8f88c330c8a454c27891291bde4ce4798880720e23f04700857f263542f688a90d11dfa397c85e9129251e330c6208bfb253e449465e924125fe45646d6915313125252947cc1f1f5252867468c58a17b441ca14cd9722ba495272fcef727ba120476f8ee50d2a3d1c7659201219e32cc7c58ecf19862f440e394f50cb2397c62094289cbf20a482f4e8da7ba12047678cc30bb236347008dfd1d72391c2789152a9e74f742408edf18b23bf45da4c599bde39042bf906f100e001c79891890f32485a86ed3dd09023b7c77286951e8e44a2a4accc318822fec97f8dad25092fee9ee84811dbe3cfc6238ad117f63c24a4a8ecf1e1e4f742408edf1dca1a547a38ecb21ba164c9f18f02a92b47bc72094952a9e3bf488a54958b263cfc7678f0f15a23c245fd90dd27ba120476f8ee50d2a3d1c7659201188e52545fb905313c24f8c9de8527246247bc6cb8fd327ba120476f926b100e3164a798efd27ba120476f8ee50d2a3d1c7658f51215e2d0c74680f7230e397c85e5495a7ba120476f8ee50d2a3d1c76590dd1e053906767834705763dda935cf3f24d647c25fdd3dd09023b7c77286951e8e3b2c86e8593292627847815561a7ba120476f8ee50d2a37c46f29560a9273b3c2ec8fa929264f8286ececf1e1e4372935c3891d9e42549358fc0a1bb2fd45f18ad10b26368c79f93dd09023b7c77286951e8e3b2c6238ecf1986176499793e923de437456784af17fe2fec7209231205a385ca738f411c8e52547208bfb17fe2f8c6d18ecf198617647dc8fa91b4e528494791ab1ae24bfaa4ad307215e4c14a4a8be31986369ca50928f235635c497f54959f520d1c1c4949527ba120476f8ee50d2a384c8459562a92b52546088bb31b5a4bfa5d9d4a1251e46aa7dccacf27ba120476f8ee50d2a3ee47608ea91766422c09f834727ba120476f8ee50d2a3d1c7658d391f82) (ReplayFast.packedGroup 6 0x4c6c0c08edf24764974ab08bb521a23bf475c8f4b2a9e3804502906f23a628948464c09981243745da93dd09023b7c8688efd1d72380462c4bdd8bb23b3c72391231976330c9ce8ad12abe176479f8ecf1c8e3ddc2a08c4117f62f749ee84811dbe311c77b929f1c6a44947d48bf322ba176476791251f52359ca3885d91d9e44947d48e4127ba12045da90d11d72380476e80071ea64cf25f9d1ef0d8a1d8497f91f11b5a30d4322911d1d4e45942398f0b255616e45eb8bf3222a3f24a3890d11dfa38b43918eb91e9617447e089f72a82201a78ed3dd09024c6c9ce81811e7e38dc41091f10c8a3c7440391d3238641a45128bb51dbe434477e8eb91e9628145b189f71c464d5c5ef4f1d97f64f742408edf1f82553c6048f1d1dfa48ec92e8eb91fce40a47009192a3533f04890c64523e1448e6d2939d15a2330c620862911864bfc6b88dad2a1e448c89092910fe20d9c8d4550f9ae23104314950f0872262493d55419df655029cecf3f188e3b3c2ec939d23de3d04a7d8ef51c6a457465d91251f523a34a5191469d1b3ddc5da85d91d9e44947d48deb2946330c62090d11d1a3b740038f5326793bd679f8c47273a47bca7d94a31e82330c62093dd09023b7c77286951e8e3b2c767929f0bb23bd47d48deb22a6456423d88c3013a40248ed915b2476455488a929b1dfa553c935515ba3b6176479f8ecf22a64a7c8ac8ef51f52311c9ce91ef29f6528c8f4915aa3b73d046618c41253e3cfc8a9915908f6230c04e91db201217647678e471dea3ea4623939d23de53eca518bdd27ba120476f8ee50d2a3d1c7659201219e3bdc8a4908b19fe395c60a5153a2a636b497f51539e7e3b3c6288f770bb23bd47d48c47273a47bca7d94a31e82330c62093dd0902454c71784f125fe4a140fb9115263643448eb8e8d1bd6528c5ca8e711dc2289481e8d0b211d3bd67a08cc318824a7c77a8f3f188e4e748f794fb29463d046618c411d9e4a7c2ec8ed31e7e311c9ce91ef29f64f742408edf1dca1a547a38ecf253e176479c8e2f1e823b3c6618c511b4e13c47bb8c4923be3cfc623939d23de4f742408edf1986368464491571d7211d413494ef1dfa409c97f51df9e82312479f8ecf18a23ddc6618da7013a477ca7d93dd09023b7c77286951e8e41d484e8e390e824bfc8f89027222a44a48688efd03d6172c5378de71e46307c2af916b1f253ce672391591e724db46cf91292946531c0058f3121513b4e7698e4722b23ce49b69243298e002c79890a8a4874f742408edf1dca1a547a38d9f22513bd6314924125fe45646d6928513123b4e6d39152a1534f742408edf1e7e47c4537936b215132269ee84811dbe3b9434a8f4722523cfc623939d23de53eca518cc31882531c3fb8e71225e399c512908f04ba322497f93dd09024a1470d8ed31dea44528b5cf5321c931266d38c49013a477c804871d22d6367c92e9075213a1d0492154fb97f651c2a87cc4106ce230a76ece4127ba120476f8e3519763b7483751fd97f6362c6b3915d23f93d0679f8c47273a47bc5fd93dd09023b7c76785d91c7a3d04a8786cf1f5237f4a7d8e3522ba32ec6b391471f1a3f9c69a8efd0afe486483754fb8bb23cfc7678f410d9e3ea462f950f1c7a311c9ce91ef198631045ee93dd09023b7c77286951e8e3b2c90090cf1dee3ce46be94fb10d614a404e900923b6449c8a4908b19fe360460a54fb9e82543c79c85d91e7e3b3c3678fa91c7a311c9ce91ef17f653ec8ad91e928e1451e5fd8d671bfa4f742408edf23d241bc2bf8efd2229542e0059040982b30540f18f8aa117330c4358f391b1637f49ee84811dbe3b9434a8f471d96422c935906f1036445494d90d12a163ae28a4d50f1e72362c8aa512797f651c28adcc092a1e3ce46c58dfd27ba120476f906f0afe3bf488a51e9800e3d4c98054fb9b1638f49ee84811dbe3cfc6ce94fb1dfa3cec7f38e9b22aa42548f854fb9bfa38f466190170afe41bca389155800e3d4c8204f419c7a3cfc623939d23de2fec9ee84811dbe3b3c661929f0bb23d048ac87d11f52455497f94fb1e7e47c432293dd09023b7c71a91151dfa15fc8f48fc0a9f753ec5cc911528e2434477e8deb1d72553c700915aa3d3001ca388f5323ad456e9ee84811dbe4454a388efd23ae15fc8fb50a99dfa4452604d3dd09023b7c604531b8afe206c98d5155a53e45646618cbb25fe07dca7d539da53e4e742f0844522b14e766618c411d9e17649ce87611c8e455465d8f391afe42a497f515599861b149ce929f0ec2456477b8bdd1626455423d8c4125aa1c7404e91db22b61c4c8f48ae7224e38e41a9916b0bb23b3c723857d2292451c5fd93dd09023b7c84b811720da027c5b58fa91fae3bdc5ee929f19862c4c8aa81170d8a1d848ac847b18824b5438e809d23b6456c6bd8d790f1640444758d5c9faf3f5c8ae8d6725fe491c61a860529b6467c75c8f231e161a949888ffd1f1a47b476092f4a9b743445da52479c7225d284bccc3273a2c4c9ee84811dbe3b9434a8f471d9648045da90d11dfa3f4c2ec8f3f1d9e330c9ce87611c8e4a7c8ac8ef717ba2c4c8aa87130d8a310496a91e908f62b9c8938e390afa4f742408eb91c0a2feca388de91426425c79c8bf7248e3b0476f8ee50d2a3d1ca6d8a131ffa553ca9554db9f52))) (q (q (ReplayFast.packedGroup 6 0x201cab79353188e38b440d838922ee43b479d95571cc555be5ee956f1bde4124873556f900e2f74ab782bb21cd55beab7880717ba48ec4038ee521ce3b7c84a90fb090148ee34a8e9b0ac248ea6eac8e51a5137766618c3d0ff63772824cdfd057641ba87dd259195148eea9a8e9b100e439c6fe906f1b16495274dd1ff1e8e3bb2ab7c80717ba55bc15d90e6aadf55bc4038bdd1d3648ec2408edf1dfa330c7728695100e439c6fe929120de47cca2c8f4721f548ee98d8ca92786309461592d305763bb49488f470d2a2ee46228f2997aa10a442a4e9b9986201c5ee9105208a3bf434a8edf090232a49e192d31bfa0aec8378de5298555be79d956f100e2f7474d95351b3a502274dd0e7212a3a6a876ccc321a243b4794923b1dca3bf434a91052092331466150499d7212046548f471dda4b4a876ccc321a249647ca84811dbe3ae46628efca4b354d494e935125464c5476851779bde0e244a3881b1532201c99c8a6f1012105c7578e7f225a45dc73a8013211a43746fe828d21ce07ac8729259140a43b405a828920922f7c63f92f0a1db201c54c8def2672202440d8389211a43741468dfd21ce07ac20b9177128e3abc53790e524b228148768dd51cea39fc6e286810f2e44946f7933910124d5420b8ec91cfe29bc6e28a99100e002c39b93012ac2278c6f79339082e45dc73f8eaf101229bc6e28947153233244038cef03d6191487290ed20e249646ea895724da17745da90df226632349045561994e55846fa8dfd18ee41c489988e5190644e2892d12522663234864920f0a66412408c89c925b543766f78dc520e219144728ca71bea44e2846cc831b86323c8995561900e0e6c9118ca7195b37f4838522391ca337c14692230d5a32b493a8ca6a4773c046b594931dbe3c042408db1195230947ab4c098832330a865c9a3198538a65598cc2a9270c6c66151a9914e330a98dc50919853c7607d8cc298af2cc46614c558f06330aa9ac18719854c7e1478cc29a2f20cc66152799906321484453a19bd61ac48205115a676002caaa556d9e62002c35890409e171c8c99e4d679e62002c4048dfd223a0b2c89c51659bde2774748921718ee44cc404515f9e624daa7e8cd6b179a3f428a6cde9208140966ca888920494a5e4d1883307ba5402933cc8124cd4e2680993892ae642bc94b8c8f176153ce6cd94f3180e453297fcea7190641e2753cfcb1b6642ee63a8c77217544867548f8d095e500a7bbc00b2081391e7258e469c83120476f8f8ca803330c5988f7b1db65004725554f9dca1a52767ccef1c9d4eae66189a327553ad675a8fc0a7734ee476753c3a7863b3aa82d5051d9d48b69168ecea79f4f3c76753fda7fa3b3a7a2cf451d9d391e7238ecea57b4af47674fa99f523b3aa33c09b28cd4a466fe8ced0a4649c2891c94724c5447635892269b5f377c91f50259b564092a79cd9b2471457637493e59b4e4f928f5c99d0892034492691eb24953c268eb8deb172a3b8478452c9a65a3b2c952548b9b8a437a74fc5991f6d34b66618bd5278a34b497b8eb92b2a1202932cacb24c9407680e8e9f29164b22902c0892409301e6039238a22337c40b7906e980f301c9184e559fe22ec293fc4ab24fd47fe8ff8e55258e4442a31c2cb28c53346668917a9dbb2f441698fac97bb19141a38fc0a3d3330c5989052a467330c0c39232a9873b046618187298551c677291ff0d2a3b04a61cf4729852fee6f2813f20e1405e64a8c931b652ed663c8c75226d32ee6f3936b23fb10fc9134f3f9a1e47c2892cc7b18ee41229eed3dd2b2a51447b05389992a324c9c454e799523c7c9a78e4aa56f3bb45dc92b69def1b5468791f0a73b3d1c66181871d823bb492e8ea8a807330c5989402a93f363c11c949e9cb7379c99e8e5b2671330e7678cc30bb231049ce8ad11dee539c8928f3f1dee539c23d939d15a2330c62093dd09023b7c6238dfd23fa32ec81588c30d8a21ac71e91ef176a3bf480b857f20de2fec8f49470a24b3ea4892924099773bdc8fe8dfd1e7e539c6238cbb0bc247bc5ee8edd176932ee65d915d1c6a3bdc8fe8dfd1e7e539c23d939d15a2330c6208c4702364e340e391ef17ba3b7479d94f32add2f765fd91e928e13bde9ce8ad1198631045fd8f3f27ba120476f8ee50d2a3d1c7658c471d9e3bdc2ec8e4717ba13c46d7911d0fa24494891511d9f5244745da93dd09023b7c9488efd2a9e15fc7208ecf1eee2fec890800728e23d4c8eb511da3de1b147ef84451042448c88e8ea725fe47c471a915d1976457c8b28473156e30d46b38f0b2ada4aac6b29115253644a48688efd16863d2c3b385d127423cb2890ce411e7e44847e052918bb23b3c7238bdd1b5e330c278939d15a206046208ef710d632ec554852910424bfc94892791a2e2d242c3915f0e0a3c2c98f85b91afa35945e892552a692f762ec8f3f1d9e391c7bb939d15a206046618c4127ba12046238ef717ba38f42228c5518ae1f448f78fa91e3a38f49ee84811e7e38d465d931b23522fec8ae8d67000e51c47a9933c9e3b3c74435852910424bfc8f881f72522345c5a485870e0a3c2c95585b917aa4454a498e2921a23ae47a58e010c4a28144ab91931d6a432a78ed39d15a2330c6208f1d0a52071c6048cc3273a2b446208f1d0a52279c71293dd0902) (ReplayFast.packedGroup 6 0x34f2793cd171e4d3a2674489529d47345c75153eb9e56565274dd5351d3630f4aca4e9b9d3608bc9e4929d1da230dc6cb92549d373a6c93695949d37330c62b932f23fe3b4474d8eed253a1a546a48f95201e4f247728bb927d6315c3d98e2f1a023c0c60390531b364a6c7b08389068e04fc75a8e37104234644ab8a0525e54faea89911b27d63d849d98f01068e04fc0e7881b0c4a3ad6865811b1186389471a8eb5210d340662b8cc318022ffc91b9239028652ea892ccc31dca2f742bf881b22494a868658cc318ae434c9508ed122464f0c0f58c211c6a336c680929d0d2a47fc9e48ee51dda36b4117932f0c52230c88d8d491c4a073c41087b327c248dc9188d191ec21b6c6cc8ee9253628141a3838925e52f568658c571986368c6b888c3039e0d9c918910f1afe2eec93b4d01a1a64a8474d4dd98c8a37649a34cfd98ae2344aae51239986407486591231dd23cfcaca8ced19fa33e46288cef184234045ea91af219630d42148bb90d2a3d1c7658bf121c146be97d91af1ec22ee48f986951e8e3b2c8948bf114de37bc5408ca9268e398c40484171e624b54896935521da39d44038e250f861cec5ef90af20e2346405a8ce319be431a680d0cb22463ba4676959519fa33e46808c5119de30849c58cc31e7e565467e8cf91a0233bc53791752196448c7748ced2b2a31446108c352446330c8659595186a30ec79f8a6f22463ba467e8cf91a0231446778c211e5e553436292d50c52392c9fe8f1f15024d1c682929d10123cc47808ecb225e399c4038f471ba21a543379044a4472ee434a8f471d964a748705175a5f63d846f78a81268e202420b8f311cfe4d5476491750016201c86e919320e2320c8998c772082488a9c5d38b0d8a46bc96a8e1b186a2e6472586291e3e4ff44688d05253a49647808ecb1be236fc0b7905d26594e2eaca8ced25422ee434a8e9a97e34a945f851afa1964c6c36292d51c963c7c6128c2b255543866548e6308f64382891ccc3219656546768c5119de30848918f6113f24bec9208e4b1e3e2f9c5f692c51d963d1c34a8bb9085246bc9c58cc32196315c8d78ced2b2a33f467c8c5119de308491f8e4b1ef63c7c8f88d05253a3b2c7688f470d2a2ee47978f011a9a3d840968d9b1186073c918538b9da2394c8658ced1772379c67c8cef18423d849ee9241208a392c7bd91f114de4dac798800b2081448e79f912325a62f549c58cef27a23dec7258e4d19da33f467c8d01184247fc80b933b1dda3d4434a8bb9266e41142bf8f29000e474c7a98a25256e4c049964bd5998656546b88c21186e4a8497b927717aa360a9c5cf3f224633bc9e88f7b1c96565467e8cf91a02308419189f30d02201c8ff938b23fe15fc8c992b7288e37ac9968e5325924e729c5d38b103637448c992b71c6a37946f58e5327394b262b09128a717407466192d327a2393467695952b0a4cdc77e938b1e01448e67e8cf914de3534540934710123cc44039095211a4372969cf3f19fa33e49698a6f1a9a2a049a388091e62201c84a908d21b94b4e8ff91af19de4f447bd8e4b1c9a3cfc6768cfd19f234046108e9b1dda1a545dc9337208a15fc794800723a63d4c51292d3256e410499652b7a19611ec4b1811b1c4a421a969cc571bca4b4a794cc572326511c969cdeb1a92394c4b1932ea7a33cfcaca8ced19fa33e46108f9527a24b4c8d78ed125394b4e9698f291e564ada794d31b185630947945585a03a330c8f9958520a94f465378def15024d1c79888072ade15fc8c94d4d9502305c6f7881b1a9948fe865847b12c6230a8d7d535186e46bc6cb9254a35f54d46619595186e49749508cfd19f246bc726929d23e249547658d7f1b3e553491f8f60a35f432ca9a9595186e49749508cfd19f231446108f9519524cdc6878e6324823d8491f8ecb240232cc8d795352676405c9e8920b03c6495a8d7d0cf100e425494d93151f162f945f592c4a47f4cb46a48f471bbe48fc4728695172a4114770857f20794a86a9a90cb0ac2384c610925d23fe3b0474a92a118a233b467c8cfd17721a547a3939d1d964a747ca8ca91a1e398c3e3924108f63d844618de511ca17844b18ee91f5648fc755800b172a405c82b91af1dc2428481e909522454a86a9a8f2b0ac249b495090cb2a6a30842b092c9145e230c16e9256a593330c610856127294a867749255198654d49e18c111842362c6bc8d9f17963d841a392a103c6495a950d20b209a01d49508db317c62fa47bb92c8a0f3253440390791bb6464a5e3cbc723b249325e3cbc7167a42ca936d5350ac2365c92a4f99aa6a3e62ab0ccc30ece05bc892d0452b0b33147804c378ac256528aeccc31c765004767802722b93cae6618c3d0ac23caa6c1cd7f1b0630da62fd0cb0c52317c29453358fae4cd2a4dd49b19854346868901c9cc7398c6234c37998654d461b8c332b0943ee68b8bd3109e1f0c689532ba3523b7c68c84811952309c615932aa4773b6c62352a597ce2fb4952555793f256526e0cd17038e3a82932cc811b8249928d6ccc3235a47caac7d58f1985398e7bd8f3b9d9e392a88ec00b1e1606f488e90e6aa77308ca9d533399523d1c76593329fc7330c8658f1d029655346c686c5188a18a471e91931c5a3f8a876cc8f191a44ca8bbd3b902965412ab7d353188e)) (q (ReplayFast.packedGroup 6 0x41045ca8e711dc2289481f93b92b2a331479f8f011e124f745dc932b0c4a255cac84f0b8b8612dc9dc4d3d8cb234f281fc7f722464bf47808cc52b294a8e9518c27184a3ba481f938b1bd64104863800aa5473ba42ea8c4b189a398c61d901318d64b1c96593330d2a4a8c5e68f270bbe53b4aca52a3984e309481f938b1bd6175472692a31e1619649dc8d3d1bfa29348209351172a56548f88ee12ac2464a61dcc3b1c16309c61291751876382c95292231876382c9528ecb1e8e1a547728cdf25a64e2caa65223a4464a947658f470d2a3b94712886b11c62ee468c8c7f25e256545ce8fcb198a3c049329584a4473b2c7a386951dca44b49118bb91ec231fc1d19595187a4fe4a7692f325463e644108e3d1da2346472e94c6a2eb3ba481f91750016431e99d90171f6940fe81f8f609cbb39749785585a6aa3ed2705d595195230ec8968c3d1c1621ac671902b1cc5382e6628f951a1e32a47058e1f1cce3ba494993831ec237ac980800b172a3f2c7708f092b0a3c0463f83a31dca42fc34a873926763b3261dce0b1c3e30ec66f90c725a64e2c8638d051bd655347749041172a3b84aca8fe31e7d30ee61d8f95195246cc6f593d51cce3ba4980800b172a3f2c77095951a1e3314784958518fe0e8c9788f1b1042238ca764f099c02206c8c94dc79bfe371c980800b1e621fdc6f58cb716e624ec9ac8f092272206c8464e67a25a17548978c3d2b2944be96a92f32753111473151b3a25a3d84aca8c3d2526492e2ea93fd25e54a4e7ca8f7b195244b46b893f9187a33149208e631c961f44a89905306ce3e046009293085e492a61dd12d184e2f9c5f68c251c9a488c7b08c3b1e8e1a547728bb918fe40fc77483a32b2a47c49fc8da925f6331490591b3253a386c7cc8f01258e47e476886251bce29bc7db893b1a66368425a909d1c7a41040058fcb2376470c97893a898773b2c94e503f8baa40fa911d22322ea2e54770800b1f964e2c6f5912d1dca2ee463f95951e7e30f46628f011c02464c40d8ee90baa301c4108d190f7e4bc2911c6951e8e3b2c94e5175a71637ac8204f0b9a0a4e2c6f58f0b172a3b84aca8f3f198a19147808e01232641c40b78a8124b14e2e39186b127714b4e7b094512b2940fe39093fd207d55366f5912d20822e547a98ee12a9a1fdc96992fd27165652aa6d0e92b2a3cfcaa68f2f0c8a3634780881b20794e2e7978f00a18f21ac620912d1952431c8968ce32b29431e8158e6299bf515c6c38ddd2b29338e6d6954c97bf37fc8bd4e759ac6368425a8fbaa25b052caca50e1a08a1a528d7c6951a6f3d1c7654e519e62201c757904921d22f7479f53a197da3e5495d93e29e131c8c78451f78d6247dc9d0533f9b3e4c841b69594a57f4afcaca528991824a227dfc1d71e7d331e77e8f8d095e331aa9dcda31f5654ea6a6ce011a9936ce03a904d1b65370694d90af17a2071c6e08d130e363c0a68bcd1725223cfc7268c5515023a6a62ac8072ade15fc7e04d179e7e4a4432293c2aa1f08bc4b18e629a5b4cb49978d48977730f46b792fb13f22eec8298367221d3f4612e918298af0db46cf9320a03b36a44fc87d1213946b68d6901ca93f315ca4f4cc39fa2330a94bd297198553ce62b94f2a1a334b486850cba196543aa26cd1728993b7668b8edca46b54d491a53e5a7ca330aa33d467198551e668b9478a64354d491a5241a1964902997cc57265d38cea9a8e329e473c8c8685119a232330a9d9cc572765544ea898cc2a81354d4a044e299c524c829f1cc5727c54afea9a92beaacf559c6614bcb9796330a9f6d3ed19854f169e28cc2a20b44146614f2f9e5e330a9fcd3f91985478e8f18cc2a8a3514466152fba5f6330a9c6d0cb271933166628cc2a5f354d497c555d98ae5572839cc5520e54bde97b8cc29b27330c3028d93051e1e0c7df8d7520e555c6a9a9570a63f315498f933eaa9b55346614cc79a2e331a92ed53524b9540668b90cb2a01557e865955ea52b315c94a535fa6be330a69dcc571a753aee68b8ebaa89351246615315aa6a4c527bad5351ee9543662b950c9f5b345c7d6548daa6a5232a5dd4bb1985515ea2b8cc2a8b3516466152d5a1964b52998cc572661462e8c58cc2a9db432ca765395a72a330a9decc5727794d269a48cc2a95752ac66152899a2e4a22a5ad4b519854f6e9ed8cc2a8f751ec6615455a63e5152a44cc5729114fc69f88cc2a62f54d498b4f57aa6a3dd2878d0f1198549de93b8cc2a5df4bbc66150ffa1fe330a78dcf1b21a13ae675c90d0a61b4c34661502d98ae40b282dcc5720b547ce8f9901ca0ab415480e4f4b9e96434277ecefd20393eee98f8fbaa227444c661511ba236330a887d10f19853a8668b8ea09a43315c6904fdfa1963f7a80dd0cb203540ae865902aa00354d48005257aa6a495a92ad53524a9353e62b8d4e9d17315c7454fc79f8e06fa91ccc57247148de62b9236a147345c85152abaa6a48d284fd31f213d4276604909ca463315c918531ba6364aaa7e6cc091f9941d66049074a927524c7ab506ba63e41aa81fce29207d34c6a498d30a0c730248314f1d9e3a3942833cf1d20cd3e7e78e8f9ea35346a469b53e1a196046a979d0cb0c513a5e7148e969a27345c6894eb5a196272a829d0cb1185301e8658528a0bf345c82f4d3d9a2e) (ReplayFast.packedGroup 6 0x2f2c6778e4b247e3e347d58f01177235349488eed175a36ca5e5d1ff255e3b2caca8e1f253a3e547338e49196648048678cc5225a30f479f8d7127864f246d28bcb1f163e647768a811bde353478094e8a7bb4a749ee52afa25a565461e92a31e7e4cb46cd8f61255e2a0493692a3265a565461e912d1b363d8478f8f470d2a2ee493a88d11dd248fc1178e631952345c7268cc51dca3c0479f92af15024a8497e8611212a49649f5933b1dcd49d6951932d2b2a3cfc61e912d1b363d849578a8125423c7c6628f470d2a3b947808d2d25e637942ea926d1dd24bf43088f089b37366c0969231039e414a957d595198a3d1c34a8ee51e022ee4951932d1c024abc951932d1e7e3abc60b9275237649b293ad5951e7e3abc60b8cc51e8e1a547728f0117724a8c996912d24ea49b2957c0071e3e4abc7a386951e7e44945fd91b11dd14abe9e19123255d46c694a8d489e3f44b4aca8c3d1c7a46ec97993c30baa0d1c774526dab2a49b4768929d1d36399a93ace01187a48fc79f8cef18a2448c38c8e4b2a7e49d478f861123623cdc8888dd124b2206c5ea88d11dd137ee3e38bfb1bca1ecc6e68dd4975b078c92b51c19d82366c6ca8e531d51524ea498d65253540b64b1902ca4e308bc61f9052a50704cc7314e1fa3fe3b0476592a32b2a3cfc8828eed1bde2a0460b8f31100e387c9418e2f1e7e2a0460b8def2b2a49c472892731c5a4702938cbf11ccd4a0e7c691f3187a44b45ea928311a249c270fd1ff1e7e56548828eed1502305c6f78ecb1c3e2eb46628f0124e62fc473352718a463ba2939c81b1ca14a0eaca8ddd1b1a30f479f93c30c8a41c471e8bd4975b3b0479f95951dca3bf434a92a31f1a2eb48ff8f471e7e56548918dfd23764a0c9399271101218446fd8e3515023bb46cb92549bf73b047a3907111ca3aa46fd90171d9a482c88293392251482e90593392ae244a25d6d3c31d823b9434a8f4725463e345d68ecb253a4f24710912929d33b047ca864525463e34772869514de305c40484171e624d544038e67045e39245ee932f20e20e247548dcd29d138863a48c66975b47fc71a8a811dda365c92a51bbab2a38f415d8ee9187a44b42ea92f2a3833c046b5cd6b042e36c4a49521ba13a36a4aca4cdda42e337490d51c3a3fe39c4512800b2386470479891bb1f961fdc65b8ee50d2a2fd48f992e707462eb485f92f118ee0f8c3178e2121b6569c64191cd207e530c6e28de70f32485489c95651fba189484395931e7940fe2e58ddf1ee9334e2bf8bdc99a3334c6684f75972a415c00591bf1ce207ac3e390311a86436a87fcbcf218e2f945f18c231ac21c6ca3c90ff1f16316c6b7910f11d6428a863d0cf218e120476f8c1ca18f433c90090c71d964cb47ba90cf2402431c765932d17ce40fc7ca938320821fdc5fa935526053dd67658ddf1bce35247ba8ed0a18f40fc5fa930317ce431c6258edf09023e548ae8f61202e2ffc62893f1201e54248a14bff97ea4c0c80b880718963b7c24090c717ce3e548ae8f61195240fc9e48e6317fe450c84a8ebca7e32b3c9f84bff9b322b3c82d4c4b983a433a863d0cf218e312c567914317fe40fc5fa9303219e2f9c7ca8ca924023b2c7a3869517724cc4629900f2802448c29182bb2a7e184484a8ebca6633dec70c8e631c9608bc9988d2d19aa001c61f951322363d846c68e49071240f2863c4811dbe48047658f471dca1a5260ecee50d2a3d1c7659200a07b04fc81e4c4b97ce312c60e8edf090232a44b1822f1cc5307686792011d963d1c7728694989740fc5fa9303219e2f9ca449239246e450c6cd81331896120476f92011d963d1caa2869498973e547b08f7b1c96405ca84503f97ce40fc62584811f2a32a477482af25763072625d0cf24023b2c7a386951dbe3b9260ed239246e35fc6be81331cc6037c87f8c1d2235447609f90a0a07f433c81f932d1e8e1a547728edf09023ba45fa9303223a2fd49818e65228636846b0809b013e41aa88ecf611bd6405c88e503f9d964802a32cde714de519280dd01b1d95529e63b8c75294d359e93c90d4ab372d0ca5b8f192b354b8e65b8d6725c53b0676091fea037553c7a353899e023bf2949d1f308f631040e393e0987748ec7a285c323dd39562e184b7194d4ea62f093a89927310436292d4a4cf22f49334fdf9fbe398a6d6cc451b5a1d8488d4c958d8a4ff462092f29fbb334c7ee4e679952399c77453ab93ce4eaaa46c8d12a1e47ba7a6c95d0c2241bc83888cf1e994a8e951948d1bd64f74aca50afa15e32546498e54a91b5234aca50afa15e323c6468e54a91b523490090cf25463e547bd8ca9187644b461e8d0f198a4f749ea92930d2a4e241ee8c0725e6317c71b8e631c9611148eb85cb0c8a3ba45ca8409230620847708a051e123c6a949d2a31f2a4f749ea8cc51a1e32a47728f0120822e547708e671e123ba29eecc3d195244b47b093dd1cce4904949901b1cc55236aca92a319523b2c7a386951dca3e546878cc51e0252347338ee9270641045ca903f1dc24f247848f612526406e1ee901aa91b30f49518ca9225a21ac671902b1cc54a8e9518de91bce4a749a8948d1da14a8e9518f0b187641040058c4b218e404a626d29d24aa3b42625cf0b2082002c6258c4d1cc6405c99d92cb26661a546258c4d1cc6)))) (q (q (q (ReplayFast.packedGroup 6 0x315e7768ed11e8e1a5462b8bb8a7674ecc61e9594a7673b0474a913f27664374729956f1ec23cfc89f90dd0d2a41147298bdd1dee30ac468950f1dd232a42bf929d1da237bc7288c16985744fc86e8695208a3bdc79f8ee51856557c68c8dd90bfe27dc69688e50f8e37948bf90e5239e07fc83891851bfa37ec87353b3a0aa2ee434a8fab1e8e3b2c9d991ff1d8255bc7b08bdd1e8e3bb46f78fbf1d96543c9978ea926b2432c774955d27c61d9c94d53e3aade3d847df8def26b2432c774923f2a1e3efc6f7935921963ba49f18f31100e20249a695951d7a30cca2392c51a0a52ac9e453b397e232a291fd50f247e414c8978e63039e4ecc97786db246d4d262ff89f722fd432e2bf8e50aadf555c6cd50dd9d8247fc6158bdd1d2a44fc7a38ecb1dda43747848f3f1ec22a046f78c171e62201c826956f0afe3ba49d4929d195155be8228fab11a2543c7748ca91c9a55ba98dd0af038e2f446898ea1263543767a3913f2abe437477290451bb2346286ecf471d9643747608e951f564cbc7548f4721963d849a48367271a3cbc7745349a6923b048ff90cb1ec2311c7bd8bdd1dda378474a8fab2abe30ac6d18e3708f63af47318e4b1a9a2a0447293510f6635e48778a051e35368e8ff8ec11d2a3eac6d18bdd1dda3b2c89f93e120a638d46b595951ca249cc61a95671c5a15fc1c484391dfa36c478053499dd2324c6988e632b2a30cc9a450dda53a32a26ecd1ff17ba3bb47df8ecb18563cfc53789f70bfe3c247b08def268e37644048f312786201c8918dfd2a7e413486e87670cde327c6e14f09a1964a746544f2fa3fe3b045ee8f471dda37bc1b381431d9648c499790531b323aa471a929b26b20e2472850cbaaae49048658e6297c33efc6f7857f17c1478e2478ee298cf29bc75e4bdd9d823a5489f8c3717ba411463391ff23c63d8489f8bdd1dfa415461b95951e5e3c0479f8e13208a1a549ce8de5185636bc5ca8ee11e124a8c7744c6798ce3eaa5eecbdd187a56525eecc3717ba56547cf8d7f186e49dc97b93951e7e3e7c6c591e31ec23bdc61b8a2f1dd215fc9a581e324ad2f7682982dd24ad413679f8fc120de19146fe93c2a6974d2c03a904d000e46e45ee904921d53e7e61b9320a3c7478caca4d7998563d4c7578d6b1bce52ba6b5cec10d2a4d647548e951f564cbc0968f3f182e3d82614d595185235acaa74c29a3fe3d1c7958eec99773d4c7578cba98af555c62092412196398c94e8ca8a197555c6d28da72a261f4486595949e1752dc8a05493959e4b1282fc65920bd36c66d894929cb3396483852a3986e565492b8c3d05ba4e545179052a36346c4996554f9e02553a9a8c22f27d94c6e38d92c4985756547148ee91c7a31043628c2b25e538a66d582bb068e4f0a9c5cdab27aa4e2c7ca4d059b5637bc6e28df5224633dc5da8caf226530ae71e8c350ac238d46d68e3d0d8a31049f08c2b195211ec7314c2b8d8a38f46138c251856341494e8e291d2e4c6c7688e2d01824d4489f8ecb1e8e1a548228f3f1c7a4a8c4fb959aa547557c68c50c79d2a3b02870cbe31dbe120489f90e11e052f8e7818ee50d293c0e5f48f471d952fa65f48be31e0547ee86391faa317568c34a8ff31dbe120489f9044ab472f947a38eca9fe7568c7f94dab9b5634147608dab1ec2555c7ca8ca928023e349c18ee92546462a6d5cdab19523e547b08f0b27063ba48c58c3d2b293c2e7608f611b563e54aab913f1d2a50047d59045265a4a8c8ff8ca91e163e547bd95571c7a4bcc82992412b2a3af471b882106ce398c7258d7125f634646d295131a063e0462b89f71776300477691eb1f7e29bc80e90e51b1630a2a06c0b52819462eaab8e3d227e4bcc92095950f86398ca89918b120e03446bc901ca54730f4aca4c299d5e4852785d5571c7a310492095951cc636a46d290cb2a255006a008d9b187e3b3a6d5cf611b563ba4785929d1d964cb4aab8d9b187a56526d5cf611b5638f4aab8c291e02393476f913f25463d1c34a90451f3e44fc7a38695208a36ac71e95571c9a3b7caca91f11b5230f484e907525e6414c3e685eb1c721cec71b82dd1dd648e468c87c71c0e194c996955517e2002c7688fbf239d3e7e6a48d2d2436497471687cd1dd62fc47688d3117720c9c7cf8fbf2aae38f497991f11c4a157ca328f1920ed4a8e7658bf09f3f30f4aca4d3198821b149794dabab2a38f4aab8c2917ce44fc61e8d79178f1f0c9794d79987a4bec6bc92f320a61b141b38bbb178e52ea82cc2d720b130a66128c291b5627546988d7d2139381e1b69000a40b381c902513fa27e3e7c951932d255e44b4620886b18be4bcc1178e631952313494e8d971da13e7e89f8f470d2a3b9495795951e7e4a8c622932d225a21ac6628f0125e638f4468812d1dd235347b0513fa27e38b489692af2b2a07dc4358f9ea27f47fc89f94571dda37bc765929d1e7e29bc54093471ca2399aa2bd4571d9648048678cb317ca3e2c0f192570e925652a33d201219e32cc5f28f8b28ce3c0c08b9454a8af4abc79f90d31bba361ca2b4be19ca2485a89fd2af1ec25144aca5141a4023f4c8a0913f17c231ac7824be597ca2fac7814f1d9e3a145483352afab2a4abc76593dd1d8247fc9578ecb2b2a33148968c3d25463cfc74a8e1f253a3e547338f7b1c92) (ReplayFast.packedGroup 6 0x4bbc4838f011dca1a547a88c372739396662b8ef72b2a3cfc826866f0ece38b49c58e531dd24aec72c93c318a2448ca9f927f1c5e30f4614925926aa32a49d48e6308f6414c61b8c351da23d446d8954e9e9b1fdc6f58daf23ae3d32826cef7271637ac82680071ea64102729d1ff29ce4aec7298eed265a37ac9c59389227e3d1c34a90451dee41340038f532081394eaca8f2b29ce394c89f95a327164e246f58ef7209a001c7a99300ab47411434a95a31e063d1c7659201219e3e2c61b81e324ad394e9968e531d96568c7819201219e3e2c61b81e324ad4e268ff92bb227e38b41c489470afe4e248c590e11dfa411476f86951dd63d1c7658eed2402433c94d91ff0afe44fc82292bb0d2a3d1c7768f2b2b294a6e94d8f8b1b3a35943fa909ea713206c2bf9388a9cf4aeca738c371da238a477493a111a22fc49628d4f195138a6a7392bb186e3b44714950f17e232a2714d1ff1c5244fc95d94e7186e3bb47a38695208a15fcaca8c3d1e7e3b947688e351c3234b46f288e50f8e511c403800703fe3b549a48d1910424f8405b9201219e2fa48578e9522824a768f4949329113a561dc92fea9cf4aeca738ed11d2a4a746544e959d2a4aec690847b2b2a398c61e8c51247e3a6c7744d21aa1e414c61e9594a52b149c94a54e7a576365c800902d05ba313493894e69d2b3c4c62b4fdd9bf63cfa95dcec1227e4aec82286951e8e3b2c7ee8e951f562fc47ca8d211a525002690cec1227e4aec82286951fba3a547d58f471d962fc4654950f265e3aa46f08f951a42315c7df8809082e3cc475793551efe45c4a0082d71c9239449488389128e43a493187b322393efe760913f2576411434a8fdd1d2a3eac7a38ecb17e232a4a87932f26b23aa294ac4af25894aee95d92951f7e305c79f52959f7e4aec9ac8fdd1ec24a547df92bb26b23f747b091c11c9a5004654932d1ca63b2c78192011e16433c6878c3d2b29343e687955718ae3c4c9208e631b4a544c6d387d121fe565493b909d25e62eec8f54d0fa15e1e646878a6f1d594a567ca8bf11d964cb40968d2ca577315c6908a2b1fba3cc434092bb252a3f746cd95851011366e8098d9b269a2fb45f388091f7e34847ee8b4321da4d545f891f926663b2c6998e530d3e500ca448d49025a37848658f609b37366c5f0932c9b373b2c5f852bb9f2a32a495d8f7b1b363d846d590752aae49047318e4b2a26281471790c89b373efc6908def219550067b0955728012f866908be11ec2555c6cd8c3d2b294a5673f801318ae34843cc8fd4a0eb3b047b095571f2a32a495d940124823e347318d190fa220848294d219fba315c89f8ee91a4241d47729045252a4cb47658bf11f2a32a47bd8d9318fe55b43cc8599082e39fc0098ee3016a18bc95d8d190e764b526c9cec11fba4a549968ecb2402433c7298f032b4644fc83a90451a423ba48578d931fba4a549968ecb17e23e547bd8ca9227e41d48228ee51a423ba416b9359082e1f0c95d92d49b273aa46c98f0b082e3f7494a932d1d962fc47ca8f7b195244fc83a90451dca348477487c32576319c96a4d93a402433c5268d931f163aec87d92c49b2751e45c28d9325894aee61e9594a5ab4ea489793e125aa555c4108e4b1ec23af468c864526914a5689f9075208a34847748c5727424a5495d8ecb1a924d6440484171cfe3dfc00988d12aba43b49aa91f91d324d54876955d1bc20b5c5f38fb51fa62d0ca538c25184e1f0c2db8e96a94f529c8094e999952353c7e98e99168652ac80987c30b6e48dc0e781331fbd52ae6f082d7294f4e64a5385331a8644ca95dcee9274223445f88ca91a9e4b1283acec11dd23f7474a86951f563d1c9d08ecb20ea3e5465492bb258a353e6a782af1afe48dca559282a0eb1a547a38ecb17e134867608ee91fba3a5489f8fbf1a5241147b086951f5634847a393a11d964b12ab6c7991d5a29bc79f5585a1da561289ad3550fee410298dcbe92402433c98d4cafa1da32ba7eecfdd1a52379c89a938b10123cc400591d72ada329a89acc171e7d32be5da8caf226934a65408f3e9fbb3cfc6f3938b1fba5194798800b20813f767b09595187a555c7ee8c51227e411434a8f471d962fc465492411cc53f767ee93c31e7e379c9c58cb71b8a29bc99e85cb03d6002c3fb91bf195e40c48994fdd9d8256549e18f3f1ec236a46f3938b227e37346ed8a6f267a172c0f58e5b0fee2e542048e3519b63efc7ee9057230634a477e90451dbe1a547548d9520ea4bec70d938b18ae1894934857104ba4ccc885934f1c5a407283acee913b641d44448eeb11fa346439d88211d69315e89f8c57208a415434a8c411e8e3b2c78491ff27662f7489f8c57208a1a547a38eed1bce3b2c82a938b253a3cfc7ca8a6f15023dec90a8e5b1c963cc4649800b26023ba2784cf091ec1315e9d9938b18ae3d8477b8deb21ba3cfca328e5b101255b465350dda3fe43747ca8f7b17ba3bb47a3869517724ecc62b8f611bd63bdc9c58d0f23ee47fc86e8ca917ba3bb47a3869517723b9462b8f611dee4ecc9c58dfd1c02403c9e48f0123ae4fb45ca93a91dc2334c77451f79cb2403c7258c931dd215fc8fb4e599bd6475c3228e58a1bb2f74768929c98af47fc5ee8c571f7e4ecc6f390dd2766379c9c58f310016410286ed3391e7d)) (q (ReplayFast.packedGroup 6 0x2f8c7c54ea99d523b02755ceab1d813bb676f91ff1dca1a547a38eec9e3b47fc76f8ee50d2a3c7471a958f23fe3b7c78e8e351dca1a546f58f511c7a3d1c39187a327aa1ac47768c8326a6052c6238efd2b361e6490b8ca71011566e76f8ee50d2a3b34809959b23e64a4c6d68fc69ea33b7c6f58e351dca1a5489a8f511dba37ac8388c171e62542aac7cedb1e8e3bb46f3958f1c7a30ec7c98ecd232a47c4618814b14de4ce477e84171b824d247d44dc19b82404c9c68ca91c7a4e6405a8f4b0e764f82ac7cde71db638d48f893391e62002ca634dc18f864f829a4cca908f620847258f4b1a064d229c6d38d23e541c66f590712081566e76f8ee50d2a38640a58efd2b364cfc7a38ecb1b813b7676f8e351dca1a5476e958f227234dc76f8efd23ae4f3476f8dc51bd644d465b8dfd1e9a32bc6748ced227642348f98c17229a3cc495d88071c02519a9e6d3531ef64f34727558f9c6a4444ac75467a35a519a7a6c809182e3d328ebcedf1bd632dc8eb8e5b00161fdc5ca91cd1e623b845ef91871f8247cc95d8e2d28b2519a89ccdeb196e44e48b28d3323ad3b7676e95971b8a37ac89a8e35196e410400587f71ea63cc460b9217239a371c65d4edd9c6a4444ac74f1da3fe3b7c77286951e3a3d1c7768dc51bce3b7476f8ee50d2a1c8c3d193d50d6233e46418ecd188e48b4809950513ba45dc77e55058f464f5439186b1188e38f4698950499f34f549a94edd9db6465461e91f118763b747c98cb7101233e4798800b1f4d33e667c93ce9dbb51949258efc9e3b47fc76f8ee50d2a3c7476f8ee50d2a37ac89a8f511dba3f2c5409071298d3f2e76e8c2f211a531a78ecedb1e8e3bb46f391351d9a3c748ca91f103ae336c66c8efd298e32a46628eb9187a44d491d800b1ce23d4c7e58a25217e32a461e8fa924760f7497994ed18be4ff472591ef0b9643bc50288211e9542fe80990bf19c621ac81592bca17f3b7c654913f23e64b9c92591ef0746189485f92f1210e43247048f4b057a38c4471882123520a7c7914cf999f233dc6574c3ba47630ec97191ee9f274d540de87f71f254b8e62884b7279d311e62391ee9907335487455059dbe47cca8291651df93c766f38edb23e24ce4798800b298d39a676f879923e64b9c2998e68a0e330bc8a0508d80163cc460b91cc9dbb3b748888a8116e63af475f4edd9dba2a045b9908c9dbb47ec6f5958f2272531c76f8be31fe63bf48f9800b0fee2e547988ee1182e461c95d91ad1f163b7489f8dff1f8241c471688cf1e3a169c7914edd9d7a3afa846cebd1d7d44e6ac78deb0f32485c798800b298d38066548e2d024a380265dcdff21d233a4657558f9dbe2f8c7f98deb28c647cc6e291fb1dca1a5489a93851d9a32dc809958f1bd6518c65b8cbb000e531c6e2800b0fee3cc460b94b7239a3f046ff866f211a44e2ac7cefd2b1e3b747c55141a39a002a95dcedf1dca1a5495d9140a2cb37146f58799242e459464192e29a67002c5ef8f31182e4732a1eca25287938068378e011d71563e6548cc328b2563c75c8dbf1a6544468888deb196e3cc49a38c17087e489c5ef91cca223002ca634bdf99d62f7a6dfce011b7e444489c8610a66b4cd477b559b93ba37146f58cb7296e1d9c5a188091e623c5cacd894d0016359c9808bb518f6221c6108ced1b4e33b46758b4307a22a0c89d8ca70abe075c6708ce7296e105c76490310f66498480f4da7901252dc0eb89dd0a7a0d2c97591f11c9e3b6c6d394b516de3cf4717911aa67f3b7c7728695260a4aee7a38ecaa9cf191465352358ac248d2822ce0122213f068378fc11bfa37fc6538645239948d68ca93d526a54d7e9af8d7d2469465676d9352a7074d4c9c19596a60b3b7c6548ee50d2a3b348ca930497c73b7c5f14ff39fe63b7e76f8ca9890244fe8ff913f1952411434a8f4729ce3d8495d933f1dd932a6a738f61257632a45f892f91da132a66548c5729ce3d846d59557254631049798b8f25f656526d5d4e71ec2555c95d8dab17e23b446cf8c4c9b5747fca738f612aae36ac95d8f9519524e2ca0092a3209a2f945f4920124a6433c5fa90ed1f161fdc8008eed1e7e4cb48698daf25f630f46a4924125e6365490d8e6323d6544a929d1ff209a2fa45f28ca92546539c7ca94011ef64e2c7b095571b564aec62b91fb1f1640047768f3f265a434c9298c5719523ba4a738f612aae1f0caca8c3d225d3ba67748a2b209a4a8c7ca8f7b2716539c7b095571b564aec91292bf1ea23cfc34a90d31dca35c497d8c3d2482414c9798e631c960d9c41095130b963e0468c8e2f179e28148f5901d1bd23de280ed01d1b424502929cd711b524bec61e90af2482414c9798c7f0b32494c7318e4b06ce4504a898f811b42300472cd1eb213940066cf81e3200148969aa87f72449413665492a329ce3d84aab92bb1da23cfc6cf900121a60b7461e9052a547539c7b08e538fa21b3c731538ba9ce3d84aab8ca91e7e434c61e92411cc636943e88bbaa9cf47fca73938b265a4aec7768e5325463ba29c5d1ff257644fc9c590450d2a3d1c7768e5325463ba29c5d38b1bd641343fb90409def37fc7a6504da3fe413433787671dee4e2c7298ee92576565472c8d8d1bfa4f0c8eb8b9520ae3b8487693551fba4f2495d925917e23cac76853c9a792) (ReplayFast.packedGroup 6 0x38d44ee8efd1ef6310443592f318be3cea8c3cee52a763c748638fab1dca1a547a38ecb1ef637bc8c38809082e3cc49aa8f7f100e37ec798880710124d5477286951e8e3b2c6ff906f2806314475892bb07124c4c8f75403a806344c7548bfb1c9537ee89d8dfb18a23ac495d893b208a41e41c48eb90ece3adc6628efc9bf7500c6898ea91bf6392a8c3cee50d2a3d1c76591871d9e314495d4edb9db6524c71a8c0f18d5524ea498eeca4773a247728f1d218e3eac776869523e631fc91d8edb1e8e3b2c6fa9565173a2024a448ece9beb3b9434a8f471d9637d4754932f2806543c6bf523b9d1247cc63f8ee51e3a431c7d58eed0d2a48ec77290c71f563bb461f8ecb205e46c261fceed187e2a048f84c3f9dda30fc6f791f318fe3a443cc85990c5e3eda61fcefd23e630fc62892bb1276461c4048f311cfe4d5440380131d6241147ea8eb9198a565a61fceed1dca1a54a018df51d5148ee7a38ecb247638d461f8c51257637b449d9271104247c47a58a6f281949c68f98c7f24e24af481689631b1e3ad47548e252a3548ee77286951e8e3b2c91d8f1d218e3eac6bf8c3ea9273b9434a8f471d96524c95d8ded1276461c7988e7f1e2e253400990baa9273664a49905b17ce48e2a49c9c7292542ee85d92c121a93cee1178f3aaa7754ec54091f0aa7754ec7658ee50d2a3d1aa9dcee51e3a431c7d5953b26b237bc62892bb1276461c4048f3126aa25344038eb1280e311a9accee50d2a500c7548def05ae4d6440484171e624d544a688071d16383c8f48cfd2a1a4b1470b814317ae51ec5de95671d723734acb881b20dd3a2e95d893b208a3ae4a3d92c513c23a2c9de94072a1e47baa03c389280d5226628948125753b3e7bd8ee50d2a500c6898ea91c960b5c7678fc3045e522495d4d7fa3e6314495d893b230e202473f935500263ac47ea91ee987f344c95e822f187e48e49de8d7f258a340488d4c51a3d2524a744cee51e3a431c7d586952ae63a247a38ecb252a344c95e8c51045e3d149de8bcf25893d167a28f61187e48e491b81432975344e0998963246d3a267448eec9d430b4c75082d31a253a8675092c4aae747ec772869520263b34ab98d269a2712bc6894e899e3a3a248fd8ee5218e3eac34a8f471d9642bc0e3944c9d1347ec7728f1d218e3eac34a8e89185e44844ee8a811dfa3d1c8718ecb19aa42bc7d98efd215e3a8c66392c49f673ecc1ee8d3d1fe544868fd8ee50d2a3d1c6fa8ecb22413a268fd8ee51e3a1a547a38ecb224237d45408b731d1151365e8944d258a526c257905f1fe546c68f98df523e246c460b8c4710123cc462a929129cd37d68f98def1b8a4d6440484171e623dfc4038df5227623946fd8cac9beb4d546ff8ceb17f632bc6fa8ca6a2433b948638fab0d2a42bc7549121293e4b12656ccad194d4c4e6648ebc98d73bf4620886b18be4bcc5f3c22f2579301e61e88e31042301a78ecf1d25962f9c9898c6a9e3b47ec77286951e3a37ac7a38ecb27aa38f491a8c3b192a47cc92e8d7d1d564aec8ca8c3d24962f1c77e9363215d4f5678e93d50ac237ac76d91f11dca1a5478e8e1324ba4e747558daf1bbe48843e38f7500161fdc5ca93cf237e415c6a1913318f240c463b85ff19da3d2c9d591f298ef1fdc8998c7718ea10246ef8cb71d4a44dc7cd8dc921f94f566f59194a4434d5435d87f7244137ae78e91fb1dca1a546f58e3d1e8e48d43d193d51d964d4c61e8c4725e62f1c69885d5215e47cc77e925d1afa53f495d4deb9bd63c745ef8bad182230cc61a87491dfa45346ce4c119e3a2f7c6088bad1e3a2f7c71a91fb1dca1a548a692bb266a4c549558ff30cde4342608c4d91df936768fd8ee50d2a44d495d8d9d1822384c7ab931524663fcc7088d63278a306c5e991131a5e35cca9a9523081236ba99acd9d1dca1a548f99315266a4aac7f98e2d0afe358c7a3906b1f763adc765809b25892eb678e8bdf175a3c7477286951bd62f7c71a8e19220a4aec3b38e331b5e002c3fb8b951dc23f0270ccf1d1dca1a546f5913517be38d470c91f319523d5c3b38ede975b136477e52ab9eae3b7a882cee50d2a3d1c765931a97bf47ec5ef9105255645346be92baa20b3bf48828bad1fe52f7e95591fb17be4bfc77e935f175a3fca97fd2ab229a35f495d533599924cd28a6cdeb229a0ee43b3800b172a354c97f4bdf9dca1a546f58cb723e649746be92bb229a002c5ca8bdf20ae3b8475f8eab1d52495c75e8e1111ca37546a190a11b9a3a9c11891929afb367499052aba3f63b9434a8deb226a3b348099257255635f479390f103c63fca793d1fb1dca1a546f591351d9a404c7938ee50d2a37ac9558d9d2576364465b87671d563b7c9138cd10daa3af475f4f279dfa495c0f188731fe62f341ee8f26a1e32f3497b90f09dbf37ac755922700161fdc5ca8ee11f81470e76f91c2983b3b7c60e53139dbe406c98950af97c642ba663cedf198e3b02890cec11dbe44827b0cec11e8a3d841178e40a73b4e748ff54c3a98647faa9acedf2a6a51c2aa2cedf2a8938ce7198ec0a27f44fc79152e79dbe4b9a8f6cedf23d93e3676f8f8d1d8132a6654928aa9fb53f47605523aa463b0275ccca91d7147ce76f91f29fe32f8c7f84ee59dbe3b92965cedf25953d2e6548f4a9dfb3b7c77e4ff39fe6))) (q (q (ReplayFast.packedGroup 6 0x2eec8878d95179e39625f8d1fb17e247cc986933f260a2fdc7f992c518462eea94bd2971df9514671e94511dfa31144fc92fb248238ec82992f325d626249f28e469c7738ec4fc8c94a98f4c34a288efd185e531c0058f3128ca45029ccc0b518fe379c3cc939923c629bc667821aa5d74bac6238a6f03ae51947bd9349082d44d66f39135261a30bc96592e71b8a301c77e52cb9bce44d496591f32ae64cfc7578cc51df9301e8f989f9180e3d2c3df8e5d208137168f98de71b8a1e642cc8cb728ca4dac8a091fc998b4c3447891f3187a33146038bc71d723d2c72994c723de39c44ab826928793abe61794c700163cc4a329140978f276c5e34cb798fe32dc4048f311d5e39fc0058013244e4cf477190e914e65312863cee5218e3bb47d5915f295e4d5475f8c411e1638f46f387992abe3af47a581d719ba123c4fb88091d5e44ac27c8f2d1a363c4c0c88df69e173c2c77e4c41a95e3104ab9515f9dca431c7d5915f1ce652047398ebf23e63b948638fab1bce399463f87991d7a29bc74f4e659ce6457c71e91fb1dca1a547a38ecb218e3eac65b8de71b8a4c3471d95731cca3b9434a8f471d962f3473d94651012395475b87c321f64a249624e659fe64c147328b431cf6075c53794651012105c7988eaf1caa253475b87c3176a30849f093491ef64d4aa40cefd1d7e38f48fd8ee50d2a3d1c76591f31bce4a5cab98c7f290238f494b95731bce3af45378f17261a39d483592c501364e0a78bd2bb12763c5c7e154819fe6368495d893b1e2e520466e913aa6ab37146f394af26aa202471e930d1d12310477e9573005653429aaccb7261a4d5472a8ce9194e314cacb94b51859310671e930d1882071c9f0847b270652d461654afa95e3bf4785d30d1d121f443678c2ca95f3b9434a8f471d9652bc75f8ebd28ca3cc400594c6a95f00ac6f39135196e3714a578f0b26361e6490b8f3100164cf46538ce999d2380c6574f0b80563c2c798800b298d44ee89d8b9c9b434c3457f8ee50d2a368425a8fcd213a38e46c3909f1c1a101c82c8ea8976b2ed4657913319ee49e4509926ea60b55cc5f891f3257651e49824e7b9d7a3afa739d15f1dca431c7d58e7322be3b948638fab1cf647cc0158ceb1c7a1a547a38ecb17e232dc6f38dc5261a3e4c6648ebc9f273e4c99f94b71686202420b8f311d5e39549178bb5195e48147bf894d23de43a48998dcd1d72340c6848c8524f2429c5a890251d5139ce77e91f319d638f48fd8ee50d2a3d1c7658cb71bce4c3457f92972ae631fc73992bb1b4212d484e8d871b1a45ecaaa930d1cea41ac962809b270555567f9909f080e55547544e739bce371449d8e731e2e520294bd297261951e65fb9479258939ee8f9870b005633ac6f3859918fe1e6490b88091cf644c472a922f240a48f4408515f9dca431c7d5915f1dfa36bc75f91f3196e379c6e2930d26722024798800b267a489c2ee8ca719da44dc63f8e532ae54ce66d78ebf26724c3457f91fb1dca1a546f391351d9a3d1c76591f31c76548c9868aff1b5e3afc77286951bce44d47668f471d9647cc65b8e3b20262bfc1ee9500a027404c63f94c71ea645046b78a6f184233b47e1924b21d24aec75b8e7523864b126b7cd6f1dca1a547a38ecb1b8a4c3400587f7172a45048e58bb5195e415c8dc8a6f0bba36346a18fc31d524aec6ca8d631cea12d484f92c520c61c5c6119112aa473fcc7299013298e10247a991412a4629bc66d8cd9184233b47e1924b21d24aec75b85cb207e460c8e18ea904ba4b145c2913f263e169c88c55239dca1a547a38ecb196e379c6e2930d0fee10248a08caf14de37347e19523257636545c284b5080e427c6ba8d6120e64b12729caff07ba5402835cd6320d554067299500a673379c89a91f3196e37148fd94af1d7a4ce472d8f31194e002c6769227195e177470291371d722f6463f957319860f747d68ff29b5f3b9434a8daf1d524c346f38cb7227a3344a63513d99923af457f8d9523e633ac6f39135196e371471d94af195e48146c68e031d7244f429a85cb267a418c0058409213a38e44448f3127fa44fc90a91ef13a63f42a57cde710121fdca574daf996e379c6d78cd128c5457e77290c71f56379c89a86951e8e3b2c5f8915f23e6379c0158e6923e620247988eaf245e002c99e90e89cd3485ca5b87992609457e8af8ea91d7e3b948638fab1bce44d48f98cb71b8a4c3475e81d714de519472d88091e6239fc653894d001633b49138bb5195e39a486c8ddb1c0a4cfc6428f351d722d0c8448eb716a2276c812d13f181240928afcdaf05ae457c0054e89988221ac57f92f29c8f170c25b8e46a52f2bfc94b506b9b4212d4835530da61a3a2478e902d9b2e40b41179409185b30b49d79116a61b3c749868e889e3b3c747c64e899dca3c748638fab1dda3a2471e8695265e48e477290c71f5637bc76d8e3d1dca1a547a38ecb252a4ef491b92c514ee2f3c8514edb9db655ca91ccf471d963aa46f08edb2ae64a549de9239246e4b140a18133179e4f6c95e8c5b297542ee7e1893b1e2f3cc473f8f17129a004c85d4edb9c7a4cbc77286951e8e3aa476582d7253a4aec7e1893b1e6239fc78b894d002642ea91dcc4110d64bca744cf1d1dca431c7768fab1d1248ec76d8ee51e3a431c7d5953b230e) (ReplayFast.packedGroup 4 0x3074aa28f471fa63b2c6cc8d3a991b323464794f317ea43b440491b921aa2ec4aa28efd296e075c0158cce9dfb3bf48f98c8f23da2ec4aa28bd11fe23a828f9d1f324ce4b148f68527291a4ef2962cee5235e4b127f8cee5235d551664695451fe21a549c290cea4cf53cc6de9266a91b52348f6d4f31dca1a548f68df31c264454a614df39dda47b4a798df31bce43b4404933b1fb64dac90a8efd1c6a410471e923aa08353cc99d800b208147b6a7991ed258d37ce6468c8f1be653cc8f98c812676002c8dc8de7261a522c6768fa721cd3f6e6f3800b087e3f6a986d4f31bce4cec00585dd1fb52fd65fa94f2991b3234a794df39be653ca647cc8f29e753cc98690c71b3e4c82a79d0c701864c32863d30d218e04b477694f3265e431aa79d0c7261a04b486394f32ae54cbe7728695265e3aa47a38de105ae3b2c94e90bb257534ee69d92c5252a2f3ca2454f3a61a3b9434a94f31e8e3b2a863d0c71dda3e3489a94c728a24c3289ad1f3226a4a5c71e8c7f261a36a461791fb1dca1a544fc92fb187a414c97988211e9602d49cc8efd1bba11247f9909d1b42365495d8eab1276534a94bd1352ae638f494b8ee50d2a3d1c76591352ae638f49868da91ae227e497d8c3d20a649049798bc706ce2fc45a192eb1c8e4aa46d295131d52)) (q (ReplayFast.packedGroup 1 0x365c8f64c8f991e3bb48f694f3257647a45fa92c4a9e753cc87688092676253436b8ded1f8624ec16b92de991f3bb46478bf523da3b9434a8c8d1762) (ReplayFast.packedGroup 0 0x365c8f6902d262e48c2816d1ed205a323a98bd1ed191e02fc98b4d97991e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180050000004000060440000000040401800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180050000004000060440000000040401800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,48,58,66,102,106,113,114,134,160,162,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b24,b29,b33,b51,b53,b56,b57,b67,b80,b81,b87,b88,b93,b117,b120,b121]) rfl
