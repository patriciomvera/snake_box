import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 112707257376845)) (.fork (leaf 140204578660475) (leaf 72019286777859))) (.fork (.fork (leaf 42334217805837) (leaf 80823165411331)) (.fork (leaf 141304358772929) (leaf 4358443)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 440690401997)) (.fork (leaf 112711552868493) (leaf 140204444672215))) (.fork (.fork (leaf 53565813) (leaf 125906229502117)) (.fork (leaf 120407194820635) (leaf 54499815))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4301323)) (.fork (leaf 4374813) (leaf 466060649233))) (.fork (.fork (leaf 58384741) (leaf 64328208916533)) (.fork (leaf 55253571) (leaf 4465183)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 1208304440598833875863278518376)) (.fork (leaf 871577492225609516479488393248) (leaf 625))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 53328528793617)) (leaf 114912858317001)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 31339772813337)) (.fork (leaf 443643552467) (leaf 123709085573325))) (.fork (.fork (leaf 128108608430249) (leaf 112711552966797)) (.fork (leaf 99509627953173) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 4325717)) (.fork (leaf 4555177) (leaf 119311307448473))) (.fork (.fork (leaf 58384665) (leaf 59930430972003)) (.fork (leaf 51944013910) (leaf 138003542139035))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 35737416605713)) (.fork (leaf 631) (leaf 55237185))) (.fork (.fork (leaf 109411004637315) (leaf 41743278143)) (.fork (leaf 4555181) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 136903761928345)) (.fork (leaf 56531679) (leaf 53331750395921))) (.fork (.fork (leaf 4530727) (leaf 455858856691)) (leaf 4456953)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 473980461859)) (.fork (leaf 112707257344069) (leaf 53385567))) (.fork (.fork (leaf 16079800114231795843) (leaf 478410187567)) (.fork (leaf 58186665) (leaf 5021876)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 56859399)) (.fork (leaf 56908557) (leaf 118209782145159))) (.fork (.fork (leaf 120407060602907) (leaf 29140078338053)) (.fork (leaf 114912724066449) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 24740957888517)) (.fork (leaf 4358441) (leaf 26))) (.fork (.fork (leaf 49796268086) (leaf 792339658304644129070137147424)) (.fork (leaf 70926620958785) (leaf 125909316690019)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4211015)) (.fork (leaf 437603017411) (leaf 16084304263614980227))) (.fork (.fork (leaf 4276505) (leaf 54155709)) (leaf 134705544077493)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1129071441495734758279361364040)) (.fork (leaf 53823291506) (leaf 43891023967))) (.fork (.fork (leaf 52228882915343) (leaf 4243813)) (.fork (leaf 137997233119347) (leaf 4555261)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 139103053717709)) (.fork (leaf 4276533) (leaf 123709085556937))) (.fork (.fork (leaf 92918464454791) (leaf 50467438656)) (.fork (leaf 822024830477183337389646970892) (leaf 4456849))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 476799378221)) (.fork (leaf 4538777) (leaf 4243717))) (.fork (.fork (leaf 35738356211743) (leaf 4587991)) (.fork (leaf 4530727) (leaf 51129505521691)))) (.fork (.fork (.fork (leaf 4563499) (leaf 100615582834823)) (.fork (leaf 940910596906454227163330347068) (leaf 30239724216359))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4342045)) (leaf 4571537)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 136901614280857)) (.fork (leaf 50601672770) (leaf 4391293))) (.fork (.fork (leaf 53330676293657) (leaf 4227345)) (.fork (leaf 139100905971885) (leaf 58384737)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 68725718491165)) (.fork (leaf 99517816021045) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 107211712913411) (leaf 55810695)) (.fork (leaf 4260161) (leaf 70926889590881))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4407803)) (.fork (leaf 464449839883) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 136904298930389)) (.fork (leaf 35736342749201) (leaf 464584073995)))) (.fork (.fork (.fork (leaf 54139323) (leaf 475322802985)) (.fork (leaf 1059748007188411278803332268172) (leaf 130306155323469))) (.fork (.fork (leaf 70927023349823) (leaf 26941189365801)) (leaf 55958169)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 67626341195803)) (.fork (leaf 4489725) (leaf 85214097530899))) (.fork (.fork (leaf 94018647187587) (leaf 134702322065461)) (.fork (leaf 464718308107) (leaf 46173003905)))) (.fork (.fork (.fork (leaf 4407763) (leaf 452771472107)) (.fork (leaf 55530505150469) (leaf 14844950634499))) (.fork (.fork (leaf 51407077454) (leaf 226)) (.fork (leaf 110512261111943) (leaf 4489665))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 56351433)) (.fork (leaf 68727597867061) (leaf 52642485))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4334095)) (.fork (leaf 35737953542169) (leaf 66528305913909)))) (.fork (.fork (.fork (leaf 56679153) (leaf 47245819920)) (.fork (leaf 792339658304644129070137081888) (leaf 136904835915945))) (.fork (.fork (leaf 99515801968661) (leaf 66524816023605)) (leaf 95115071070253)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4473301)) (.fork (leaf 141304358969569) (leaf 4522393))) (.fork (.fork (leaf 54352341) (leaf 106115288703145)) (.fork (leaf 29140078370853) (leaf 35736342732825)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 55024167)) (.fork (leaf 935920755438411884356153589818) (leaf 97318390276241))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 38521659407)) (.fork (leaf 4522491) (leaf 473711993635))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 35736342700049)) (.fork (leaf 4588027) (leaf 124807791796355))) (.fork (.fork (leaf 134702591025205) (leaf 4243757)) (.fork (leaf 87420906365063) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 53746059)) (.fork (leaf 123709622493385) (leaf 140200686117047))) (.fork (.fork (leaf 136905641205941) (leaf 4465183)) (leaf 56892171)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 46440415236)) (.fork (leaf 123709890896077) (leaf 39058595863))) (.fork (.fork (leaf 48453926946) (leaf 4522489)) (.fork (leaf 4489643) (leaf 53762445)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 141304358969537)) (.fork (leaf 4432411) (leaf 4342039))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 134702322327605)) (leaf 4473241)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136904835915977)) (.fork (leaf 70927023611969) (leaf 136904835670185))) (.fork (.fork (leaf 135805190037703) (leaf 5014111)) (.fork (leaf 136904298930377) (leaf 4260113)))) (.fork (.fork (.fork (leaf 4489723) (leaf 66528306044981)) (.fork (leaf 615) (leaf 56875785))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4292929)) (leaf 4358453)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 85218258313243)) (.fork (leaf 70926889607261) (leaf 4555259))) (.fork (.fork (leaf 110511187370119) (leaf 4571545)) (.fork (leaf 68726792233005) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4407735) (leaf 136905641074869)) (.fork (leaf 4211023) (leaf 76424849481731))) (.fork (.fork (leaf 4325683) (leaf 4260121)) (.fork (leaf 4407743) (leaf 7129))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 72018749874179)) (.fork (leaf 906244044492249402425136169038) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4571561) (leaf 470624609051)) (.fork (leaf 965653078595662189055595044870) (leaf 4506057)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4342113)) (.fork (leaf 35738356211759) (leaf 53221707))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4538781)) (leaf 4399639)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 470758843163)) (.fork (leaf 4235779) (leaf 478275953455))) (.fork (.fork (leaf 70925010280529) (leaf 57826173)) (.fork (leaf 4587977) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 154) (leaf 18144022437911)) (.fork (leaf 4243835) (leaf 4243741))) (.fork (.fork (leaf 4292909) (leaf 54893079)) (.fork (leaf 454248047345) (leaf 112705378295877))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4260225)) (.fork (leaf 437334549187) (leaf 4374837))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53188935)) (.fork (leaf 693292364427837485998026178568) (leaf 437468783299)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4473289)) (.fork (leaf 1104319288879598739917588643902) (leaf 4342041))) (.fork (.fork (leaf 4440475) (leaf 1084492905179650891422031331382)) (leaf 250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4440493)) (.fork (leaf 57105189) (leaf 53332555735117))) (.fork (.fork (leaf 56367819) (leaf 747768376060085868192602603534)) (.fork (leaf 645) (leaf 4505991)))) (.fork (.fork (.fork (leaf 4260207) (leaf 57731139264581)) (.fork (leaf 55073325) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 4374801) (leaf 472235418401)) (.fork (leaf 58384685) (leaf 33538661785629))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 110510650499207)) (.fork (leaf 137997098901619) (leaf 139105067032699))) (.fork (.fork (leaf 4538769) (leaf 732911281978507899821858521096)) (.fork (leaf 44532435656719) (leaf 737863646672391243276268879882)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 43085619283)) (.fork (leaf 1267728283084202655529647472768) (leaf 461630923525))) (.fork (.fork (leaf 55528894341157) (leaf 475188568873)) (leaf 4596271)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 87421577486363)) (.fork (leaf 31339638497305) (leaf 441898509007))) (.fork (.fork (leaf 17044108140551) (leaf 4424081)) (.fork (leaf 1247920940039705215139034103928) (leaf 643)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 53002939)) (.fork (leaf 91818818592899) (leaf 4440571))) (.fork (.fork (leaf 53330676293661) (leaf 116008879808643)) (.fork (leaf 469282267927) (leaf 4555257))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4325657)) (.fork (leaf 1188499817268455153417153937504) (leaf 4260143))) (.fork (.fork (leaf 53017886822) (leaf 1010224359954776731096469012504)) (.fork (leaf 53332555767885) (leaf 87421711769627)))) (.fork (.fork (.fork (leaf 4260137) (leaf 53401953)) (.fork (leaf 55401045) (leaf 4563499))) (.fork (.fork (leaf 137997233119323) (leaf 29139004497941)) (leaf 103915996749877)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 15 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 69823350956087)) (.fork (leaf 53008689) (leaf 42280214599))) (.fork (.fork (leaf 57285435) (leaf 1188499817268455153417690808416)) (.fork (leaf 54303183) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 4538755)) (.fork (leaf 101716972740661) (leaf 127007486189767))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 43354087511)) (.fork (leaf 448073278175) (leaf 136904835899561))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4268551)) (.fork (leaf 4325697) (leaf 4473337))) (.fork (.fork (leaf 4571585) (leaf 463107498759)) (.fork (leaf 57088803) (leaf 47380054034)))) (.fork (.fork (.fork (leaf 4506029) (leaf 4235779)) (.fork (leaf 455456154355) (leaf 105014032031887))) (.fork (.fork (leaf 58203051) (leaf 460154348287)) (leaf 653)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 136903762026697)) (.fork (leaf 127007083520135) (leaf 55974555))) (.fork (.fork (leaf 25841275035655) (leaf 466194883345)) (.fork (leaf 54876693) (leaf 58039191)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 69825498701855)) (.fork (leaf 4506001) (leaf 4538849))) (.fork (.fork (leaf 42334217707533) (leaf 4473299)) (.fork (leaf 53330676293649) (leaf 55531042086981))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 106115691372703)) (.fork (leaf 76425118900227) (leaf 4440477))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 57252663)) (.fork (leaf 114912455172233) (leaf 4489631)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1158778375661147563935220793428)) (.fork (leaf 1044890913106887354177939357734) (leaf 649))) (.fork (.fork (leaf 48051224604) (leaf 1138976170883411369896697168012)) (leaf 4596271)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 29 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 25839664226311)) (.fork (leaf 56187573) (leaf 140200686117023))) (.fork (.fork (leaf 476933612333) (leaf 44025258081)) (.fork (leaf 57645927) (leaf 57219891)))) (.fork (.fork (.fork (leaf 54860307) (leaf 172)) (.fork (leaf 4424105) (leaf 1267728283084220674327277469824))) (.fork (.fork (leaf 54663675) (leaf 4505987)) (.fork (leaf 4358525) (leaf 585))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 57269049)) (.fork (leaf 52212482138) (leaf 4588003))) (.fork (.fork (leaf 4325685) (leaf 55417431)) (.fork (leaf 136905775440087) (leaf 141304224768237)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 68725987057741)) (.fork (leaf 1129071441495703231432567619656) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 575) (leaf 118210990497927)) (leaf 990414901474535384244131266576)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 54680061)) (.fork (leaf 136904298930329) (leaf 78624276406403))) (.fork (.fork (leaf 450892194535) (leaf 58384765)) (.fork (leaf 4440531) (leaf 57629541)))) (.fork (.fork (.fork (leaf 4276485) (leaf 4456919)) (.fork (leaf 85214231748619) (leaf 454113813233))) (.fork (.fork (leaf 4210971) (leaf 4407687)) (leaf 1188499817268446144018875940960)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 43488321625)) (.fork (leaf 16079734143533146123) (leaf 35738356146207))) (.fork (.fork (leaf 17043571204103) (leaf 113810124955783)) (.fork (leaf 4325661) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 51809779796) (leaf 141303956119745)) (.fork (leaf 434515632827) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 44) (leaf 4309289)) (leaf 91819355463811)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 70926889394241)) (.fork (leaf 4522451) (leaf 95118829920301))) (.fork (.fork (leaf 42145980485) (leaf 18143888236557)) (.fork (leaf 35737416605737) (leaf 137996964618331)))) (.fork (.fork (.fork (leaf 55794309) (leaf 827006209390692394298373619726)) (.fork (leaf 53959077) (leaf 57990033))) (.fork (.fork (leaf 67626206978075) (leaf 476665144109)) (.fork (leaf 45631544647683) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 58384669)) (.fork (leaf 4456905) (leaf 47830836387863))) (.fork (.fork (leaf 122) (leaf 4571551)) (.fork (leaf 139103322218701) (leaf 18144022454287)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 1010224360840251973481186525208)) (.fork (leaf 665) (leaf 92919001325703))) (.fork (.fork (leaf 461496689413) (leaf 112706183602245)) (leaf 58383297)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53582199)) (.fork (leaf 58022805) (leaf 127004935774343))) (.fork (.fork (leaf 106115288719541) (leaf 442032743119)) (.fork (leaf 4497955) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 742796666782183246296282071052)) (.fork (leaf 140204713140347) (leaf 107212249784323))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 47782756376)) (.fork (leaf 87421443301511) (leaf 109410601984131))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 119311441764553)) (.fork (leaf 110511187435657) (leaf 40266702889))) (.fork (.fork (leaf 112706183635021) (leaf 84122371432583)) (.fork (leaf 4587989) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4440451)) (.fork (leaf 4309265) (leaf 58219437))) (.fork (.fork (leaf 34636696870935) (leaf 43433863553039)) (leaf 1049843277800734667185996464168)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 5 3 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 74225826193411)) (.fork (leaf 4571549) (leaf 67627683438643))) (.fork (.fork (leaf 4456857) (leaf 140204578693311)) (.fork (leaf 54494462076) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 4538825) (leaf 1109271653573446052925511303232)) (.fork (leaf 48856629288) (leaf 55630449))) (.fork (.fork (leaf 56548065) (leaf 139104933028021)) (.fork (leaf 4407719) (leaf 657))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 41877512257)) (.fork (leaf 123709085556881) (leaf 4407723))) (.fork (.fork (leaf 4506083) (leaf 4456929)) (.fork (leaf 56171187) (leaf 54843921)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 55777923)) (.fork (leaf 68727329169461) (leaf 4424089))) (.fork (.fork (leaf 647) (leaf 136905775440055)) (leaf 99513654485013)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(monoC true 12 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 139104127393965)) (.fork (leaf 641) (leaf 95118293082253))) (.fork (.fork (leaf 4538779) (leaf 1193447346517305449837751713954)) (.fork (leaf 48934106603603) (leaf 693292363247137775041065943048)))) (.fork (.fork (.fork (leaf 601) (leaf 4473223)) (.fork (leaf 138003407855771) (leaf 72019286745091))) (.fork (.fork (leaf 53205321) (leaf 128108474425541)) (.fork (leaf 122608365592731) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 141304358985919)) (.fork (leaf 53331750035473) (leaf 66526963769429))) (.fork (.fork (leaf 4440533) (leaf 950815326183454880137596502112)) (.fork (leaf 106114751766673) (leaf 1129071441495734758279226654792)))) (.fork (.fork (.fork (leaf 54696447) (leaf 110512261177481)) (.fork (leaf 4210967) (leaf 577))) (.fork (.fork (leaf 4292907) (leaf 56695539)) (leaf 452368769771)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 671)) (.fork (leaf 99516339658901) (leaf 100615985504407))) (.fork (.fork (leaf 114912723574861) (leaf 133)) (.fork (leaf 5014110) (leaf 72018481422339)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 38655893521)) (.fork (leaf 583) (leaf 4522453))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4473271)) (.fork (leaf 4588001) (leaf 85218258296859))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4309293)) (.fork (leaf 29138736029701) (leaf 451026428647))) (.fork (.fork (leaf 4292987) (leaf 1129071441200555326253214793800)) (.fork (leaf 4522397) (leaf 29139004465157)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4522493)) (.fork (leaf 100615985488007) (leaf 67627817787491))) (.fork (.fork (leaf 444985893593) (leaf 85218258280459)) (leaf 101717107974313)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4358451)) (.fork (leaf 693292364427837485998026178580) (leaf 16084238292916330507))) (.fork (.fork (leaf 53926305) (leaf 91818415939715)) (.fork (leaf 46732801122309) (leaf 443777786579)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 14844413698051)) (.fork (leaf 4473315) (leaf 46574649350))) (.fork (.fork (leaf 453979579121) (leaf 4506027)) (.fork (leaf 436126442177) (leaf 49259331630))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 673482905652448238364382052360)) (.fork (leaf 4227417) (leaf 35736342749209))) (.fork (.fork (leaf 136901614280873) (leaf 87421577519247)) (.fork (leaf 140202833862815) (leaf 4292941)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4358465)) (.fork (leaf 54532587) (leaf 4571575))) (.fork (.fork (leaf 64328477483107) (leaf 140202699579599)) (leaf 4325755)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 455590388467)) (.fork (leaf 35737416622125) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 100616656707719) (leaf 871577492225609515379708264480)) (.fork (leaf 4506061) (leaf 112707257475149)))) (.fork (.fork (.fork (leaf 4399639) (leaf 4309291)) (.fork (leaf 4497955) (leaf 67626072694811))) (.fork (.fork (leaf 4489697) (leaf 99513654517813)) (.fork (leaf 1158785629363639204299945443412) (leaf 103916265447477))))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 121510062301261)) (.fork (leaf 1158785629363652716749034520660) (leaf 50064736314))) (.fork (.fork (leaf 40132468775) (leaf 4260119)) (.fork (leaf 443509318355) (leaf 58384705)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 471966950177)) (.fork (leaf 80823433846787) (leaf 4260159))) (.fork (.fork (leaf 57662313) (leaf 693292364427837482149534138376)) (leaf 30238650343447)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 792339655980340863884071403552)) (.fork (leaf 57613155) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4456873)) (.fork (leaf 95111849811981) (leaf 4440525)))) (.fork (.fork (.fork (leaf 4489629) (leaf 26941189365777)) (.fork (leaf 1163737994057491022556762914902) (leaf 114912724066501))) (.fork (.fork (leaf 141304224751841) (leaf 123709890863261)) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 55827081)) (.fork (leaf 85214097530891) (leaf 56154801))) (.fork (.fork (leaf 55614063) (leaf 787387293610801321311109300254)) (.fork (leaf 955748349207967563039883952259) (leaf 1105924)))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 470356140827)) (.fork (leaf 139103053652125) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 58384725) (leaf 54712833)) (leaf 123709890928845)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 56138415)) (.fork (leaf 117111747322053) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 435992208065) (leaf 56498907)) (.fork (leaf 1010224360840251973481320841240) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 472369652513)) (.fork (leaf 473577759523) (leaf 4489645))) (.fork (.fork (leaf 123709622493337) (leaf 54628696190)) (.fork (leaf 46843117578) (leaf 53332287348761))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 97318390243373)) (.fork (leaf 120406926319643) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 95111044505613) (leaf 4276531)) (.fork (leaf 52822711) (leaf 120406926254107)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 681)) (.fork (leaf 473846227747) (leaf 53328528744465))) (.fork (.fork (leaf 124802288099427) (leaf 4342021)) (leaf 85214231765019)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 106114751766697)) (.fork (leaf 53332690018391) (leaf 48934106603545))) (.fork (.fork (leaf 43756789853) (leaf 39192829977)) (.fork (leaf 1015176725534081272640691126410) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4440491) (leaf 117110136316053)) (.fork (leaf 4555201) (leaf 87421577420827))) (.fork (.fork (leaf 4276503) (leaf 4211027)) (.fork (leaf 629) (leaf 56924943))))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4506089)) (.fork (leaf 121509793800269) (leaf 109411541508227))) (.fork (.fork (leaf 57056031) (leaf 53328528777233)) (.fork (leaf 639) (leaf 112713163448397)))) (.fork (.fork (.fork (leaf 4292893) (leaf 56711925)) (.fork (leaf 80814775779332) (leaf 15971647750865510403))) (.fork (.fork (leaf 464852542219) (leaf 42951385169)) (leaf 1054795642494563965795006758954)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 34637770743823)) (.fork (leaf 4374789) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 55990941)) (.fork (leaf 53778831) (leaf 53025075)))) (.fork (.fork (.fork (leaf 56728311) (leaf 48185458718)) (.fork (leaf 95111849812011) (leaf 438945358537))) (.fork (.fork (leaf 7194383321030331514884) (leaf 51132995575837)) (.fork (leaf 130304007577645) (leaf 53975463))))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 435857973953)) (.fork (leaf 58384693) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 55220799) (leaf 58384657)) (.fork (leaf 69823350956063) (leaf 137997098901595)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 66524279119913)) (.fork (leaf 4243763) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 4587981) (leaf 4571565)) (leaf 52231030431771)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 2 2 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 125909315919971)) (.fork (leaf 128106594902153) (leaf 30239321546759))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 139105066262651)) (.fork (leaf 98) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 52828443) (leaf 18143888220177)) (.fork (leaf 57039645) (leaf 4358445))) (.fork (.fork (leaf 469013799703) (leaf 452637237995)) (.fork (leaf 141304224555201) (leaf 4473257))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 15976151900248694787)) (.fork (leaf 58399683) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 56335047)) (.fork (leaf 4456961) (leaf 56515293)))) (.fork (.fork (.fork (leaf 58384681) (leaf 130305886822477)) (.fork (leaf 24740152582149) (leaf 34636696870927))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4456895)) (leaf 599)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 140204444672231)) (.fork (leaf 53330676293663) (leaf 92919001391241))) (.fork (.fork (leaf 4325659) (leaf 54483429)) (.fork (leaf 99517413531813) (leaf 117110136348821)))) (.fork (.fork (.fork (leaf 4473219) (leaf 52228882915351)) (.fork (leaf 83022322917507) (leaf 53286355050))) (.fork (.fork (leaf 130307497500845) (leaf 440556167885)) (.fork (leaf 4276521) (leaf 106115288703129))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 55433817)) (.fork (leaf 448207512287) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4391269) (leaf 4342033)) (.fork (leaf 4309253) (leaf 4374849)))) (.fork (.fork (.fork (leaf 4538837) (leaf 693292364427729395758477246472)) (.fork (leaf 35737953558581) (leaf 469148033815))) (.fork (.fork (leaf 141304358985951) (leaf 4292961)) (leaf 53942691)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4227357)) (.fork (leaf 66527500738601) (leaf 101717107974297))) (.fork (.fork (leaf 139104664330421) (leaf 4456897)) (.fork (leaf 4210987) (leaf 4268551)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 5021748)) (.fork (leaf 101716973494325) (leaf 447939044063))) (.fork (.fork (leaf 623) (leaf 124808731320451)) (.fork (leaf 67627683438675) (leaf 4407779))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 54335955)) (.fork (leaf 18143888236565) (leaf 57072417))) (.fork (.fork (leaf 44964896879) (leaf 26941055115281)) (.fork (leaf 439079592649) (leaf 99517815234611)))) (.fork (.fork (.fork (leaf 4227393) (leaf 128108608643239)) (.fork (leaf 72019286728707) (leaf 85221748859011))) (.fork (.fork (leaf 127008828317795) (leaf 123709622395033)) (leaf 4555235)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1084509830362490931463398277174)) (.fork (leaf 45636067449) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 70927023808577) (leaf 35738221977645)) (.fork (leaf 68725718556749) (leaf 4473303)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4571563)) (.fork (leaf 130) (leaf 4374835))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 112705109844037)) (.fork (leaf 121510330736837) (leaf 4227381))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 141304224751809)) (.fork (leaf 118208171548823) (leaf 85222151577731))) (.fork (.fork (leaf 138003407790235) (leaf 24740957921293)) (.fork (leaf 58006419) (leaf 34637770743847)))) (.fork (.fork (.fork (leaf 53598585) (leaf 4555265)) (.fork (leaf 86322065793051) (leaf 445120127705))) (.fork (.fork (leaf 99509896388629) (leaf 53689057392)) (leaf 55056939)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 732911280207620468745741565960)) (.fork (leaf 4432411) (leaf 51132727140421))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 70925010083873)) (.fork (leaf 124808194449539) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 698225385127853240133640929290)) (.fork (leaf 101716973658265) (leaf 42334217674757))) (.fork (.fork (leaf 4473321) (leaf 432904823479)) (leaf 445254361817)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 85221614641283)) (.fork (leaf 655) (leaf 443375084243))) (.fork (.fork (leaf 31339772813353) (leaf 54319569)) (.fork (leaf 136904835801289) (leaf 4407695)))) (.fork (.fork (.fork (leaf 55450203) (leaf 757673105447744466510940487698)) (.fork (leaf 35736342732817) (leaf 55040553))) (.fork (.fork (leaf 4555179) (leaf 137997233135739)) (leaf 18144022437905)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3c24e49818e1e23d24bfc4a711e925f610588f492f7142c1bd829e92f3150447b497785a623da4bac04111ed25ce3b488f692e313e447b496f84d223da4b6c8f7005607f2412c82511ed25ae47b851f03f925a639b88f692cf135c47b4965846a23da4b1c5e911ed25861b488f692bf036c47b495d884223da4adc17f11ed256616788f692af23d429488f692ab23d414688f692a718ec47b495191ee0f4c47a494f91ee077c47a494d91ee166c47a494b91ea0c8447b494991ee023447a494791ee1dbc47a494591ee07540fe494391ee16440fe4809901223da4a0c8f703d223d249fc32b11ed24f604c88f692771d2c47b4939849623da49bc5f511ed24d628581689267134c1e4840703861a8407e49039206037a498c5e1041124be008891985360ee2475c8eb11ce1e140178411044608c40e6811d0a2223ba48bc28310be217442c89170b1e1d3421187c3121613d448c83869257243c48483cf0c6a1ce404484230eca23ca496c68f09ce0f644918425063a24b4473878511d623140e6811d123e144412e88ef065208c41488411069a076c070892a925b088c163882f046124ae1da8174924719bc46289229253074c2c688b5117219da493c1b702e9249633789238d9e05d248fc8e70f0a212c42381cd023a1444476492192121fac3f487e312421fa43f1891703da221c445891f092d24863a68889111e07b424b85230111247e47d85230366247639c891b88461d9248cc6c505f9245e48482830112163c2918423092e1d9444881b311f52456379848b03e123ee38b88fb0f721eec355838700c60d1a47dc8e50cd202dc2df80630d561efc1c34913921e242448983cf0e72108c31a808911e61d940d9806311f60e1c3ee888b03d923ee26c83cf0e72108c044863511f5244e484890f0c6a0f3c04487e10fce24460f68887092d243e26c89098302243630881b30e2e242c48687bb0f7e2422486c90d041a1594308826503661d34031885b070d243605b83470cd223943dc86ab10aa215c1c3874d096a09942b2490b8f7a1f04484c77b11ca1aac483c5bf0cd1241611182c70639240e18b8283019215fc3c0843d013a1bfc057865a92030c5c449888d0f2e00b424088ff892e1f740f648fd85fa0e1a47dc49711e622443b283870366018a47cc1b500a123d638888f491ef12bc47ac579061523ce47987dd0fca07b4444874c91e7125c443888f03da1f7c3a648f18626210c2c348ef908a2124476c31311a6161a475c72d11d31b8c473c78504ed2396285843891c7144c1f248e188e60f9246fc1cf07c9237601983e491b71d741f248d983460f9246bc3e50402050a46ac3e50caa050a469c3e50546050a468c4330939233e0c7849c919b05e42d448cb89de16a2464c5b30b51231e29985a8918b16a40f78336918716a43a8833691830f940af80a4917f0f9415980a4917b0f9400b80a491770f943d080a4917316a42d7829e916f16a419f829e916b16a4055829e916716a432c829e91631c9424e48af86e61272456c699093922ae213849c91530b2424e48a7893a00c40fe48a5893a180c0fe48a3893a0e5c0fe48a1893a111c0fe489f8766029244ec6cd0149226e2b580a491330c9c0524897814a1d1c3284895814a091c3284893814a0e043284891814a1a9c328488f814a10d4328488d814a0644328488b814a0b7c3284889814a01243284887814a1dd43284885814a16d414f4883814a02b414f4881814a197c14f487f8a42127243ec281093921ee319849c90f30a7c09480a490ef0a7c37780a490eb0a7c23f80a490e702d414f48718cce0a7a437c3fd053d21b60b0829e90d70ad414f486980320a7a433c7a3053d2196295829e90c70a3c14f48618c7a0a7a42fc29f0d46000242ec29f0312000242dc29f05b6000242cc29f008a000242bc29f0a02000242ac29f04da0002429c205028521460a1853707c9213e14c8142909b050c38183e49097050c0fa83e49093050c19883e4908f050c3ab83e4908b050c12a83e49087050c2ff83e49083050c3098336907f050c1d78336907b050c365833690770c140fe483980de07f241bc495066d20d60f583369067168419b4831866e10dc2d4482f866e071c2d4482d8286038c328482b82861a6c3284829828610a432848278286060c32848258f2a07f2411c46103f920862b781fc903f0c0c0fe481d897607f240dc21b03f920662e481fc902f07f402e849c902b128c0fe481383fa0cec24e481183fa0fa424e480f83fa051c24e480d83fa0a5c24e480b83fa027c24e4809863207f2403c3d70ca12016098865090071bdc3284801891e19423ffc1e30ca11ff604886508ff71d0c32847f98ee219423fbc5030ca11fd613786508fe7194403680a48fe3194439080a48fdf12fc32847ed8ca2172c05247eb8ca2030405247e98ca2101405247e78ca20af405247e58ca2007c05247e38ca21e2c05247e18ca209ec05247df8ca218a405247dd8ca20f1c05247db8ca20e0c00047d98ca203ac00047d78ca21aa400047d5820207f23e9c6bf03f91f4622881fc8f9f06b40fe47cd8abe07f23e5c2f703f91f2600084ab0ca11f1e0008685053d1f160008413053d1f0e0008601053d1f0600086b3053d1efe0008445053d1ef600082ef053d1eee0008059053d1ee6000870b053d) (ReplayFast.packedGroup 6 0x2b9e30788fc91f320944e1881b12c60d4447c4ae5866a263c3824ae3937a183c56e4adf938625ac56f4ae18bb612940684adf8cd6258421d4add9306193c4fd891493fb2b344fe891494230a9c5088914943f273c45c88b314a21df450f817295b726ec1764ad9936a207420e811695af1af42d84ad587f62862569c1cd09912b4609086230e0d2b3e458849301da1912566c8b3116a0632565c9a9068623443444ac9847e1ebc4634ac782321caa52cc9c311621912498c29b0c99297e12e8a5f0326045410e802308f61a4c4988589125a2962482c8d3062624141184ac585c615a41264ac394e21862560c32d07192afe1ad89e3092d28564e188b1076e0d0c50a4a9582422a52537c68f084a29bc18e4a63865a298c1494abd85720212537c8d714dd2aee4bf86a1098529be5378843108a161c11889e5148f0b1c0e6822294df29bc5234ab98d42295255bc9770f65249e4938166956b0d7c18884710c4a23c2558c68f118a2ac40b34ab38bde1c8a558c82f04621e640ba873d155f15140db4aad8aee030a555c2250012213a554c66f07b12a9e45889c30c892a964e787b295471e640454aa187aa053254fc3a50b612a7649183d8953711a42e681a894d729ac3474a15877a28542494a998cb616dc1ef4a9781020c4c47384c8952b08b40234a938c4a0c42548c3c3039a088c1638230907f273c41f4a3f87e628fa51ec13d147928ee3578a3a94bb297400d48eb91d6121a487c1cb121d297e52f81e6948329041da4a8f8462177c1638594922f139414d819a95032a043414a4d8e7a1e641184a1d82f6113c1a082950b4a17ec17583bf143a2934110855d0846106c1048a1313e2245a546c2091517106c2ae4a89935223444d88689143208a4543c29b08312a1630c8a8386e2000a540c5870c4a160a41fc83d107e001253fc09314fb03c41504885939a221250eca1d121d29ee14d84e494df212446a88d70626161c537868e91df0f0c18884710c4a23ba476c35f062211c431288ec94f307842654a7785361c7a4f4c9e9046129d62ca85de94e708842914a47948e08c250fc5d90aa5289e4878a27121a287c2d14a7183c21d12537c9e5084a11c418e835f0a4929b62a2856c94d70c742124a1b94361bfa534c9a90d11287e47e8a1f052523f64c188fc94cf08840798a6580a611ba531c0f300a61b7a530c7490eed297e3d38a5d842a0434520ca4111d6076a52ac0830c5a295433d4a5b8a2e1622525ca4b08dd296628b82e114af11a41a94925924a190401b48e9858e23a40404a558daa03f41038a5094a70f542824a518ec223dc2764a4f8b4a17ea526c739079e0d6c36f8a4b80a6196c07985b707be0cb2524c32d01e6014a523c8d50626241634788e7120a109250eca1d0395221644288b9117e0522522c6ff148715fc04e843d0f012906070868e947f126451ec753033a28ee287830d121d28e63bd86aa946f278c1ad857f0f0210f404e86ff015e15740bd841b089e0d042db829507be169419685fb01e60bac029811908de1cac110802d0a460c5c39c80df084623cc362890b0e9a1d940d98a13041128d633d862c94670f540a24a31930604fa517c65b02a216dc3254a2b94561ee4355834712260d6c2bf8781087a027437f80af0cb528b642882f090cb0f8c43281f88ff7045c3fd81c49457239433480b712260d6c2bf8781087a027437f80af0cb528a64f8874c944f1ce41e7835b144b15fc32d8781015e10f437f809c944721541c34a218846163c0f64a1f839628763c0843d013a1bfc50dc0af0cb527ee4fd87b69433273c10386a112fe03ea50bc2a1142204ea50ac2a701e21ab247ec9a10c9d242e3e188fd121523ce14184f505a2108c39c858f0a4623ca509c85910ba23ea508c6f502a9283e43e88d10686094c2f64a07940e17b2506c29b0f6d282e0b2866d0e82154c1de4a098dea0a9a503c73b0bb21ec2502c3d507e1280e1218a018bb205ca4ffc5530d5a1d0437a866d054e05944c6849293fb13944fdc29b002127e61568371001527de3db829b0f51245e42f885d0e9a1f0c3f2890b070e245c17e88f30d8a148c4fa84f4923b1f743ef84970e9a148c48e49f58e72108a4f9c909079e0d6c09c49f18eca06ca487c1390cfe04ac48749ef862608c447389ed84460b1a4f5c9e50b0d27a60e68223058e0c74212868e93cf0d7c238831293cb1e1428848e791ce0472474c8e900f9278e31a890e92130224484490d8d2e24324f0c0790e51277e263821e93bb102c0b749db858600a24ecc7930a39275e13f863093ab0f3409349d38dda11f24e8c1d30b19273e18a8086939b1cd426a49cb8466179a4e4c36701b1271e130860c938b0e9c08149c38d82114a4e0c1af0ac126fe17c805e937b02cc33149bb87ee056a4dcc79d0a4d26de1458638936b1bcc24549b383ba166247ac3d111e926c609788f4935f121447a49ad83b223d24d5c59311e926a647a83090939269e47a8075093922c645888f4934b102447a49a382d623d24d0c2bf11e9267e01288f4933b1e3c47a499b8a3223d24ccc62f11e9265e1e588f4932b048c47a48f791ea16e447b499391ea02c447b499191ea0fd447b498f91ea056447b498d91ea0abc47b498b91ea004c47b498991ea1e6c47b498791ea0a2447b498591ea160424e498391ea)) (q (ReplayFast.packedGroup 6 0x13a41688106961f1d342748b0f14452ee62ec86b511b12ede2ec800f118d2ed62ec8415115122662ec81e511312ece2ec84e312f52ec62ec833c975f18245164bad8a7a28b25d5c14b109d2ea61f5884e974f05744a94ba58f3e254a5d1c25712a52e860d28814973f0e5440a4b9d81ce2c4a5cdc37d16252e662f88b12972f10bc5894b9588862c4a3f7c10f0fdd2e4e2e389349723015c49a4b8f81f223625c6c25911b12e2e1cc88d8971319744634b878d0e22a25c2c76d16c52e0e0998898970312344bd4b7f82ce1be25bec62d01052dee33083de96f30c5c06f4b778b4a093a487c781121d241e1d5890696eb1b14483c2fd120d2c364da84e5064600441ee4af1961a2bc250ac9d91429299e4de8a66943f276450f4ab393722aca570c9b915c11fee4da87fa939f27643be4abb93722aea55bc9cf156d2dce4e7800496e3276413a4b6f93721cca5b6c9b507b92dae4da86fc96d326d43244b6793b613025b2c9d303712d8e3f9861696c326d430d49bf937e1a525afc9bf083d2d764e7839a96b7269c0b24b59939e181a5abc9cf01f52d564e7825a96a727642864b5193b2187a5a7c9b9060d2d364dc8070969727641de4b4993b21df24e8c9d10ced2d1e4e882ba968b26e426147c58f8a0d125a1c9df01452d064ec8790967f26e40684b3d937208aa59dc9d902d92ce64ec82c0966f278416a4b3593c21a72599c9d90a352cc64ec8026965f26d40e24b2d9062191a595c9b50dad2ca64da83ba964f26d42354b25936a045a4e4c9c909052c8e4da813a920325ac48048e79162239a513c9c3144d2c4e4128b1291e326f44784aa7933a2a9a567c9c3159d23f64de88fc94a3273c5284ae593be2b924b6c9b9162124d64a18934945b25b45164aff93722bfa573c8ad15cd27964f282e6923722c44ce88e694cf20244b2878294f303f436a867a9597214445b88b3141e2b2c53c831a91e721444d481730832176414d852f0452239c45186889203270c02881c908752c664bf8b189223242c2118911044204e2545c9bf0bc92916522855d0cb605ec20d844f151624042db81b301be0f7c479832d14ce04e2480c65b120216dc48d85d096430a6c2c54b1f8cfa206c56f4b1d8376086451b4afb874219ec2a68576947314d43d882b90bb2194c20a88a910f2202c1f347bf90f20f9a511c4b5041a0d1c51187bf0f7628e2511ca2315f52b1e2d285fb05d62b1a51fca3f0cb52a3e1488328948b196c52289f2925724ac27d868e92571c7449547c78a0e27c60398a5f880e2bb61e484d311cb239417a8aec924703fc537ca6f124627a452f4a6f94de248a495c2b7092203a42838073080e0f24269813911ca0bd40ab86ff013a10f43c0857f06b624ac0d98a8b0cb628fc16682f491cb00ec2ae82cd11c928ae515855d0836217c1044a2b8272215c51548e5923a0822548c52515220d7a545ca130411217642e8a8b11c9217642e820891cb04e442a8a2a920f241c4724afd908a2bf42114845908a27c43e387bb109121163e189e50e9921263bd88fa93cb279442480a50da20a7a424c8490ca218ac052484980021b9c14f49e593ca21240008477053d2126328827d014927960528111053d249e40c89bd10121bc44ad843e9563277c0fb490b942606cc42f885d09ea1d94362890b0e99244e42c8afb12260d6c09c4b1b841e208c17488071635239e4e18492946f24742ae803b09a60f2420380730a0e223451b825d04921a3c47382230df22ac41af88c5124e15144f288490b0d27964f284710626211454748498d1e23144938545109208c416385950bbd2c6e2e086e1004d28de4438847062624742ae803b09a60f2420380730a0e212c32d8587146e279437c847106be2ac251bc88d111622242f982490eee09742bb87e9027219ec24b862d010628da58cc9cf117222cc07289af0c0d2ba64de8983136a2ba43244b1789520a524f4c84d1096211c4f44b158f7a1eec2848225037a1fba47fc9e10ae5242648481ec93c726e40e04b0d9062250c4a68b0c944f25ac063881b0331287642c8209083615744dc8139143a289c361829293e704e4449888d06b627cc4f188fe947b02bc51e4b138fe2062a588c575131a1c8a587c76508ad2c36323894b029e24d41e2821696171cbc2ac8814961311041c74b07871e11042fc4b058be61dda581c5950bbd2c062bb867a91e320240cf48e991d208c251ac0830aee28d2490c4e705c211a41a985170b12235c3e2820901aa04e42278a2b0aba106c041862d0cf615dc3bb874904ba2484478865a95ff0d944a584ce95cf26f45734afd8fc21f9c48880c90afe1e0421e809d0dfe02bc32d492388ba0d3414880970326045410e802308f61a4c2f085890412145c491835307b211a427382e095f702dc1a386690d561ee44724af9905e27a64f488ef920a27aa548c8ef15212bde2b482e295eb106c0d54af38f0215fa578c831137a250c3c180f50e5e19c4298893512a2191a478c5b70442246e1ef8a49949211ba433c77310ce10c2488c2830e72163c291891093db22c44e18644923f213448f89ed0461247642c8a2b027123ce44b88951126223414188f3123a1b140f6890b0b1e246c3a648e7839a239c4f288f095df26d406b85c10c3529160578a4495db28fc32d4aeb86e20ab2574c9fb0c9d) (ReplayFast.packedGroup 6 0x1f043e18906997b305c54c8a48997724b4170891d14be29e4644cc8914c132e640e80d7164d32de40e80d7165532d665988c5181a2a7a659c91d160a1f1c5808c8897b72f6c40583ed093e1efa557cb7f118a2aba658c891111e2eca4f4c9e908b932be26e8403175932b65ad8a209957222c444897a939b1f8c3f48a7312112dc61628c2691c329bc54c48e391c623845b84a0791262f5a464cc15157e2eec4438719121123060d888ad04a621f45098add122a188c43587b100222edc50688c11192243a460c9b5118222ec467887d04a6281c3244bc58f961e943fd4b65954a2dcc5b2833304d62f144e64b65954a2dcc1998b649953278c653c91918753296539890899470fec3588207031a29442ee888491cb305455f8887121124ce49988e4950b2a144f14c81982e3202650ca4d14d9327e0698aec993b258459f4c9b92be30a264cc12d18512c2e62680671615325e43f8c4696f727d45bd8a491442221c5394a21982e288264acc131441324660b8c9099272afc60a87dd121132464868c9117752c5e3de87c10ef62c5a648c7dd14e51f1e58287c716022df45224c8f92f22cb2646c7d3127e2e4255ac3c3156929065208c0a9917286c5214c8996fa31f24e8c5dd13a1321e5368c8598ba21345264c83982e1fa43f18c81977624344438a7298ff1fa455f87e3110e30544844c7d82f62a342278c7b9496318263cc97d168931de4858bb698df31bc4f74c6b8fc6242463587e9182628844858a5b14e6113c5254c7598d61fa46098bbb177a29cc4858c699492296c6344c739102220c4f14c7195a62a5c637c8d313d531b61a888e914e9216e5378a9914921fa43f189f518bf317c5394b0f961e216c27484f5020d216e42b885b11f531ae4918ac698d3113c54c4c67919e28e2632c35907462b8e5b4892f13c523f64be88ad10fe23f4571853b08b6311a631c99b183531863f487e31221317e60b8887144131764258847078623b262dcc5b0fd61fa43f18c1714e622444478887109228845144c5b8fd61f8c4fa890911162224514884894171fc44d38a0a9637270c4ec8b1a93ff270c45889fe95bf11644da882315be2b1430d4add915a26f456e4b75809e0e1c355874d05a22dd2483c04f070e1aac274803d120d2b8e45689a115c531664b589c3058a10ea54ac3a9152929a6405856909361d524a3c9470882151c27f485190a203c43988a6898af0dc42d587be98ab251c04d869f09fd314e4a38727085613fa628c80b0e4e1c043aa4b5b8fe20fb41098b5a989f0ae432987be989b202c266832f0ea9312e4a3844d05ae13fa624c5d9014e1efa623c7f10bb219b45ad4b2d928a05045964c45928e061427f4c43901607cc3aa4c4190a201fc5344c3f86721efa61ec7f10b8a2d6a61dc7f101762d6a61cc7f106962d6a588c9b90ac60e8c5884a17915a26f44d1887d130626d427983910cf2285c0fc4ad1930626f41d48ad0951321442588a8893bb27741224c37901226f42aa4c35901226f43c14c33938e05da4e0c9c10af51f5e4db87d70cad30c64b589c30aa130be4b589c300a130b64b589c305d130ae40489bd0f0530a640489bd087d309e4b589c3033130964b589c30875308e4e188b10df530864e082e4983f270c4588136983b26cc43b86dc9837260c4de864e946326f45184a65930626f43834865937a260c432490f937a260c0fc47db937a260c1f149cd939a1f6c3ac4b17809e0e1c35584f516e928f632d8a3d02a1248e32d8923162d2b063d582931582243a5bbc7ab16ee2992579c7ab15822bca51dc7ab013a28ea527c293149e0bac1df4c198526243c04e843c94e704e45398496957f2afc09c4ac7958e04e260bc13904420a0a60ac13906b60f3a486c1ed0b46163c4864a3f83da120406f4aa384622a8c2ef492b8462177c495828709b5291e5238230955b08c4143823a93e309741d089f10e92012a52ec25d006e29741944a8f84ba0d345474a6194c209723e3c7c70492097252fca5f038603f2576c1a9155a2bb257ac2090b622bd451f4a5b8412296c06a4c13805a125a540ca8106252a4e040858715261752569cad3010130462a683a0955f1a3c557817491d71a3c2ef88eb084929b6536868e981f1a3c0218068981b1b3c0ba4a41948205d2605c037069a14b254fc0370cde1902537ca6f153d20562b4844b102924d62b4834f126930262b485fc92a711041588952980f110405e8934980b11040e84c038882069a46cc0f10c0a2362463c0f107de231a454c0f106c222a2600c0f109bd2ffe07887b497fb0dc40a988c697f70dc406688a88f8b0dc438a87c492f70dc42ce897a97f30dc42334bf786e20c6a5fac29b0556231a5f9c29b09661f125f8c29b011e25ea5f7c29b037d2fb614d85ac97d7026c33289529627026c1208b1297d3026c10b893497cf026c3a74be5813606525f1c72707f2254a5f0c7270d6e2052516c727073a28b25efc72709d52f76393825097b70fb42eb88a896c70fb42a18b6297b30fb43754bd78572112446c4bd5857216f43e24bd3857202a25e8c2b907092f3e15c8392979b0ae43bf4bcb899a0a125e4c4cd09a12f1e26682f2978b13342d3484f889a0a944274bc3889a00544a94bc1889a1a945894bbf889a19c449a4bbd8b460c5c1b74bbb8b461ce44864a238e9a))) (q (q (ReplayFast.packedGroup 6 0x221c48589f51982208c2ab8b2e9983321466088ed149229cc57c8b1a9a3b34144438a6f121627d44898a91123e32743ad8a4914e634743e48c6f18da2bca3e4c87f1396341448f8887121627d464e8a4914e6305c54881a1116e22cc3e488eb19ca32d268ec91f1a0a32745248a9114de22dc4598d1d19fa21ec637839112ee32bc4be881716b623a40eb8d0f19c53476682891f110e242c4fa8c9d149229cc60b8a91034222dc4598d1d10f623ac65a825319c91f26443890b13ea247c6828c9d149229cc54887f119e21f244834caf93b21fc44468d0514de2c2c67b49779522223417d871313de32ec41d8976902f25f45488d05111a22dc4598b5b03ae0d8c2f68b19102e234465d89ef12ef25dc6574c6f948e09e42018c6e99fb221c48589f5123e341464e8a4914e62a443f88cf10f92241a672c5bb19ca23a467e8bbd1596258c43d875b03422234682883b003a25bc5d68c31063e1ffc65d89811416274c57f4acb93de283c56581d711ee2d6a67ec91f152206846828c9d1492305c443890b13ea29cc43d82530b763394474888d116e22cc4be8a0b16b6061c0eb8cbb141e17b44b989ef102e007467e4ce58b76094c43d888d1a0a242c6908bbd12c233946888a0b169632ec4c688f712821ab45588b3f15962364340862713e133964e98ce49a4325f411e8a0a9a3f207c4af89009a3b221c48589f5123e341464e8a4914e62a442ab87f119e2241c4118c4c9a3726346234cc3948e12e422f8cc296730d5c4f54807900e2ce2671cce30bd9346648c8c789a2326043898d111a2f2d6c1b14d15941230f2689c5e31655304e6098b789a1f137441d87891a1d344645c88b3130226bc5ac4d0b9a16291a687c96f17593436502838a90a326c4428496992162ef449b8968920b206c4824d0b843206ec6614ce799ce28ba679c7d519e53366483881d19b2241a558ca0b169623dc0cd8931156134264ff8b4a9a0f17bc13189fc9a0b23ac54e4d019a02291a681caa116b626344734d0186020edc661496992d22cfa67fca71031933f618f8bac99f72fdc61c4cf986020edc51b4a2d9336239a673c92714c5204640e894981ae2d8240ac7e31532113c0bd8b7d1602298446a881499db1f9c3f28ced15fe24e44a4481591ae205264ecccb10a533963f387e519ca065c49c8c9c9913305c5de491d89ce0b8448e8aed1536322267bc90b182e2ef44b0891118c233dc4038c2f18622d0440883570ffe031426285cf1556301426e8ce7145933de0778bdf098a2d0459984ad09ba2aaa403c90b182e24445de880712c230c267ac81b12c230ba679c93d0b2e2e52663c9af019e2ffc5a1485b86ea2a92677c88d19dd29be48e890b14de2b5c42d817b16fa2c04530888d198d33c6563879716f228fc60b888d110e29246098cef8fd2214a676c965167d33ae49b892c99d329fc2a54ce792a22cf2670cce1167d339609a8afe99c723444f74cb999722442670c96911d1252609a8196920b258c4808c2f13d6007448248ef9126214e5308a991602113c5be817a942727541fd8b95127a297a65fcb79153232fa66ec913116a22cc0c684310ec6276c66e4ccf8eb6208c3e68ccf185d217e5358a910eb6291c3ef890b10be284c5bc8bbd144624dc4b088230f9a2e54617890110a623ba66fc12516fa05ec2278cdf15221d6c54c8a491291337e6598a75155d25264e189d31216305c5de8961017e25246174cdd94c6257c61547c98eb6155c41187cf16c2200c3e48c25178a2ca64a58b90901f23dc5a14ac792462b1a3e4c7c910be21643f2817d16e92c9e593880f1651336e6598aaf152232145358a99153a113c0bd8b7d1602298446a88d7156933663e68b2e99af122466ac9370faa2e52669c83b175933464b280f7103230a4096819712721f4c1548b90999f252c5ca4ccd985e207c54c8a629997235c46a8cc9948e330e66189ee98f7242c47089f4998f331c4498c7b14c1331e48589f515322924470ca730fba2882661c84313d533163ee8c1294cf2064533492d8faa1cfc5ca4c6d903619f46164815880609e44f589e69617242c60b8911177a2c2c63089d3017e01ac4a48cb3155e247448988b911662054489891d14d62a443ad8c6d14d62a4407b892d05c2244c45a88b911662df45808a7914c229443458a71198a0db4279843113b6299c5318cc311c133161c88acc98db05ec2278ad715322c7c5794815953a20bc5308cbb149a2c045288b7d0d1605ec538844f15ae2a644b0881515ee276c5338a630cf22b4c63683c30eb630ba585c8eb196925264a488eb15392526630891d122622d445c88b314c232ec5808a5116fa1a2c0bd8a71089e2b5c54c881f14c60e44279818c95ef22d445982dd06da10c240ac0f7161223b42fc8c2e989b1f3c3fd4b1b8fce1f3c411896b16361f9c3f287cf104625ac401880502fa30b40cb80ef049a2f7c4a18c4d102a131457b4b1b965614242a7877917ca2f7c03b8c2f1636252438d8b0a95ef1c6c5984af999662abc52688230fe2244457c80d70cfa23b4616824d15ee2c9a476c3c3080609e44764af98aae208c06b8b269987330c54e87090eb630b41ab88071662137457c4cc3953a100c13c8af8998322345488a6b15322a7451ac44f14c228d40bd4cbf9492305a483c85f142621643e0ca230f7a) (ReplayFast.packedGroup 6 0x242c4fa89131492305c53984f314c633ec6768bbc99f7098c47648db91ba34146598aaf11b6327453a48db8f9223b4457887b11b6341457c890b13ea244c5248c1714e62ef43f287e719f633445314cfb90f61f2445788b11306266c2798acf122a28dc4688a3891bb0e4447648db8f92246c3e488b7116625f44ce8acf146e236c46e8cfb0bd9299e4b28c2899db33b453389d313b62bda476cd0519e223b464a86e1120d33c65bc8cf1198a305c3f188ef149132566598aaf192a155c5488a74992b341464a8cc110a6224c443892316ee341451f8907103a30c2660cc95110e244c5248cc115e52e6e49a8b9a992b32cc5578c951a0a331448387cf19662abc5268ac71a0a331466d8906958f31ec563892316ed32565488a7499b71f3c2ab8d0519b62be266cc52f1282311a66dc81d165d2b1e6828cc5120e2b1c4858c7b1492336c2ab8cd9196e3252476cd0511da2b344498887147e24744834acd99662abc5668d0519662abc4088a75193a2922408c557121627d463d881114e52b365488a7497f322d446288b3118629c45fc8431159a08dc5b347cd876e2ee2476c8ed19662abc52687c90f9a244447647cd952229ac65a87cd06020edc55a48ed99662abc4768a9114e924764e588931a0a1f3c065891d182632cc557884301ba221c4498d0519662abc6728a49193a29d2421ca9114e9304e4758cb499cb34144858c611442284c6798ce519751f366828893110e28fc483890b19b6292451087cd182e0f0c45c88b318261de4026884312ee301465d896914a2033c500855316962d4c364836b10a22ad2609c88719b629244898cc115e525a64e98549030e25a456949119a0a224c4438a3f120e1f3c2ab891110a6304c5974911910e155c4898a4919822bca609c923103a2dda408cd05198a241c3e78811182532e668a891a91db32cc5578d0511da155c6598aaf1a0a1fc465c89111492327453a48ed98f6292464e8a7499731fc46828cc5120e33bc5248cb91827341457c4cc5958e2de46628cf099b32b1c3ee8c1319b1210e68289d507f62f0449e8cba8f9320bc3e48d0514de32cc557890b1226293442188ed19662abc6828a35193a29d251aca3515e6244a476c3c3190a336c4768a49144231ec39f8893172e272c57987d51492305c6598aaf149a341448588b91166206c589824d07122f9c6048bc112a2250449e8937175e32ec5de89e713621a8466e8a0316b12e5e39f8cb3155e293466d8a49182e23b464283c312262e5c449873f0faa341448588b911660e245ef8be7178213144a88941127a24dc5988b3319762ef44eb822713a627c412f8baf1252279c25e89b114022d625cbcaf316271f5440d8c2f185a25344a580c716262e5c5558baf90762eba51ac75b108632cc5578a4d0f92341453789131486242c40d8a350fc624b467988f91282252c49b8c2f1202316440a840318e2292460b8c7b177a224c4d28a6119762c0458c80e516fa0d8c0bd8a53089e2d3c3058a2e946b34146598aaf0f92242c5108a49193a29d2618c7cf165d210e6598aaf10862a4453a4b9997be2e62421c84319662abc6828c311492327453a4c319a0a29bc40d875b01ee30c44e587c91216318460b8a2118f62de4679889310a632ec5308a35120e032c48e8a1f196a29ac42f8a471266241466e88e9171e090a421c8431a392e3e5008b18943f224c6828cf3197603dc48582d901ba287c4ea8ccf19aa27845de8b51122e3372429c89310a52fde1298893117222dc4598a51143e1a2c543836b17ee283c5c74c3199662abc6188b39197e210a618ca9114e925de2cb893d1781210e49188931a0a210c5bb885398c2214a421caf3122532fe59c8cb3155e341465f8a35193a29d265fcd0514de206c3e48b39112628fc2ab89070f9e2cba58dc8b511662c6a64ec91f193928d66828a6f0f92242c5248a21146a224c6828cf31976206c6598aaf04a60fec53a88931a0a33cc65d8a49182e1d6c4858a47197e210c66b89eb177a0dac0c38a1e946b23ac65a49fb93f6306a65fc8931a0a29246308a6116022df40bd844f182e244c521890b148e27bc46989eb1a3e2404531896312b225844748a2f177a1524305860f163225b45298362947f2b1c3cb8a3f197e1f8c51a4cc19216305c5108b7919b12ce66598aaf0f92341427382e114ae31ac63d8a49193a29d268ec7c912462ddc63d4a139176298450947c98f9234746828a6f167220bc6598aaf198232cc55789e114ea1c243ad8d050fe233c4370890710f618544e58887111a247c4bb8c3114c2327440b8b011492337c4034cc1952229d259cc82f19662abc59c8cc11a0a29bc68e87c919662abc4f08887186229d259cca9114e930c63ad8d05121627d448f8a4711d232746878963149227bc6188a7311a62ce2660cd0514de34743e48cc110f627644f087f119662abc53a891f072225dc64e881719ed330666087c99a3a34143e48a6e99cb0b6450f47c9905e1f244758cb48f9334143e4881b15f11f264f08cb3155e2c7453a8a9111d21d6c4b18c2e9a3b20bc68e48fd8c1e23f258dc5ef031934766598aaf1a3a29d257cc923110e242c4fa891315e62ddc585ccef14e533de5248cf71216305c5de87f1111a341458580bf0e2632ea660cd050fe233c453789070dc21f3c6598aaf149a)) (q (ReplayFast.packedGroup 6 0x1de458a8abb14bd2c563e9800d127e2efa476c81d019623b2561cac303192f7e56889249a6f236c69b87d30a9e1de45ef8bbf129634c458a4d379a662afc50d8a429a6b17bc3e14d3386922522698c81d0cfa34be1a48c249a331b0c4d0887f001a24cc52f87131a3132fe5628abf1436290a562c95f103a19f41a48c25158a2522696cd2d12be207433e8349197e2b146124d2d957e286c5214d2b94be24cc50e4d29820a21fc4be87d3172624d45ee84a1124e28f427889e30c32044c538891d188e297c133818d0a96274c4ed8aa5129a30aa693c54f0ef22f745df81050ffd34964ce887f001a297c4998105143931465468cec9a47348c46c8a8d19f61eec5878a8d18a2286c5214c51957e24e43e98b130ef20aa45df4be18fa6250c3dd8211178a153c6288be09a472a3450d8a3a96bb2d5c5ae8463110923665468cec987f202c61f4ab19276274c49984e10b2e00345094d118aae1f545ca863f165d23de29a8c6715912bfe4be88af19c62b2a3ffc97d127e297c493891d147a044c66fc99919bd2b2e4ce8ace99c721fc005852f15d6311c657c45b122933f65b08803184933fe30c83c119fd33de2b1897d1872311c575811316da315e43489e2943b1c4c68c4c3d90fe25f44d38c95187a00fc5ed8b8c987b25f461e8c4714fa044c50e886f13c522a643f897d08b61b2461c8c571151325643f89a705f6325462b8c3899bf13c44f14807869232da40bc9390fa612dc5c885c3172932fe4108bc49673266c4324cd5951a286c5218887114621f449c87d301ee249c5c88a3d0b86335438c8b6d15ea0554457899508da28244f64d1d9272155c3e7881d17222c4c3d28abf165e221c25b88a2971f1ec451c8993188d23364ad88cc9153269c4be887f1151233637888f0937f23344df490586920bfc65249b1903a272c1e089b090bf2cfc3868b6e943f235c46a8ab5102b2c1454f8a6d105e2932677c2c519de3162555c97916e52d564428b548f8721fc2dd8d1992fa346461d4a2989ce0b8452b8c5b14c2225444b8849162e24a452d844e962f2c5c3e18a2898b7316c5248a9914b6113a494c9f516661f8c3ee8a9914c229244498a7296672ccc53087e91532292462f4b33911a292c51049cd93ae2734448888f1665275e445888916672c5c47d4cdd903614242a78bc717be31643eb4813939618844d84c5f98be27d25e1c965103224e44a187bd0f72068407b8b6f167e30ac493870d0fae1ae42ad8c53182620dc5e1881317212f9e46d8a61144a27ca589c81d0f96035c1ff8b60929320743e58948907b20f44208bc293f721f41c884f313f62c8a3edc99b0fb5312e6258bc2972f20f44208952946b20644b28c9890a316ec68d47db8fb6318a5a5cc1b0fb708dc3ed4d1b922a2b7468d87b092d30e444cd84f315b925de52f8ca385b2328a672c8d11669210e6868b48982720d46154911967e2dbc38687d69023266c574483392ca20cc615495d92ba0f6c5b74adf81ae19f456f491d90fe26043898c46959b259449383db17ba1b945b74cdb98562dbc59f89db0c86274c563c0470bba27c251fca3f16d12c1e4af8819124e2c1c62c4c3190fa094c48a4a3f95d626745bbc00b13d933061c8891490cf1a84103886691df2a3467dccfb177533163ee8a8d15f1325643f82fb11a222a64548c3c9917322c4514af7944a228a676c9f519f7322c60a4af9944a2afa670ca1b183129463bd8b7491e7256462c4b5381ee2e4461589c513b61dca5a8cb5104722d4a509ca9103f620fc552897311d12f5640c8c9b137630341168bd4914730544844cad984a33be29f8c26962f2c5c51447c98ac62c444978b6897f32a3457e8b0f13ea286c5218c14961f2c5c58748db944a31fa45cca8d143532ce6598aaf1172236c524882f17f223ac54e4bf9993a29d258ec4b7120d22e66598aaf121627d445c8cf1120e2c7445c8cb3155e242c4fa8bf9117232cc55787c919e2241c682834914de1f7448588b7116633bc43f85bb19f2292460b8bbd133a25f46568c4703ae14bc47388a30d6217b23e4cc7b149220bc64e8a7497f329cc524882f193a29d258ecb1d1a0a17044758cb4963b29cc524882f193a29d2646c00d1919282e2dd887f12fa30e435885ef14162c745fc4a0b93b217bc4be8a0a917323ac54e48db9a0a242c4fa8c1714e62de41ff890693632a6c476c5e316492fde41c8b2c9a0b20bc6598aaf1a0a2fdc64e8a7497ef32cc5578bf711da21f44d8890b11b6221c5248a210e7e224c6828c6114c2305c45c87c9115e33cc66a8a1317792fde5488a74936332cc5578d051362327453a4bfb97f6315e4058c569427098c49989fc936332cc55789b1152229d24d8c90b1492305c6598aaf122626c446d88931a0a242c4438a49144233cc65d87d518c223b44758cb51426061c5fb49b1977a2bcc47589b114e922e61c888ec926f183c48749b191b6224c682890b110e29245108a9119e632ec66b89ef136233544ea81a1126e1f843ef87c9122622e44598cb519a23404531899b11e629444e9854919c1237641c8c8e9423294c55d491b915e246c1318a1091b732cc55788db152229d246dcd0519662abc46d8c7b1492327453a48db99662abc68288db193a29d246dc8db001623b443d88dd0f9222bc575891514e2341457c80f70342) (q (ReplayFast.packedGroup 6 0x2ad45514d279a9e2c045be8cc498072c246028c030f72259469349f993f227b2419c86d0a95353e27382e114ae296c227882f1a9e20cc63f8a9915e520ce4198b7d160220bc6a784e705c2295c52d844f14c227cc54c8af29a9f353c3dd883316fa2c0427382e114ae296c2278929112a20342b18b0516fe22f4423884b18d6303c43d897d155a2a0417d8c39188e2d6c575837707222e3c5b68869194d2e3e17d88d110f62e3c1c88cf7131e269462048bd90662df45808a61160a2dfc60788d5156a2a8a64ac983115a325259bc87d166d270e4e18926901b1eec4198b7d1602139c1708a5714b6113c494889517ce353c406883316fa2c045828b7f1aa2303a406ca61111a242454c8a4914e6324440684e705c2295c5be8b0114c227cc52d844f1532115445e88bb1252215c58b8a1f115e22c427382e114ae2df45808a6113e6296c2278a9908aa21f446080b909ce2df45808a6113e6115449c8a43117e22f44b289d1159a0e445708a2f158e29dc60848c1966e298a50fca1f118222bc49c896513a22b8405089d31a192306531899b1181203656b8b1f101a0932686cac71a1a273a59bccdb17c621ac5b44a7794ee00426a3c00d1a8d2e3e22a88af10f6269c66082fb11a22e3a620cb371881225627382e114ae275c6358a61112a225c6a5cb1711f528c65918a05802228145068a310242352a604c24d1812249c41e49d192721f4c23a82a9126930464e9878718221a444e84d5198ba2134551480d92721f4c154893497c7266c45889830a6a00446338a0d1592188c60d483390662a3469e4bd792c2207c6144ca199422a7a419c833151a322c6a7885d1456314458b88fb148a236c53088a917ae33826a2c267031922a643d89a70ac6260c45689a1115233dc660803f14712f5e43d8563151a29145eb839116da21b44ee898f1332345c51e8d4514bd27761c8881910f6158c67b8d3b13aa003449f8d28994f25f45cd85bb194d2f5e4be85350f620044623891919be28f449380f5162a297c0308bd69a87266c6a14c3d915a28cc5068d4d002221b459149c190f6348a419c8ef10662914546885d1456314458b88fb1a9e2704645887b134e22bc61e8c8b11b634aa61ecce10362266c61e8cda93832bd433588c91436290a563c87d12292d2e08d8997169530f608d886b187a2da2695cd2b103222bc22a896510f624e4530839119821ec4008891d14f6297c58a80f50b0a30ac57089db13a6189c563483390ba28ac6288b1711f620cc6a74cdb9336260c4578c6315ba28343648c3f170d20ce5468c8b1272291446d87d3106621ec6918cdb19c120ce57a8c4b049a0aa449a4c4b963e289455f483d9272250c3de824d0712302441e8c131895336e40c8d2b115e115443d893914c225941c88cc10f62004448e8a7b14be2c5407a858519b534ae55f8a1b1485348e4578455133625a4660811b187b14d40aa8bd1141230844f64d4f9a9e1f8c61e8b7d1602298446a8ab516fa348c5804c3d998a353a508ca1106c5321e3f08b0109ce0b8452b8a5b089e24a45878a9914921fc4648881d096e1f525cdc1050bde25b23eac93b0faa2e6c5978779177e170c5e049c3977e03d25cdc93b0faa058c3d28b9a9a9f353c5be8b011452353c5be8b0109ce0b8452b87bb14b6113c4948b0f138631fc54c8af30fd22df458084e705c2295c52d844f153229245398c6b190e2eec3dd892913ae30f41708d2b16f9270e6a78b7d1602298446a8ab516fa2c045828b7f105e2a8c6074d2b8fa623b454d80d3020a25f4413882b10fe26c41548d4714f21a841038713031a2d6c1924d478fa624fc49a84a112f22dca50ec6a1143930f63dd8b7d1602139c1708a5714b6113c49489d7153231fc3bc8c3d14c62c545be8a79122326840828abb123a044a61ec7790a9e2f74082897d089e31fc5218927162a28bc53c899909e21a845a6891d0225321e27382e114ae296c2278a9918fe2bcc5be84e705c2295c52d844f1532321c63f884d1096211c41688270fd230f427382e10f762c0452b8a5b089e24a44eb8be7160a2dfc48887d311da351c6958965103a24e43e989430f7a270c1548bbf180e2e4c49a80950cea03d436d876b1066249c61583b1138231141aa883513ba2f8c40685149a57116456b4d4792ca1f4c40e89390f722cbc3d28bbf01ea16142ad8d269223298c48884590d8e2b5c6a38a9e9223139c17087d3103a24e43dd8b0114ae296c227892913ae1ee45f38b0516fe2cbc3708a9f0f4a2efc1c485850ab6351c56b896111e624426a3cd4715022ab46074d479156266c1db8d470016239a693c927122130f649c87d30ef20aa45df4d198d6217bc5a44d23960a2dfc4178aa3181d2ae65be8ab914f1353e6a7885d1456314458b88491a461eec587885d1456314458b8849151a322c52288db14c223ec68c8c3d1436290a61ec99d148a298442e8a2b162e212447d8abf187a34944ce887f103a1f4c69387fb1396058c0658105193e34a449f8d2a987b33844c186c3115630f268ccaf5197e338468c8d369a9f2a3469e4d4d864a011c54a8d4b80422e226a4c6e11655351e5418ad110ca00845fe4d45962a03d44934d4393da350600587a915062b44432802117e934fe5468d3c9a2f21fc4be87131a2e286269eca1b147534ee43f8d2a9a73) (ReplayFast.packedGroup 6 0x3054448888f11b22c5c47d8359115e11541c88cc11732335400881551776246460087c8973322bc43e8a1b148630541ac8be711b611541c88cc10a6a1ec4008815517a6246453d8c0113f228f45cc8a0112761f1c3e9892713862c244bb8aa715222c0c67f4b998f922eea558caf517262eec43e893b06b211541c88b6d0022246458889d3156224cc0068597173207ec4bc8aa49733165c22a887d07220d645b6801112322c4427083a31736257c49d88250f8e1f4c4a18b99036a2e745e08b970712347c47c8a9312552e6653a8cfe956b3064448888f11b22c5c47d81b1115a260c43e8a8d1436290c49d835911b61f1c3e987f307222c8c29a87b100222f5c5e98a011232283453d8b4b147a2f8c57a8959058a2ad46518a5f0b2e2e6446483a313422aca408c1b1115a260c43e835910222fe45b48623119e2fd40084b999732309255acab5119206d44d08bde956b30943ad8389156a2f0439f8ca097c70d6445681b110fa0e445f18b2297af26a44688a389327262c4c98c649727257c49d88250fa6250c38c8c09180630945ce871b0b862e845c9875f17ba2f5a3e4c3a3133a1f2448d8b9b18ca13844c98ce517f127e623689f8954f019439f8b9c99ff29b454f47cd90662a3444388a31436290a5fcc87d116228e45b44977801a25da5d3c8331122223c46c8b1711f62a345d38d3c994320bc6504ba7974e155c4198bf9103a2a345f387d3110e1f3449d8a1b172232344768a431a2222ec17f8af5133a33fa3e6c833151a221c4518a1b148533fe5768a5f1266327c0828abb040e33fa45fc93917212e9e5468833111e22445d388bf17f12e9e47d8b1713ea289460a48bf90662a3445f88871146286c52148bf906622fc5468be711d620743ea82ff15ea26742b38a8d14360e8c46d87c7020a2e9c082881d0faa0bfc57a899d0ace24ec41283a307862a3446d87c70fa62b4c089827114121f3451e82a913852e9e60c88ab174e2a9c44f8c450d6217bc5cd861914a62a0c538838b0fb634644398d44974f04141d1800b0f522a0c48c8ab317bd1f364ce889308da307c3e68c4595222a7c53a8a6c95a71f4c4a187bd15662aec4b6882f14be1384650800d15a6270c49a896712e631145d348bf903a20cc546888718d622ec50d8a429177305445184b7177531ae44387d5114622e45214833906631465148b0116fa2174515884918a22c5a4f9c839173d2236364810b176923ce40d88f2989722ac6a149f9915e26544fc89149a2f247408981051a2e263c55d48339066312c27382e114ae296c4464a31872228c2446c44f111a29844f98a9915e522362278c7f15322bca406c78d0dd22eda44ac81912be19f4612483389ce0b8452b8a5b089e312c49487bb10662f9c5468895101a04144468c6b14c222ec45f89f314862a644888a631342323455c4a119212292c5394ab996fa29e45088ab8929320744a487d5194924460828b7d01ee249c6468a2f14f22ae44cc84f112fe1a841b18a53169922360828be7151a2df427382e114ae296c22781fb111a2984415882718fe2a64521891110fe03dc4938c8d145e29e44cc8a1c9223298c4888a79001a24fc555483398962f9c5468b7d0f76139c1708a5714b6113c4948895101a321c419880d1896321c5f38a8d16fa1eec27382e114ae296c2278929112a1d6c44688d513e62a645248c91187e353c1c8887d08aa24e454c8a430fa603dc4578d231982298c0088155103225944938a7b141230046468a2f16a629e44ca82d9085a2cd44734c3f89ce0b8452b8c4b17ce2a34406839110fa1eec52d844f1252225422a8939153229244f98a4311aa22fc45d888d16fa1d6c61f89390fa6068440c8965191a2cfc4e98a5514062d4a61fca63187e22b456b896110362c7c62c890114e628bc4f58909169624b466b8cf3187a279c53c82d9102920ce5308c7f18d631d454c845510f6271453188ad19821ec448e8c8d14f127161c8893910f61f4c07b881912ca30ac6468b9113b629e44e2891d0f62090c4198b6c987f260c1c8887d08aa22c44578be3164621b44358c63053a28cc5068325187e2e1c46784f7159234b6090854a9a9f2b5c38c8b1f1949321e5f38a8d16fa139c1708a5714b6113c49487bb0aae2c3c6438d4f09ce0b8452b87d3111a298463a893905522e426a7c909153229246488b1314e5312e5808b7d151a34f46258b0116fa353c477885d1456331446c8b1711f62a34645880d1a5a322c2b180f70ffe344a696c8a919c1344e3e982a917212be633e8af898972c045be8a8d1a7a2c045be8cc511b21eec5878a8d1916353c47788db0f8e21745158b1711f620344758c4b15ea25f43ad8557020a344c3e980f70ffe34b45c84d1399c2268469a8d1306922afc50d8a429a272684082881d0fa623cc6898a3d193e13c466f811b0c322a0c3e28ad113662cac37089249a2720740658d129897322c4ce8105191a34ea6a7cb0116fa2a3469e8b0116fa2364546880d0f76353c587875b1896331454688db10ba28ac46c8b1711f6322c52289c11a563382625cc4b15e9353e5808b7d151a34f45808b7d151a155c5898abf1436290a406c80d105e353a406ca2916022df442e8a2b18a2349e58b8848999b26f44af8ccc966f22bc4588b369a9f353c69387e314c21f1c5bf8c0f11aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2df454687bb1a792bf64248b17151a1dec57e8b7b0fbe240c5ba47bb96022df442e8a2b174e236458b88fb18a21eec6708b0f151a270c5128b0116fa217451588d9162e23ec2b18359115e187451f88a7114a2fe2512caf518ca23bc512893b12be206c2b183590fa621f41c88b6d0022246458889d3126600342cb8b1517d203d402d8c2b106a2a924e1cb0116fa217451588d9162e23ec62887bb19c22c3c1ac8a8d0fe6221c67d89c315ea286c52188a3172628c44774a25910e28944514c658ac60d644c188ad134221f45748b6918ca188c3d8899118ce31da518c8ad08aa21f41c88a311646188c3d8883118ed2e4e40d8b9293872e9c5808c5116fa23643dd8ce1161e187442e8a2b162e23ec5468c4b11de115449c87d310fa0e444fc8a3d0552270a670cc5116022df440e888719c22e9c5808b7d11b22a3445d88ef18a221745158b1711f618746254ce195ea338445188b9148522ee5808b7d18a2207445d8d2b18a22c045be885d14562e9c46c8b1711f62a346358cfb133a18741d1881d16022df454688db0f8e1f4c604882512761f542b38ad304e224645048c1f11be2e142be8aed102223b2569c99d12da2b4c4998c8d078530265808b7d110e228c45c8a4291772bd46708b0116fa22ea695cc5116022df45468c6b19f6217451588d9162e041447d4ce185fe1f52477ca1b183122ee44388a31172290a635c81d16022df444389b918d622ec45c8a429793246466f48f7872222b44c18a311646188c47b4c5196022df45468d3d174e2c045be8c5111b21eec5e48b0f151a236c3e3885d14562c5c47d8cc519161f4c475845511de0e4442e8a2b11b22c5c47d8455198a2a34645887b134e338442e8a2b174e314446c8b1711f633145468c8b11b6235c40c89651436290c55f8d2b15ea25ac6048b1e99c333844c188ad1982004451c8c67007e2fd43118d1a91df23bc4be88a915fe338468b8af51032297c57c895f001a24fc58a8d3b138603d41c48a3d184e26642788cdf0a7e277469a86d310da2f5454f4d3b92be20645838c25147a0e244cc8b151a7533fe3708a7519fd2f265808b7d151a2f245d38b0116fa331456f88ef1a7e31445468c8b10ba28ac46c8b1711f604146a08b0116fa331456f88ef1a7e207442e8a2b18a2236458b88fb020a2a3464587d3197e2bd4692899d1a7624fc58a877911da1fec64f89cb02c634a26a0cce11342350457a8d371a66003469c8a5f0c32044c3698713150628045688a1911ea2b225e4cabf1436290a6a0c9a1115635045654adf96022df45468adf1436290a56fcc5112722c045be885d14562e9c46c8b1711f62a3446d87d312422afc1ff8a1b14762b7c5898af50a12153c3bc804d17922f745df8c050b3e257451e86d9132a350c40e83ff11ae2594533885f16de2cfc4dd89f1186626dc40089d300f617744e48b5f15da2f642f58571168d350e67088ab1a852e9e5d3883316fa28a458048339066223c4488ba710922c5c5468cec974f139c17088eb1066295c52d8ba716fa2c045f3889314c22244447844f12522c5c47d87bb156a2c3c6a88c7f109627ac42688470fc62c146468a7910fa0d642278a9914921fcc22a8391125e0e4422a875b10fa0d642278a9915e6290c5e18a63115a2f8c4d48b2315ae279c29a87b10022206c4b08bd31402283453d8ca3169632846778a2e925f32043508b6d125e2c425e1c39108aa03dc43e8359089e1fcc5e18927145e2db416589f90a6a1ec40088ad717a6280453d8bd50212328c54f4d5196fa2c045828b7f1aa2303a4d4c8d1135221f44c188ad14722c8a55ac83309ce0b8452b8a5b089e224c5d38b7d1602298454c8c7f15e6207452487e31122223c4948b1711f620b44148be7160a1f4c3f989c7156a298c5a48ad70f7232041d189a1158632145cd8aad1a9b0eb467f4b9b87522e6c35885ef14a63532556c84d1096211c413882916022c145bf87d3190a33fc6078aad0dc21f34540877917ca2c5403b8a791662278454447b992d620743e989430f7224e44b0845919ba2d8459787a50802301c2fc8ba1082e30925a4c8331122223c27382e114ae296c2278ba716fa2c044948b1711f6224c5308c7f15322f9c55a8a6315e6292442687e3160a2dfc3f9899b169220cc4498ba716fa2c0453087d3160a2ac415488be956321345bf8c5d1546303a5a4cc81158631745518c0e922f0fec16c80dd031a245c5a44ab58fa620a4416844f153231fc57989c7103a29243f1882710561fcc55a8b01160a2ac449c87d305522e42558c84d16fe31745518c0e956b32041d18105156a21345808b0516fe26745618c5d1546303a55acad712be351c53c86a1040e25b430c8a71031a0b744d889db0a9e2f7461549c7938e034c4e48a9a958704143e98557191a23b44d88a7915361a841038abb01a62b0a408c7d30ef20aa45df47cd8dc20eb45974bcb8fa633fc64282a91721272606585e311da27245e5850899bb25840268c0510be33745b74d1399fe344c6424c0392721f4c36386e1180601345974ba7951a34f44198a8d14362e9c448888f11b22c5c47d87cd1036206457a881118311f365d38833151a1f3450d8be711d62ad45d38833151a1f3450d8a43182a224444788d9162e23ec5f388db0fe62ac45d3887d10662a343e68a1b1486) (ReplayFast.packedGroup 6 0x21f458d8a0b18f52c6e58d85ef161a226c19248b391d62a7252cc83914b122d64758a9d14de22bc45a489b94a6226a45ac8b7116a231445988c310fa33044fe801114f62fbc2a5837f16cd22de13188b699f3341467c890a998f26946638b188fc31f843f38196937726ec61b4ccb999620bc6648c8a960b24945824cbb999632ea52ecccb09ce29744f48c0a94eb29d45574b8b99962e2a5c6cccb17192ee66658bb89707332c5c1489999962262547cccb151d29365268aae94c3332c53047e792161f7c3f28c5e8fc3242c3f087e718bd214e4af881f185533e60da820f18bd25965578a75198623a2644cc891a0a242c03280b918bd22de45b88eb153924d6682890b0e3219ac62f48b7924623ac5578d05121627d445b88b3126a305c5de896510fa33e44858935182e2ef4489888710a628843ef87e115e633445578a9114e933e663d8a730fe202e43358cb514de16ec67c88af1a0627fc68481d713a629d45078a91146e06844718ae119b2308a491c923121627d44898a63149e214c5858c7a926b2abc4178a49193a29d246ec7ad11b92cbe41187cb0aae22fc3d28b2e99972abc4178ccb14e929664b8822f05522cb2466c819119933a62e9847915c921263e0884891b724e45c84c7d9342243a42dc93f001a25cc339885a90c3268c5684b6b96d6218448a4bcf933e13f44734b0f908a2c3a56dc9f51666290c60a4c8b951e29ac22e4cc5998a2a346454b1790ba28ac47d8b17151a33b24b4c8c510b222ac279887d12d227e648a89f90a6a2f3c56d47c79156266c4c18887196613cc43d891502aa28245678bd7146d29b6455899b188e14bc5674aaf960a2abc5d38a6d15512c165828b0116fa1f1c63e88da8fb708b41d487db024233a268acd1514b131a63f087e718d2317a599ca1b14b62b5a508c2dd0d76011a628cc0b11d6117244dc89b12d92d461b58b50932326444f148d790fa33024b4c87d12d1214643d88ad10a12dc64ac8b7099fb1f3c3708567165520fe3b38bb496cb20fc5b24b2992b618dc6144d1190461f4c49d82ff1a212f863ad8557104625ac3e98be11652208c1a48cfc9a2334445c84ba789ce0b8452b8ba711ae31445308c7f14b6113c54c8af309ce0b8452b8ba711ae31445308a5b089e2a645248a110fc62ccc3f689cd126a2c3c63f892114c60d645184921974e248446b8c5114c2139c1708a5718b6296c2278a99149228443f18b330fda24d45878b37139a2f9c5468b7d160a209c4158d4714f2320c1ac884d0fd61fa449c845513a204245e5836b01420b644214c839906158c1ac86a1162218645758b6d90fa0e445b6484390fa0fec4218b6c966f31445d384e705c2295c46b8a610fc6296c2278b330fda24d45878a991492273463f8be715ae2cdc6288ba709ce0b8452b88d714c21f8c52d844f16661fb449a8b0f17ce2b5c4578a110c3a2a6452489cd06b2229c40c8c51174e139c1708a5711ae298462d87e314b6113c59987ed126a2c3c5f38a11153229244e68a8d16fa209c4158b0511d62c5453c8c7f14862dfc607884d1786317455148a79906158c51f88a7114a2fe259bca6303622cda49acba711ae314453084e705c2295c52d844f153231fc5798ba711ae31445308c7f09ce0b8452b8c5b14b6113c54c8be7151a1fb43f18b3314922734508893514c61fa46258ad70f72320c4d083a3103a2df43e98b0516fe303c4168829138e2e6c5618cff190a3532625ca11174e235c6288a610fda139c1708a570fc6296c2278b33153229244e6861d189524d62278a9914922df43e98b0516fe303c41387e910560b8449a87b91a8e320c53c83a3109a20b44148105138e1a84103896d0c3229c40c689b11546155c62e4935889e2a645248b7d160a2dfc60782e115ae24d430e881d16fa1f4c41688270fd220ac414893918062c545e5881114f20dac40983fb05b223b44e38207139e2a6c1c5857d122e218c5b14935990626744268ac318ba2a8a67fc91f109a33fc597855718ba2a8a47bc8ad11ed284662884e705c2295c5d388d714c2296c2278a9918fe28445794b1592ca24e43e9800d162a24d407a84a1185620d45b94a1198a2139c1708a57174e235c5308c5b14b6113c3f487e31422321c5f38a8d18ea139c1708a57174e31445f388d714c2316c54687ed0fc6296c2278b33153229244e68c7f08aa21ec4d38b7d160a248450284e705c2295c5d38c5117ce235c5308c5b151a1fb43f18a5b089e2ccc54c8a49139a213463f845516fa2c145bf8c0f166e298c4e28c5d1545281656b8a051272213441387eb0fd220ac6a389d114f204244c08713123a344c61d824317da2a1c6514a0594c622b447b4c7598ea139c170882b104e2df42278a990fda1f8c5998a49139a345c6a38a7891ef23dc660886b140927464b0881b12d624e44a189d1160e2dbc42f87d70d722f1c5ee8c5318262e92643cc5109ce0b8452b8ba711ae298452d844f0fd21f8c5088c8718ea2e9c62884e705c2295c46b8a6118b6296c5f38a8d0fda1f8c2278b33153229244e68b7d104e20ac6a38d1714f1321e5d388d718a2298427382e114ae296c2278a9918fe2bcc27382e114ae2e9c46b8c5114c2316c4dc8c8718ba2e9c46b8c5114c22c145bf8c0f109a2a8a628cba712422c045be885d145631443f98afd1602)) (q (ReplayFast.packedGroup 6 0x2a725fcc7e30fd2317a5caca910f961cfc49d8b94958f341c1d6896e99c7338c4f68bd1158e2da4654c45b10d232a25e8c53500222f4448c8cdf184128ae43f89811455284e49f8a12942b291c4f5c82f13d520964128af69767222c4448bb299db2a446768cfb117e2c3a682c709152132ce0fd8a909a0f1d6c5484cf981ee2a4264ec1a11521220e2ab8a91952229d2440c88111062d324a9c7d912a5248e436818c9a5f208c6974c4d989a2c3a65acc1513ea32d44ce8c7912da0e8c6494beb933a2faa43bc87f187529be4b1882312de1ff4537497b92f622045a2497b95d625ec43ac87510ee2da2479ca2f16660bfc479484190821d6c52388e9124627aa526ca5b089d20be46989ee92cb20bc4b24c6f905e31ba685c82f1a1534064178d0093df20bc4f74a97952e29325d5c82f1755291e4178a468fb320bc3ec4ba9905e2ea2427c82f109d31c66388a4c91d320bc4744ceb80ca33aa4b7c963104630ba669c48912de334a589c8410aae1dec60a8abf13ea2c4c5dd4b87930622ac5c34a5d94ba2d9464e4d4b90821f4c15488da949b20bc52649f793ee28b248ac253122935263e78d489933207464c4a2b8e2630e242ec85d145623646a54b058dc22c9a462ca33064a1dca5acc6c30c4629923fec7fd185d22164d280e516851ff63fe8c2696ab288c47d4bb194022ec45aa8885073e2d62589cb13161d313641086e11899325660a89f5196b275c65a4a378f9e17046a44a8589e21b0c08d8a8518c5315e2b1897d10f622bc473800b0f522bac48c8c5716d12c7e420875b163d339e521884101ee2a646734c7b908203dc40c896718512e9e448888f12f521e643c8875176921263bd8891111e2122466ca99108203dc5218a63119a28ba479c8410eb623ca697c95902e234ba420ca9114e92fae45788e6975f2ebc4208bea98d3294c0034b55976228045aa49bb937631a2662c9bb19892c5e4dd8b1691ef26ec47b4c5198a22e9a56dc9bb15b52cce4dd8b32901b26ec40648d99376236262dc9bb18b532c64dd8cb0995726ec6554bf193762fc2605cc0b174d296e4dd8a5a971326ec5c44ac993762b225dbc9bb176d2ff64dd8bfc918f26ec4634b8193762e024bdc9bb12f52ece4dd8bb2951b26ec5464af593762bd266dca1b14862392644c379020a26943e14cb5994a324a537c2ff1211279640d89e5193123ae20e8a50981b22443e088fa90a72794429492d927606d44964947921a2ef44eb4a4194822e9a62ac9bb14b523864708b0e8fdb29d449a891f151d2e8644788891497292c470490998be275c4848a73194b22444478d4a9a4f1dec62f8d2713ae3292621cc431741279607b8a9114e9349e448888f1a4d2bbe5778b0e93272084117896718552d76345820316b924f62cb893d154926165728b4306ba26345aa49d9924e28ba690c9d91a411f6e31188ab0fb5319e4c28c669143158c45089928f9b208c3e787cc926f2684456893694a3279452849cd8fda2732420c84118a931264058c488fb31f644a34aa9955223ac6064a6b955229ac606493591d6117254eca6b08b92ba64568ae890a3094c4284ca790fe329a4fdc8ad13f533de43d8cf6947f22bc51f4aef903a2bba597c459165d333e17f8cce96e3206c5b84a2d915628b245fc7cb117d326e40f8c9a98c722ac63149d7908a275a5cac5671729238647089f4992f25f417d8c96993b0b8453c4aa995522e9e4dd8ba69247258c08f8a26937726ec49188eb193a2a74524893514de32d4644860f19b631ec4be8aff192a28da65ac8eb153a24d45378a75105e32d44dd887d124622b44628b051a0228b40058aeb09e6245249acc9d149223ac65a89bb10fa248c45688c5126a33e46838b04996b26ec12988eb193a2a7465a8a4919f232245378cdb18f625f422d8cb29377248c4c188c5193a29244dd8d05142a26845fc8a6f116222ac630810b0d922f6c5fd800b145a2b3c5c683b711d62c12630cc9d149231845fc8a611602285453789bb11d629d44178cb51a022a825fcc8eb1539327641788eb14ea2a7464e4c4f9016313a66dc8b11246183c4d088ad130621f466d86c9113a2fe266dc8b11246336c45688c510b227e244ecbfb113a2dda659c923110e32cc3e38a6d192a28da644cc89121525a63b18c7c8f8f221c43d8cb29543242c6768b7d02f62b5c49188ab145a2a843e38c7b12d22d446824945928a27ca491ca7511d62a74491882f12b6330c4ad89db11d62a7448f8a6116022df40bd844f116620bc64e8a49142a29bc4dd8cb51a0234142f7899d124633c44838cb3152203dc41089131486331c65d8c8d0fc22ca4517860b08da24c460f4cc3845e23a24adc8eb153a247c5308b0116fa05ec22788b3105e32745248a1514de248c67889071966341454880f71042244c5218c2b12ce256c517846d133a23a466184e116421ea460f4b2193322c82498c7a9123224c44078b4e9a0b32cc4438d051216305c5108b79163a2ef250accb3110e34144858c1714422de417f890696a30e2c4ce86b10bde28545a84b219642246454549bb9966221c682890b182e28845bc89ba9517182c54549bb8ace241a5a8cb5117192a2e5a7898713762a2a459c391116524d64858c17126a2ef2459c8b3116a22dc4858a7511d620bc64e8a49182e33e449a8bbd196a) (ReplayFast.packedGroup 6 0x31241928bb5119e13dc6968ac893f70e4445681b1164627ec0aa8c670c46231a47ec8ad036221fc4d0897d11fa21bc4358ae298cb32543bd8c1513ea221c4518b9519d62c3c6328bba958728ec64a877b13422b0a491cc950ef6248c44388a312761f441548b90924730544fa8923161e32543bd8d4b14b62f844778abf182a27d44918b0f10422f8406b8a371a9632543bd8105178a1efc3e589b91926296c63f8d31100e25344aa894b10ba272c0b18d3518f2297430c8a7110cd23be56b88ef124e28f44cc8ac30fda0b825f0cc95157e30544fa8923161e1dec52d8be115ae34f23dfcd4b182a27d455f8923161e20844ed8c950ef62f143df8c1914b6113c5998d07145e26646498105188e30544fa8923161e352c6498abf192a11e46448a41189a170460c8b33104630bc5778a36988f34d46238c0b16da31823dfcc950ef630544fa8b0f0f9620e45784821904620843df4b6d90ba30544fa8b0f16da0d244b78901003a2852623cc1513ea248c5878abf189a170460c8b33104630944018a3695df200c6164c79957e30544fa8923161e32543bd87cb1926352c0828d3518f213846308aef18152db656b8c2b11dd248e6a58c93192a248c4d28b6d0fda0b825b6cd170ac61dec682800d16da21ec4be8c97188e16ec4484b6d8f62044c5b68869194e25b44e9893514ea302c1ba8a129247352c64989231a96324c64a856312fa0e442708cf7168a099c5754923992a25f43bd8c7f0722345c67b89d505f6099c49189d3193a0b84682893f001a2adc5528973152d327649a8a8e92470e442b18b4515d718645758a7112462db23dfcb3318312d56617888f926a302a448c93514ea302c4748d0f13dd352e64a877b182a352c5dd485d92ce258c42e4cf999f222444478b5499f32384445888916a932be43e8cae956f24fc55b4d2f889e2a6452449e592be279255bc31f156d27de1168a1097ef0aa45fb4cb78b8232da62fcb0f163e317a4a8c8ab0ef61f4c5c8895117ee276c4fb8b38904b25ac56b882499db33b456b88bf903632cc58788bf1a5e252c49d87fd190132ce60b8bbd163e33d438c8c5e9a5f1f2c5c84d079a0e34ba626c883189929be6838a6e92df341c4b74a5d96fa32cc52e47fd9a0e1ff264cccf91931201e44188069a93220c6a44ceb99d62a42582c88316092dc66838b7093b333e44ec4afb95f62df249eccb312792bbe4418aee925b24b45484945928a2a4246dc8db1521216e659885a97ef2fdc5484a5994b22a4246ec8dd152134466888a90965f2cbc5484be197c22a42666cd0719991f3644187cc9a63341c6984d33910634ca4a4c883129122fe45f8a90902f205c5484ac396fa2b0c54848959a0e225251accf914692f164418bc496cb32cc5b24c6d9a0e31b265bc883196d343e6878a90999f333c5484cf59a0e33d266bccd71521202e40580f103fe1efa64dccf919352b664418ad8924f33e44934b9197222a42646cc8d1521341653c8b7c944f341c51349019a0e24025d1cba315212eb65d68a90973f2e7c54848f199f223c255bccb3156d30de67c8c36986b33e461a4c2d9a0e30b25b0c88316c130ae67c8c2a984f341c6134aa599662a925a0cd0516812cf664e8b3c9677341459d4b2b91062caa593c883164d2fe65fc89cc905f2a444ef8841105e007466948d995221fcc3bd8105172224e449d8c80907f312441f485d95ae23ba5c6cd11152128de4418a3696fb2df45c6885d11b22a3468e8b0f10fa2c5c2b18aff15ea2fec57f8af5151a2e3440c895f17e62be46568ae7171a2a345f98b17198a236468e8b0f10ba094c2dd8cf7133231c451e4ae7926a302a5fdc81b11de22b45fd85350022313c48c8a0d15ce188c08d886f147a26444ac891519b52fce67c8b8d151a2fcc4188abc97e7249c51e4c2f98de29d255ec85d11b234745878b170ac60d641d18abd16d9336e6838a6b148231bc66d8c2e957b266429a8011157a2b2448c805519be2fcc4c389be97f7217446c8d1d161e2c5c2b1887d16d62da422d86c906b221a466289a712fa311c61c811317f6262c4f14aff90ba236468e8b0f162e158c43e88af133a2284662897d15fe338a450c8af0ac621f41ac88a1147e2da430e853517ae281a58bca91162e2a343e98cfb0552236a68ecd1d151a26d4477898315ee21fc4d3885d12fa250c683885d151a26d447786c315ee25f443f87f10dc22f6c4d0897d150a318c45589a112fa21fc44385bb14da311c68a85f71841318e49a8c0a97b72bd450d8a4311ca34bc51e8cdf0226311c2dd8bda9287250c57a88ab18c63124623803f1769318e4d086c318c5250e4418887171a2c5c54687d3100e2afc50d8a4298c7044c29d89e310de318a4daca9119f2220c57b887f0fe22e3440e89b5162e2a343e98943132620e41548ced1722253c4a58b9f185200d450d8b2516c2290c4e5827311ca2b1457a896514ea314447485bb1a412bde58b8a8d15221f4c1548b9112762bda68eca91171a2c5c5468cfb1a3a286c52149158ac6094c4c188ad1342245456e85350f62188c5da88cf15912e365468d3c97b724d46054cdb903632b40da8cda932326244c84a15942a2a72638ccf9124d32b66838cac947f158c51f4cdb8cfa336a612cd07184a30b44b18c61181609e42018c70962f1dec58b4c6191d2))) (q (q (ReplayFast.packedGroup 6 0x2e425e7c965110e296c2278bcf153229244748af113de266c45588b10fbe2c8c4ed88dd13b6266c45587df14b6113c54c8d27182e25a4541800b1459237667c8bcd14d52c8e4438a5b089e2f3c54c8a4915e227bc591899b11561f7c52d844f153223a44c188b11a4e305c3b188dd14d6341409088cb0d4214ec5418a7d192a231443c861911012c8e5918cf8979b21f44c184f30722232c29d829d1466283441f8bcc964721f44cd88ab0fbe23a4279839111ba29ac68281211196081c14e8a33141a2f365e683250022152c60e8b22979f2bc44f78965179e22c4455899f0fbe243a5e7ca5b089e267c45587df14962c3c5e78c171532349a487c679121d295e52b88fc93eb295c4fa4a4d94ae29345104cf98fca33e2521ca4314ae23ca63fc8cd18fd339e6738c7e98ab295c62a49d993b2290a621c84518852b6e52b8ada9667295c5998a42999b333463f4c5b94ae316a534c84514d134163f68d0494471f945114a5b94ae296a531ca6318fd294642287e514a128be5178a4295e72bcc63f47ef908a1f943f74d279492349c5b0cc7f0fca2114579881d14921f3c4438b61129223aa487c98309e60e4450b890f0a760a74519883f10622f34192854b176e30763468c1c93df295c63f8a5b089e2a645314d27896e349a54eca9d181524f65fe800a982f295c52d844f127a305a5e7c6791306267c458896909c21d8c29d8a8314fa325430c800b11022f3c43c88d113de233c3b189a1176e048446249ef8a7625a40908679148229ac4f78d0f11d124f654c8a4895e32bc44b2893d15e21f744b28b830ef622844ed8831055220d452b877b0fa6236c4de8a5b089e2a6447e8a4911b2274c4fb899f14e127de554824313ed2e0e4748a74927b24f452b87ed17062ffc52d844f197a1dec3e989db133e0aa441a88db13a62d0c4d78c8d1a0924f64748a749143295c63f8a5b089e22824e9c7ed13a61384216893d121929c65db8a710a722d0c57289ab081e2ee2538cc7f10622edc116899f14e226b4508800710c62f64673846d16bd25464d78884935b2d0c57289ab135a2ee42078bfc8fbb2bc44ed87dd1156266c4328a8312ca29ca41fc4f7107d2bc652b8c7f14b6113c4508af112a1228654c8af295e320643bd87d3055220e45784b5f8ba601545af493d927a3412652ca21161d25463ee89650ef60aa44a84a73801628b23eeca5718fe296c2278a9914c51f9652b87e4908b211452bca570fdb1fb4170496792ce04b44784b6b90fa094c5b54bbb963e1ef467a49bb869226ea4a3ca7d170526ee17f89089a4f0ffc48447df996214bc47347bd8e322422595c41d1655286e50d8a428fcb1f9452d844e8fcb1f9454c8a488fcb1f943de87df1a4d21164dd8844982f305c4a38bbd17761f746528a72986f04b461b48cb921e232c60d4b8390aa215c5c1488796f21fb41708a5713e923f65268c1693eb296c2278a991492305a526ca4d149121c65258b0e910322045c08b8310e225f45a648c58d9213dc4624c158cf223a453a4c958ec625a453fca7f14212316462890e9487290c63fcc7f192a30543bd89f511fa221c4508b0f172a23946268939115624d4547886d05c22b0452b8a4c927323f449c8c950ef6221c60a89f511422c3c5ca88e50b82282465a8a09127223f44ce8c950ef6221c60a89f511422c3c5ca88a312fa23942e08863169e274c3708b05100a2d0265accb513a61b845a08805164d29365268a98968323f449c8c950ef6221c60a89f511422c3c5ca88a310fe25f447285c116822cec4f089d51971282647e8939133a32543bd8887182a27d44508b0f172a228c63f811304e228244738acb12ca325c48e8ccb05c2216c68248a191fa24e464a88a113da325449c856311fa22bc4ce897d10f62da46548b6a9143228464949ed992a24e42b188fd115e26740aa8a09159627b46328c9312fa2f42632c8fd1272228464a4887910e319449a8c0a98cb325449c88fd133a319462b88a11925221e44387ed05c1221e49c8c95182a27d4587888719261dec68b8c8d1a09221e64a877b0f96221c45182a91245319668088fc9273305449c8bba9a03340453a4939992a1dec49c87d305522e42491c93b172123f647e892290ef16ec43b48fd98fe295c1708935151d25c64b88bf6924731fc49a8a8f05c2248c60a89f5192a1dec47e8bbb0752319460586b1102e32543bd8c1511fa2eec4918a5b13ea221c43f8d3d134e23dc64a4d3d961e2c4c69e48179926228c40b8b0f115a21f41ac88d7161a14d43d8801117a6280447b8a0d194626244328d0513b62372632c923192a1dec60a88fd17760ea449c8c7f126a2a3c52d844f13ea319455f8c930172269c43f898d192a1dec4368d3c931b2c3c1c889fb131a263c4aa8997167a0b844e98787017e2bec68285dd040e1c4c0c68a7116b92cf659e83db147a28bc56b8b1f147534f65978ad71a7923f649a8923182a27d464a88fd182a27d44918c31161e325436189a118fe24d454782e10ef634d44518ac31a222cca47ecc0b18ca2afc64988fd161e21b42e08a3b1666208c51b8803185e30b2618cc950d86268412988ad10fa30c456e8535002221bc62789191322245247bc3a911ed21b664a877b0fa62e543708cb711c927ee1c888ad0362260c4fd886d10d6306c29d829d1466) (ReplayFast.packedGroup 6 0x26bc103842d16ae033c5ff8b4313b630aa4efc9df12c92e0657889a71112222c5c0899b13062cca4cdca5b089e2a645314b8199562e045f8800b13de2b6c4cd88ab101621fc5c388d1159e2e2a56dcaf115b6275a4c1caf1134e266c455898310fe233c568853b189220fc5da86c90fb5233e467899b115624f4535885b1a02239a535c8ab14d62edc33c853b167129ae4748a6a919f2bc44d3887f130622ac4678021167214ec6248bb48fe31fc4578488991122bc24d3c9a715e1222e4458af192f62bc44588887103221f44b38a5914a121f6458822f15e122c657888b110fa2b1c53a487d90fa292c4f788b1105e25ea43ecaf1116221f45638a7490fb27bc52588b114b6113c43e8ae915322bca525c8b115e2292c4588a6f13de22c45788a5b089e1dec49a8aa91532295c5248971125a276c6058af3196626842f78b5894972b1c53a4a6f94de292a563c01d023e27aa496caf1125a2b1c652482f95e2206c4b18a5b089e1ff454c8a49121220bc53e4ae9836222b452d844f16e228bc4cb811b15d2306c1ac894694df2bc452d844f14de2a6452448b192f627bc59988b11156266c53984f310fa27ec55488cb179a32c429d4a7394e62bc44438a5b089e2124680885b149620743708cb7153229244848b95110610745284883910633f242dc8ab1162260c3bd897110b6276c6828b39040e14ec62487df111a1f6a3efc831176d29ce4cd88ab116229cc3ef8d27179a2aa2693c99b115629cc3ef8a5b089e292c54c8d27182e291c541800b1459291e3b188cb155129ce4558af10ef629cc4b88a8313b62ce2680cd01126a302a4f5c9eb148d2f360908bcc904b2edc3d84af194b6113c578882510e626b44f08a1b199a2a645248ad712be207c61387fd101224245fc87f70fea1fe441c895f103e309c4048b71144e25143af88f1106a2e8c5d587e5175d2eae3ec8baa907320e44a28c4314d21f8c41a8c3495af296c2278a9915ae2bca3f1c7e30fea10344a94ad794b62bc44128873143626b44f0895f103e309c3bd87d3128a1d7c64d4a1b95e22cca4d6c97b135a23a453a49ad910e296c2278a9914922bc44d68a1b15ae21cc3f989e511b6305c13189a493cb279452847f392be221c52587f3193229423f9ca4b0fe6341a4d6c9ad114126964d28853191a276c682895118d22aea4d6c9ad0ef621cc67c881f14b62bc441287d3089e24344d282a9128a13840828a0113b22d344a08b90935b23a453a49d994b6113c27889d8940313844d28619022609c45ff8a0113b626b2500c27117fe044c50084e110720aa440f895f137a23c463f875f19d232b452087ed15222df45968c8f12ae2b5453c47f38fe62b14470490d910e1dec52b88730fa60aa446d8b91127624323f1c7e30ff22ea44ba8bac99f32bc4599487395e221cc67c89ef1376296c50d8ad713c231b452d844f1532292450d8ad712f6268c45689e11776305c3078a0d0cf231f2636c8e914fa25ea4ddc88714b62bc467c8a1b15ae21cc4f08a4b14b6113c54c8a4912f626ec6368b8d1212058c6674a7d94b6113c54c8a49115a2dc45dd8a2f182e265c3078a0d119629aa506ca83141a29f430c801110e933e64398cf915e2342c4748a749a17278452d844f13462ccc54c8d0b115a06c45798b71145e046c42b8c1a9a172ccc3bd8a751a1624d4605892d149a1f345874cb399662c3c6888b2f121933e652d844f1532298a439c87313de33e4639867912f6296c2278a991492268c4568af114362b5c3de8c170c1e24dc5418a0d14fa1864008887498e723a453a487590ea31cc5c047bd8f7a2fe440d8961163e33d4480890919ae33ac47f884f08c91ef658f87bc99f333e44748a7499f321cc67c897a9497221c52d844f161e292c5d08c0c99f32bc44438a5b14362b5c2278a99149233e45218b8d0dc22924554893518160de46748539174e24145b04849910e296c22787d30f9e21244384b8d8f9e206c4038909171a0bfc5958a509a0f2e344844a4394b6286c56b844f19f228bc5218d07121121ce4398855142e296c2278a9914c521564748a7490af06c4456887d10ae215429d8a0d113200441ac8b68942f22b44d18a170cf20d644a3886490e721cc52d844f1422296c227877b15e22ccc54c8a49055220c45e789a3075219e46768c6f16e222fc51784e102362d645c48a6499db2f3c4d1867919da13845ac8a6a99db2bc45998bcf14b6113c3bd8a9914920aa46768a6b10c214ec5198c2f064a2a72508ca9915e521ce4748a7498df19e41d48c6f10e621841168a33064a28441bc888e90e719e41d489a3176e290429d824306f229944398a10971328cc5c44b5987522d641168a7e953b20c454e83790d622a545db4bcf94b6113c54c8a6295e32bc448f8a7495e32bc44748a7495e325944438af112f62f3c46d8c17186e22bc5f54c37910e2bc45e7897b11b6305c61b84e1106e20d44ed899f137a296c2278a9919ce292467c87cf16ca13844ed87cb191a250468289af11092d965288c9915b2252c370816316ca34144d7897f110b221400383e114a62ec401c8b4e986f221c615c819185630dc4a68bf714a1236e46d891892f7296c2278a9915e5236e3e988da923328d45284c37903230da46dc2a911b52fae4cf8beb04c6138400587a9123225ea3e5c7cb0552)) (q (ReplayFast.packedGroup 4 0x1fa6578888911162ccc52d8bf112f6242458f8c1710ee27bc33e87e9103632ac29c88fb18aa1f3c1a48d3101ae201c6168d49184a25344a589630f4a058c60a89e112a2297252dca5b089e298c4d38af11666292452d844f10fe2a645798b7115e229240d888ad16aa21445b5883110492dc65b88a2f132e27ea531ca9914c52096311882494931dec52d844f153229245798c5f166629d452d844f15322bcc4d086c317922ccc5788ac716aa23a411e87c297932dc4517811b1792337c30c8a8314ca2104406811290832ccc42088d31121337e578897d19bd2f26578897d179221da484c7f114b634bc4844c5591123154511844f197a2de243bcaf112fa21da5aacb551665317e3f88b3314b6113c65e8c5f177a32046998b0e98bf2ccc3f88b2f18bd25ae4b58b3395e22ccc6558bb315b61ec44cf897d10fe30e44bd89d5115e098c65749d593aa27d45bc49d591162bc44448b331956267c4be887f187216ec4ea8a2b137223ec5c087c10f9e316c5788b33195628ac6468d0498b7316c528812d19322b6463d894d12961b843d28a5c933f267c4fa8b78933f267c4bd8b331702294451a8c16933f2bc45998cab191a28ac6824b3397022ccc3bd899f14b223a453a499f95e21dec52d844f197a2de44cf89df1142323468289810e26) (q (ReplayFast.packedGroup 3 0x2c7c52d8c1717e221dc49a8c0a92131fc44844c178fe2305a43bc88910ed2cce599895f103e1ff252dca5b112a2cca58fcb1f16652fc629f8b3291131fc4444888b17e11fc64af8b330fe225ac40f877b14ea247c56387fd0fde29a44af881f12d620245998a5b0ef62b1c6138a75144e27ac3e9883b173e1d7c64d4a6994d21f4c4a24ac7966629d456388e916aa27843bd8a5b16662bc42dd887f10a632344ed8d05130228ac48e8549135e30ec4188bfd07c22fb45438984903f296c40f8b3292bf296c4af8b329013202452dcb3315e2296c5d987b112f627bc655887f12122c7c60b897d0fd222b43078caf1871) (ReplayFast.packedGroup 0 0x4bd89091666))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002200040040050000000000010460000021040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002200040040050000000000010460000021040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  exact peel_all [8,34,58,66,72,77,101,102,106,112,160,162,174,186,201,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b38,b50,b51,b53,b56,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
