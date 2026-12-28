import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 653)) (.fork (leaf 1134023806189555049689116655690) (leaf 432904823479))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 475322802985)) (.fork (leaf 68727329169461) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 55794309) (leaf 831958574674898568059919368264)) (.fork (leaf 437334549187) (leaf 39058595863))) (.fork (.fork (leaf 96210421899303) (leaf 463107498759)) (.fork (leaf 139103322218701) (leaf 53762445))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 473980461859)) (.fork (leaf 44535523123217) (leaf 127008962797667))) (.fork (.fork (leaf 53926305) (leaf 56498907)) (.fork (leaf 5014110) (leaf 64328745918563)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 85221614641283)) (.fork (leaf 4424105) (leaf 45099130993))) (.fork (.fork (leaf 42334217707533) (leaf 125906229502117)) (.fork (leaf 46843117578) (leaf 1129071441495734758279226654792))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4571537)) (.fork (leaf 117111747322053) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 119310502109321) (leaf 4276579)) (.fork (leaf 1119166712108040132263515553860) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 54860307) (leaf 141304224751809)) (.fork (leaf 458543538941) (leaf 124807791796355))) (.fork (.fork (leaf 4374801) (leaf 53188935)) (.fork (leaf 69827243532351) (leaf 137997098901595))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 67626341195803)) (.fork (leaf 120406926319643) (leaf 4489647))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4456897)) (.fork (leaf 57645927) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 452771472107)) (.fork (leaf 1163737994057491022556762914902) (leaf 4243741))) (.fork (.fork (leaf 100617059377319) (leaf 99513654517813)) (.fork (leaf 53330676293649) (leaf 53975463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 42336097181701)) (.fork (leaf 137997233119323) (leaf 62129722662957))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4424141)) (.fork (leaf 4309265) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 24740957888517)) (.fork (leaf 62127843385361) (leaf 451026428647))) (.fork (.fork (leaf 4424177) (leaf 4243757)) (.fork (leaf 45501833335) (leaf 120406926254107))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1084509830362490931463398277174)) (.fork (leaf 31339638497305) (leaf 100615985504407))) (.fork (.fork (leaf 55530505183301) (leaf 106115288703145)) (.fork (leaf 136905372803303) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 48185458718)) (.fork (leaf 4506001) (leaf 55630449))) (.fork (.fork (leaf 123709622509781) (leaf 4473271)) (.fork (leaf 1158785629363639204299945443412) (leaf 7129))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 70926889394241)) (.fork (leaf 141304358969569) (leaf 68725987057749))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 110512261177481)) (.fork (leaf 434515632827) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 601) (leaf 54335955)) (.fork (leaf 56908557) (leaf 35736342749209))) (.fork (.fork (leaf 130303739125805) (leaf 4587991)) (.fork (leaf 439079592649) (leaf 66528305913909))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 14844816416771)) (.fork (leaf 4588027) (leaf 140204578824415))) (.fork (.fork (leaf 57056031) (leaf 58384765)) (.fork (leaf 4391267) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 26941189365777)) (.fork (leaf 473846227747) (leaf 4358445))) (.fork (.fork (leaf 647) (leaf 226)) (.fork (leaf 445254361817) (leaf 47832447000599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(endC h 61 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 99513654485013)) (.fork (leaf 99515801968661) (leaf 48933972287513))) (.fork (.fork (leaf 55450203) (leaf 55777923)) (.fork (leaf 80823433846787) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 4473225) (leaf 4309293)) (.fork (leaf 141303956250817) (leaf 466060649233))) (.fork (.fork (leaf 55614063) (leaf 4456929)) (.fork (leaf 105015105675311) (leaf 53332555702301))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 118211393167559)) (.fork (leaf 53332690018391) (leaf 72019286777859))) (.fork (.fork (leaf 4440523) (leaf 931005867666333557036501631032)) (.fork (leaf 99517413531813) (leaf 58384737)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 38655893521)) (.fork (leaf 140204713140347) (leaf 4489645))) (.fork (.fork (leaf 53330676293661) (leaf 66527500509225)) (.fork (leaf 4260177) (leaf 1188490447982663666200514658400))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 18144022437905)) (.fork (leaf 53008689) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 58384695)) (.fork (leaf 24740152582149) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 673482905652448238364382052360)) (.fork (leaf 861672762837928402911926845516) (leaf 40266702889))) (.fork (.fork (leaf 54663675) (leaf 57252663)) (.fork (leaf 1084509830362490931464203714614) (leaf 135805726941411))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1129071441495734758279361364040)) (.fork (leaf 4325697) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4538769) (leaf 4424081)) (.fork (leaf 132507192058031) (leaf 4366867)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 18143888220177)) (.fork (leaf 101716973658265) (leaf 4538849))) (.fork (.fork (leaf 132506789404841) (leaf 59930430972003)) (.fork (leaf 141304224555201) (leaf 585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 250)) (.fork (leaf 140204578660475) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 57285435) (leaf 4440451)) (.fork (leaf 732911281978543928618877485064) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 56728311) (leaf 35736342700049)) (.fork (leaf 53332287348809) (leaf 139105067032699))) (.fork (.fork (leaf 107211712913411) (leaf 55417431)) (.fork (leaf 136905775440087) (leaf 47380054034))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 53582199)) (.fork (leaf 53332555767837) (leaf 92919001391241))) (.fork (.fork (leaf 58384741) (leaf 442032743119)) (.fork (leaf 4505993) (leaf 53025075)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 172)) (.fork (leaf 138003407855771) (leaf 4489713))) (.fork (.fork (leaf 106115691372719) (leaf 4538829)) (.fork (leaf 454248047345) (leaf 106115288703129))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 871577492225609516479488393296)) (.fork (leaf 56187573) (leaf 56695539))) (.fork (.fork (leaf 106115288719541) (leaf 757673105447744466510940487698)) (.fork (leaf 35737416605737) (leaf 141303956119769)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 1124119076506712518494186946630)) (.fork (leaf 46734143692805) (leaf 66526963769429))) (.fork (.fork (leaf 4276503) (leaf 56335047)) (.fork (leaf 4456961) (leaf 141303419248833))))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4522465)) (.fork (leaf 118208171548823) (leaf 101717107974297))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 136904298930389)) (.fork (leaf 70926889607285) (leaf 643)))) (.fork (.fork (.fork (leaf 54696447) (leaf 4342113)) (.fork (leaf 455456154355) (leaf 42334217674757))) (.fork (.fork (leaf 136905641205941) (leaf 116008879808643)) (.fork (leaf 85214231765019) (leaf 140204577906811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53942691)) (.fork (leaf 4440475) (leaf 4342021))) (.fork (.fork (leaf 119311307448517) (leaf 693292364427729395758477246472)) (.fork (leaf 4243763) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 72018749874179)) (.fork (leaf 4407711) (leaf 51132727140421))) (.fork (.fork (leaf 69827243728991) (leaf 734096635537178628)) (.fork (leaf 57088803) (leaf 69827109511223))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4473301)) (.fork (leaf 58022805) (leaf 4309289))) (.fork (.fork (leaf 139104664330421) (leaf 133)) (.fork (leaf 4407759) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4522419)) (.fork (leaf 130) (leaf 443375084243))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 96210421866511)) (.fork (leaf 4588001) (leaf 56515293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 599)) (.fork (leaf 14844279480323) (leaf 455858856691))) (.fork (.fork (leaf 16079800114231795843) (leaf 4358465)) (.fork (leaf 4424165) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 154) (leaf 119311441764553)) (.fork (leaf 112711552868493) (leaf 85222151577731))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4334095)) (.fork (leaf 127008023060679) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 89620063739907)) (.fork (leaf 29138736029701) (leaf 4391277))) (.fork (.fork (leaf 4391269) (leaf 55530236715013)) (.fork (leaf 99509627953173) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 65424633258007)) (.fork (leaf 48933703852101) (leaf 14844950634499))) (.fork (.fork (leaf 141304358985951) (leaf 1134023806189564056888371396682)) (.fork (leaf 39035280089091) (leaf 473711993635))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4456953)) (.fork (leaf 58384725) (leaf 679))) (.fork (.fork (leaf 53330676293657) (leaf 99513654485043)) (.fork (leaf 792339658304644129070137081888) (leaf 4538831)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 1178595087991454503742496538716)) (.fork (leaf 58399683) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 1119166712108022117865006071876)) (.fork (leaf 1143928535060736335292688089166) (leaf 29139004465157))))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 123710025162911)) (.fork (leaf 439213826761) (leaf 42280214599))) (.fork (.fork (leaf 450892194535) (leaf 44025258081)) (.fork (leaf 4456887) (leaf 4440501)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 990414902064898750246649135120)) (.fork (leaf 4325725) (leaf 438945358537))) (.fork (.fork (leaf 461496689413) (leaf 1183547452611514839356069363806)) (.fork (leaf 121510330736837) (leaf 85218258296859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 56138415)) (.fork (leaf 4407767) (leaf 4407683))) (.fork (.fork (leaf 70927023808577) (leaf 66528306044981)) (.fork (leaf 66526426767385) (leaf 577)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 476799378221)) (.fork (leaf 4424129) (leaf 4243717))) (.fork (.fork (leaf 4292909) (leaf 901291679798411096616602468428)) (.fork (leaf 4530727) (leaf 4571567))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 46440415236)) (.fork (leaf 4424133) (leaf 16084238292916330507))) (.fork (.fork (leaf 136905372803241) (leaf 64328208916533)) (.fork (leaf 128104447402121) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4227393) (leaf 1010224360840251973481186525208)) (.fork (leaf 4424149) (leaf 43435608825863))) (.fork (.fork (leaf 55528894341157) (leaf 124808731320451)) (.fork (leaf 58383297) (leaf 55531042086981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4571547)) (.fork (leaf 127008828317795) (leaf 26941189365801))) (.fork (.fork (leaf 105015642841239) (leaf 66524279119913)) (.fork (leaf 132507057627309) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1119161876109595754168954421316)) (.fork (leaf 53331750035473) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 31339772813353) (leaf 58384657)) (.fork (leaf 70926620958785) (leaf 99509896421429))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 455590388467)) (.fork (leaf 53823291506) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 59930162520133) (leaf 478410187567)) (.fork (leaf 141304358985975) (leaf 68727732084829)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 132507191861423)) (.fork (leaf 4555201) (leaf 127007486189767))) (.fork (.fork (leaf 469013799703) (leaf 132506789404873)) (.fork (leaf 58384685) (leaf 732911281978543932467369508872))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 96218475782191)) (.fork (leaf 4374789) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 54352341) (leaf 1158778375661147563935220793428)) (.fork (leaf 615) (leaf 649)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 5218911)) (.fork (leaf 101716972740661) (leaf 139103322218709))) (.fork (.fork (leaf 4276601) (leaf 141304224751857)) (.fork (leaf 35737953542169) (leaf 110512261243017))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 87421577486363)) (.fork (leaf 4309329) (leaf 53331750363153))) (.fork (.fork (leaf 40132468775) (leaf 139105066262651)) (.fork (leaf 464718308107) (leaf 443777786579)))) (.fork (.fork (.fork (leaf 4292893) (leaf 66526963769417)) (.fork (leaf 35738356211759) (leaf 72019286745091))) (.fork (.fork (leaf 457201197817) (leaf 54893079)) (.fork (leaf 461765157637) (leaf 138003542139035))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4596271)) (.fork (leaf 4522451) (leaf 96210421899279))) (.fork (.fork (leaf 4407727) (leaf 56711925)) (.fork (leaf 940910596906454227163330347068) (leaf 140204578889967)))) (.fork (.fork (.fork (leaf 4399639) (leaf 57269049)) (.fork (leaf 85214097530891) (leaf 4358523))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 41743278143)) (.fork (leaf 4555181) (leaf 125909316690019))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4456945)) (.fork (leaf 4374813) (leaf 53332555735117))) (.fork (.fork (leaf 4571561) (leaf 134702322065461)) (.fork (leaf 29140078370853) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 125907840344261)) (.fork (leaf 48934106505241) (leaf 119311307448473))) (.fork (.fork (leaf 444985893593) (leaf 51132995575837)) (.fork (leaf 4210999) (leaf 657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1143928535577245169356555534414)) (.fork (leaf 443643552467) (leaf 4211043))) (.fork (.fork (leaf 4407775) (leaf 18143888236557)) (.fork (leaf 1010224360840251973481320841240) (leaf 4522395)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 55827081)) (.fork (leaf 935920755438411884356153589818) (leaf 136904835670185))) (.fork (.fork (leaf 51407077454) (leaf 54319569)) (.fork (leaf 4325661) (leaf 119311441666201))))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 732911280207620468745741565960)) (.fork (leaf 631) (leaf 441898509007))) (.fork (.fork (leaf 4588021) (leaf 51129237069837)) (.fork (leaf 98416693764227) (leaf 140202699514015)))) (.fork (.fork (.fork (leaf 4358521) (leaf 96217938927759)) (.fork (leaf 35737953558581) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 575) (leaf 134702322327605)) (.fork (leaf 101717107974313) (leaf 4473257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 111610833232003)) (.fork (leaf 140203907735727) (leaf 467671458581))) (.fork (.fork (leaf 4325757) (leaf 4235779)) (.fork (leaf 4342105) (leaf 141303419347177)))) (.fork (.fork (.fork (leaf 4407735) (leaf 58384669)) (.fork (leaf 68727597867061) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4440533) (leaf 4342033)) (.fork (leaf 52822711) (leaf 4440525))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4440493)) (.fork (leaf 124805644050563) (leaf 54712833))) (.fork (.fork (leaf 25841275035655) (leaf 4227345)) (.fork (leaf 54303183) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 54139323) (leaf 136905641074869)) (.fork (leaf 58384761) (leaf 35738356146207))) (.fork (.fork (leaf 623) (leaf 141304358985967)) (.fork (leaf 4260161) (leaf 132507057823917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 452368769771)) (.fork (leaf 50601672770) (leaf 66527500738633))) (.fork (.fork (leaf 4309357) (leaf 47245819920)) (.fork (leaf 4309317) (leaf 4342041)))) (.fork (.fork (.fork (leaf 58384713) (leaf 35737416605713)) (.fork (leaf 655) (leaf 50064736314))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 53328528777233)) (.fork (leaf 693292364427837485998026178568) (leaf 58384705))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 136903762026697)) (.fork (leaf 464449839883) (leaf 141303956250849))) (.fork (.fork (leaf 4571585) (leaf 4243813)) (.fork (leaf 68725718556749) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 4506097) (leaf 5021748)) (.fork (leaf 4506055) (leaf 87421577420827))) (.fork (.fork (leaf 58203051) (leaf 4505987)) (.fork (leaf 469282267927) (leaf 30239724199943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 55056939)) (.fork (leaf 1049843277800734667185862017064) (leaf 460154348287))) (.fork (.fork (leaf 435992208065) (leaf 68725987057741)) (.fork (leaf 80814775779332) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 4473219) (leaf 41877512257)) (.fork (leaf 4473335) (leaf 51133264076869))) (.fork (.fork (leaf 67626206978075) (leaf 4260119)) (.fork (leaf 443509318355) (leaf 464584073995))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 31339772813337)) (.fork (leaf 128106594902153) (leaf 100617327796375))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 871577492225609515379708264480)) (.fork (leaf 457066963705) (leaf 4243781)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 127008828055651)) (.fork (leaf 101716973494325) (leaf 66524279136309))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 43354087511)) (.fork (leaf 4358525) (leaf 70926889590881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 132506789159081)) (.fork (leaf 35737416622125) (leaf 123709622395033))) (.fork (.fork (leaf 476933612333) (leaf 53401953)) (.fork (leaf 35736342732817) (leaf 69826975031351)))) (.fork (.fork (.fork (leaf 52828443) (leaf 4506063)) (.fork (leaf 30238247673863) (leaf 57072417))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 120406925860891)) (.fork (leaf 1138976170883411369896697167948) (leaf 4489631))))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 125909315919971)) (.fork (leaf 1158785629363652716749034520660) (leaf 85214097530899))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 70925010083873)) (.fork (leaf 54876693) (leaf 58039191)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4456919)) (.fork (leaf 1059748007188411278803332268172) (leaf 4342039))) (.fork (.fork (leaf 53795217) (leaf 4243797)) (.fork (leaf 931005867666333555936184696888) (leaf 4489665))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 29 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4596271)) (.fork (leaf 64328477483107) (leaf 141304358969585))) (.fork (.fork (leaf 42334217805837) (leaf 43085619283)) (.fork (leaf 1129071441495703231432567619656) (leaf 4292973)))) (.fork (.fork (.fork (leaf 4489677) (leaf 4268551)) (.fork (leaf 18143888236565) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 42682916941) (leaf 1044890913106860332580175134758)) (.fork (leaf 66526426865737) (leaf 4588033))))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 118209782210711)) (.fork (leaf 66527500738601) (leaf 4555259))) (.fork (.fork (leaf 4538779) (leaf 62128917192721)) (.fork (leaf 58186665) (leaf 72018481422339)))) (.fork (.fork (.fork (leaf 4506029) (leaf 4538755)) (.fork (leaf 4243835) (leaf 4522453))) (.fork (.fork (leaf 105014032031895) (leaf 54628696190)) (.fork (leaf 4407719) (leaf 54499815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4227333)) (.fork (leaf 57105189) (leaf 66524816023605))) (.fork (.fork (leaf 106115691307167) (leaf 141304224768245)) (.fork (leaf 4522421) (leaf 4571575)))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 106115691372703)) (.fork (leaf 583) (leaf 4374837))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 12645390409731)) (.fork (leaf 639) (leaf 633))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 139104127393965)) (.fork (leaf 4358441) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 134702591025205) (leaf 451160662759)) (.fork (leaf 1015176725534081272640691126410) (leaf 46173003905)))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 467805692693)) (.fork (leaf 665) (leaf 4227369))) (.fork (.fork (leaf 4473239) (leaf 47782756376)) (.fork (leaf 4473241) (leaf 4227381))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 95115071070253)) (.fork (leaf 95115071037453) (leaf 4465183))) (.fork (.fork (leaf 39034206347267) (leaf 4473289)) (.fork (leaf 72019286728707) (leaf 58219437)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 122606218076311)) (.fork (leaf 70927023611969) (leaf 95110776004621))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 24740957921293)) (.fork (leaf 58006419) (leaf 4374849))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1138976170883411369896696709196)) (.fork (leaf 99509359501333) (leaf 53385567))) (.fork (.fork (leaf 122) (leaf 39192829977)) (.fork (leaf 53778831) (leaf 35736342732825)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 742796666782183246296282071052)) (.fork (leaf 105015105871919) (leaf 4374835))) (.fork (.fork (leaf 70927023349823) (leaf 66528440148023)) (.fork (leaf 629) (leaf 871577492225609516479219892256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 54122937)) (.fork (leaf 45636067449) (leaf 29139004497941))) (.fork (.fork (leaf 43756789853) (leaf 136903762043081)) (.fork (leaf 68726792233005) (leaf 4563499)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 15976151900248694787)) (.fork (leaf 55073325) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 5014111)) (.fork (leaf 955748349207967563039883952259) (leaf 99517815234611))))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 54680061)) (.fork (leaf 95117218521101) (leaf 43891023967))) (.fork (.fork (leaf 44535523156041) (leaf 89619526868995)) (.fork (leaf 124808194449539) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 4260137) (leaf 681)) (.fork (leaf 635) (leaf 625))) (.fork (.fork (leaf 57662313) (leaf 452637237995)) (.fork (leaf 55958169) (leaf 841863304062557166928214392852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 926053502972486242928262037558)) (.fork (leaf 464852542219) (leaf 131404458745903))) (.fork (.fork (leaf 51809779796) (leaf 57731139051561)) (.fork (leaf 123709622493385) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 4407803)) (.fork (leaf 4506031) (leaf 140203773255855))) (.fork (.fork (leaf 53017886822) (leaf 792339658304644129070137147424)) (.fork (leaf 4309253) (leaf 57629541))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 69827243728959)) (.fork (leaf 4235779) (leaf 137997233135739))) (.fork (.fork (leaf 4571523) (leaf 54483429)) (.fork (leaf 53331750395977) (leaf 55040553)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 68725718491165)) (.fork (leaf 4555177) (leaf 76424849481731))) (.fork (.fork (leaf 53205321) (leaf 4260121)) (.fork (leaf 4276521) (leaf 4260113))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4358453)) (.fork (leaf 1079557465668652625655670014100) (leaf 43433863553039))) (.fork (.fork (leaf 56367819) (leaf 4374825)) (.fork (leaf 55401045) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 56351433)) (.fork (leaf 53959077) (leaf 53332690001999))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 87421577519247)) (.fork (leaf 4407783) (leaf 70927023824991))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4227357)) (.fork (leaf 4243811) (leaf 4522393))) (.fork (.fork (leaf 49796268086) (leaf 1193447346517305449837751713954)) (.fork (leaf 4587977) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 139103053717709)) (.fork (leaf 458812007165) (leaf 46574649350))) (.fork (.fork (leaf 4276505) (leaf 4407707)) (.fork (leaf 851768033450251791294591041608) (leaf 4243805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1049843277800734667185996464168)) (.fork (leaf 44) (leaf 54155709))) (.fork (.fork (leaf 122606218076303) (leaf 136903761928345)) (.fork (leaf 54532587) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 4538825) (leaf 435857973953)) (.fork (leaf 96218744217647) (leaf 26))) (.fork (.fork (leaf 123709622493337) (leaf 51272843340)) (.fork (leaf 53331750412361) (leaf 4309347))))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 970605442699177659059233914888)) (.fork (leaf 4588017) (leaf 4440541))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 35738221977645)) (.fork (leaf 645) (leaf 5021876)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 55024167)) (.fork (leaf 4276533) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 29140078338053)) (.fork (leaf 51944013910) (leaf 458677773053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 136901614280857)) (.fork (leaf 68727060930605) (leaf 4342045))) (.fork (.fork (leaf 128108608430249) (leaf 141303956119745)) (.fork (leaf 141304358772929) (leaf 99509359386645)))) (.fork (.fork (.fork (leaf 4276485) (leaf 4325657)) (.fork (leaf 48856629288) (leaf 131403384938543))) (.fork (.fork (leaf 4243837) (leaf 1010224359954776731096469012504)) (.fork (leaf 53332555767885) (leaf 4276569))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 792339655980340863884071403552)) (.fork (leaf 52212482138) (leaf 55974555))) (.fork (.fork (leaf 136901614280873) (leaf 470624609051)) (.fork (leaf 98) (leaf 693292363247137775041065943048)))) (.fork (.fork (.fork (leaf 4563499) (leaf 460288582399)) (.fork (leaf 52883652708) (leaf 454113813233))) (.fork (.fork (leaf 4587981) (leaf 50467438656)) (.fork (leaf 4399639) (leaf 4456849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 56892171)) (.fork (leaf 990414902064898750246514917392) (leaf 85218258280459))) (.fork (.fork (leaf 42145980485) (leaf 53746059)) (.fork (leaf 56531679) (leaf 4424089)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 55433817)) (.fork (leaf 105015642808479) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 53565813) (leaf 95119232573485)) (.fork (leaf 56171187) (leaf 4506057))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 25839664226311)) (.fork (leaf 1005271995260933923337441165334) (leaf 4391293))) (.fork (.fork (leaf 48453926946) (leaf 55990941)) (.fork (leaf 54494462076) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 4538837) (leaf 57731139264581)) (.fork (leaf 55530505150469) (leaf 53286355050))) (.fork (.fork (leaf 141304224751841) (leaf 55810695)) (.fork (leaf 4522491) (leaf 931005867666333557036501762104))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53332287332425)) (.fork (leaf 131403384741935) (leaf 4555249))) (.fork (.fork (leaf 4587983) (leaf 42414448713)) (.fork (leaf 767577834835439090877182820374) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 113811198828687)) (.fork (leaf 59928820162629) (leaf 52642485))) (.fork (.fork (leaf 58384665) (leaf 26941055115281)) (.fork (leaf 140202833862815) (leaf 437468783299))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 463241732871)) (.fork (leaf 58384693) (leaf 478275953455))) (.fork (.fork (leaf 138003407790235) (leaf 4456873)) (.fork (leaf 46732801122309) (leaf 53331750412305)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 141304358969537)) (.fork (leaf 4260215) (leaf 4440571))) (.fork (.fork (leaf 4522423) (leaf 1247918824308831417896466317432)) (.fork (leaf 673482905652376172523805573128) (leaf 56924943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4555235)) (.fork (leaf 70926889607261) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 141304224686273) (leaf 46732801155093)) (.fork (leaf 4210967) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 1064700371882249584611865968782)) (.fork (leaf 16079734143533146123) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 56548065) (leaf 767577834835439091427274178582)) (.fork (leaf 4587989) (leaf 54843921))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 470758843163)) (.fork (leaf 4456905) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 95111044505613) (leaf 466194883345)) (.fork (leaf 4506061) (leaf 141304358904033)))) (.fork (.fork (.fork (leaf 53598585) (leaf 117110136316053)) (.fork (leaf 4432411) (leaf 107212249784323))) (.fork (.fork (leaf 44535388905489) (leaf 38521659407)) (.fork (leaf 436126442177) (leaf 33538661785629))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 53331750412365)) (.fork (leaf 1143928535577249675705230868558) (leaf 4292929))) (.fork (.fork (leaf 94018647187587) (leaf 4571545)) (.fork (leaf 139100905971885) (leaf 56875785)))) (.fork (.fork (.fork (leaf 673) (leaf 43488321625)) (.fork (leaf 4497955) (leaf 56154801))) (.fork (.fork (leaf 453979579121) (leaf 4456911)) (.fork (leaf 120407194820635) (leaf 51129505521691))))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4301323)) (.fork (leaf 110511187435657) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 139105067245789) (leaf 1129071441200555326253214793800)) (.fork (leaf 40669405231) (leaf 4456841)))) (.fork (.fork (.fork (leaf 58384681) (leaf 124805778268291)) (.fork (leaf 437603017411) (leaf 53221707))) (.fork (.fork (leaf 4530727) (leaf 69825498701903)) (.fork (leaf 53332287299617) (leaf 58384767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ea500c72d097d27fe0f885d293fb0d5c04349fb8ef2142a4fcc3ab01b127de17d803293eb1eac29749f384fa19524f8c3db021d27be37d849293db070c2ce49eb865a01724f4c0b10d51279e212816c93cb1fa42ad49e385561a024f0c7350991277e0fe85de93bb051449649db898624b24ecc1f91259275e2a2848c93ab15140dd49d38a8a16524e8c5450641273e496833f09b1237e46f892c939b10dc49649cb82ee24b24e4c2e91259271e3ec892c938b154449649c38cf224b24e0c3fd125926fe09c892c937b089c49649bb925a17f449749b9925a05ac49749b7925a0b4c49749b5925a003c49749b3925a170426c49b1925a0d2426c49af89be24b24d6c54508ad26ae2a283bb058926a62ba892e934f0c0449749a58f6224ba4d1c535125d2686141892e933f24bc012821690c7218c497499d925e155c10b499b8ef624ba4ccc50d125d265e128892e932b18ac4974993875a24ba4c8c0db125d263e369892e931b114c497498b831a24ba4c4c2fd125d261e496855d125d261649682ad125d260e341892e930324bc204892c92ff24bc39b892c92fb24bc2f0892c92f724b41b2892e92f324bc048892c92ef24bc3c6892c92eb24bc28a892c92e724bc12d892c92e324bc3dd892c92df24bc0fa821692db24bc2eb8216908f211c497496b925e0824496496986de24ba4b3c09b125d25963ca892e92c7147c497496184ca24ba4afc63b125d25762a2817292b714241fd84350b72075435f81070cee1b741a98054927324e406f49598c4a088a4aac2bf07d524964928441049924ae4a284050cfa1e0422c87af1255255e367851d081e253422f836112ae249447b894b04ee0db412682b108820e140fd80e512a9255e12282f1049925561f18186929b1acc47b894c92a707c42e988e311ce1aea4a8c8f9129f1acc4a6c705030d252e49087d1110a220c0f181330a9a249a4a4c78108b21eba4a3c1c7100d24ce39a84c9041d201e3ac88071002200c37383c100be0e0a403c91f0d5e02cc300805f0dce201c1e0493f927e20c4416850f080a1e0422c867d12652516287893f831e250e32d81c70eb225044a18803100e24fa4a1c9430452168432d8281038e1e6402f889d0781250e05983830d5e247c40086e692832014404893f923e1b9c49ec6010d5d24ee12282f106c124e61ad82a7018616f43e5847b01421d1c05786a2926b1acc24e87050c0624d249bc331078124d617b88f1030d24ce268892b117a1ebc1e081c700bd24c60e48044925b1d5c496492f89c624b62dd8340925720b426888bb105e1e62494c34f1102172a493c34f120e172a492c77312471c6c490c7d10529247e2a28474923b19c420c491b8e3a106248cc1e50831245e2e18418922b0d3420c491382fe1062488c02d0831243e2958418921b06cc20c490b883208640ad490988321a640ad490788320b240ad490588d61362481c30d09b1240601d84d891ff1f0c26c48fd8f5217c247dc5670be123e62f884d306ed23de2f8820d06ed23d62f8809f06ed23ce2f8879d06ed23c62f8864106ed23be20c816f014923b620c82d9014923ae20c8013014923a620c87ed0149239e2f885f5058923962f8837b0589238e2f880a9058923862f886a10589237e3b384d891bb0bcc26c48db89b200ac10b48d989b206c410b48d789b2163c10b48d5858a01dc2f848d3858a1dc42f848d1858a13fc2f848cf858a090c2f848cd822e0292465c49b014923260e580a4918f169c05248c586d60292461c0a50f221a5a460c0a504c21a5a45fc0a5077e1a5a45ec0a50dc61a5a45dc0a508da1a5a45cc0a50bf20b1245bc0a506fa0b1245ac0a5015a0b12459c0a50d4a0b12458c2a509b122be1628403014922b6162813f014922ae162872f014922a616284c10149229e16280eb0001229616286df0001228e16284650001228616281990001227e162857b0001227616283090001226e1d0815a9133111c0ad4897830a056a44ac7a702b5224e028815a91231d340ad488f843e056a446c37902b5222e0ad87f9083122260ad856d0831221e15e815a910b056c10884189107056c3d084189103056c323841890ff0cec10b487d80d2085a43dc761042d21e611b821690ef184410b4875829a0dda439c74106ed21c6267837690df082c1bb486d8bd20dda435c37708e617c2434c1a306ed219e0ad84610d2d21960ad81930d2d218e3ef821690c3128c10b485f8b5e085a42ec339042d216e278821690b308cc10b48578c1a085a42ac217009e1362429c4db042d214610b821b09b1213e10b80a709b1213610b869b09b1212e10b841b09b1212610b815f09b1211e1ae8216908b025434b48438afa1a5a420c7bf0d2d20fe29e8696907b0a2c34b483b8d2e16cc05248398d2e019c05248378d2e183c05248358d2e02ec05248338d2e1f5405248318d2e0a74052482f8d2e19cc052482d8d2e0fe4052482b8d2e03c400048298d2e1b9400048278d2e11c40004825842e09ec26c48238216085a410c6f9042d207e2488216903b070410b481b8b36085a40cc329042d205e00082250d2d20561f280009027046c00048118e0e0002407c5ab0001203600086c70589202e00086490589202600086ed0589201e000848505892016000831b0589200e000804d05892006000874b0589) (ReplayFast.packedGroup 6 0x215c4f488470e62262c23e49419482071c45288a10a661ebc37f89410f312d0e58a893f114e0e4c0a74b1991ca238458c4b4193f210f259fc9fd11ce238407489db0c992c064f489b113c22c043474b3d93c2003436c84d5045e00da59dc4e105752ce6442888314312cde4f586fc966b27940e94b2d90d625b44be8b2c962f26740608859034d251e06188c31292251a4a7c8a70446253c06a8883110a173c58b8a1912a12c5e58b854e9667234446781751396105a530c0af14c12cc62db89b70ec92cbe3d78496965b1a344bd816512ba0fdc1164b2b8eea16444294b2988fe0f1a593c3c708fe18fa592c65106792c8e31c87c4964316e435f4b1f908e06aa525c999132a0adc2fb86f71495248e491824c94bf02042dc8a5e963b27e447188e5047d2c6e1d1897b0a0924de4f489369633240c316494d893a0e141588099033e049c11c801f097a1b4431285cf0446153c4a68b17871e103c253851d061d2c5605983830d5e1b9c400891e94332864589c93b1435253e45388f91596088c15880d50b9e153c1c784a7061e14741b6840f04ee29bc4a74b118b4a0c42587c44d037d2c3643589e912da1f3407d87750d6a158c4ae89810d1929ce53984b0943b237c4f7868a9297252c50e824c925329440a74949918222fc4a44a15809225f43354921921624240f18921142a24a2535c0af14d52c2e53186a2961329c42b44b07876a0b42582c81b09d219a2581c9e111a2233c26a8b0194521a5249bc659126d2bfe0208687093d24c643189ef10b226541c6893095fb27bc4ce86b1132611da57dc9b10d2a28a44994a9793fa239c47089bb0f922a5c0c14af993c2216c227812895ef1bdc2fb4af583c61402579c8df01e61a2a578c8e111c60672577c12d0ed92a0e4f788df0d15256613b8a89033e049c11c801f097a1b444ac85cf12ae2a0a49dc907069e24ec1264aed82562b3a509c39314261342575c9550fe529be367845f14de0d82545c37315160ada568c9eb15a12ba62e780d495cf0b7c0414a6f921629ba572c9af0dba13d2537ca6f1102172c1268a1515c70bc40f1824495c30e6c1a584b50cde24a256fc6330ec92b7648d849e95b715dc0e64ad98b7202f249ac935081d2b5e101849e95ab091c002888695a71acc2074acf91be2b3a568c6510c512b3e4f7868a959b2384471857e9577133455d4acb91f20e145328186959327f43fd4ac78816058a562c3d90bed2aee47088e311ca2ac455d8394948f26c42668433148e00da561c94d081d2b06253861303792a4654886ce957f1a8c2fd8412957b01f41a789210a012aee51985109573111415f808a956f25442074ab58736172c337834a95670fd40f1824505e20932553c385154e1272552ca19093a0e14158851d06da103c13b86b3154a16a2558c3b311b60382531c42314c529860aa8a60950f2a1c00b492b83ba24aa544ca89040d249649284ea94cb29941f14a47948e084a557c7870fca0932556c223155711342cc4aa9876a000a44aca070aa622540bc4aa7849a1b3c1788a90954b24241a7824d0d9e12d42bb839b0fca1e1a551c67706a52a8604b88b981ee0b1a4fdc9fb11712a7e1bf84ad03152a7615f851a924f0e6c1a584b50cde249a50cca1904992a6e11e855894df29bc1264a9987da0e3a54bc61b0b1129f62a78a7c952b07fc3c74a938aee16a2548c36108bd292e49581dd0f9611ec52580a0949329243a34937936224da547c2df04692a3611e80f9008e12c2545c0f9008e1c4a497c9eb125d24b63c987c4925f0cbc2cf892f01ce24b2544c7ef150f08ac492c11914cb299449281fa950b153c2e74a7594ea12c2541c54f061e2a06253838e94ff253c344802e94fb07b402a492385e2248c03e4a7b8e7618ba53cc40b0a7d26ee3d289bb0a5929de2f6864294eb011c35180f90bf6104c1b94a7386e603e40234a7185be0472537c909069e24ee36789211276117a45cc8b911ce23b40b04a6d816a1cfa535c74714d316f4050847b0f95299e301840e94cb03943674a6389ae29863cf81a90a8e0d0c4954a5f8d7e19da52ec40b02b9296e1da80e294b326c40ab4a5781ee033a52ac1d914a71a8c0b385fb0d21294652888010dce0e0c49f83930b7a1f2c23d80a10e8e02bc351488991120c72528c91f0d5e02cc49f83930b7a1f2c23d80a10e8e02bc3514a4f928a1e62526c5bd0d461f2c057847b0e8e0282525c747149302bc3514a2994521ff2523ca3b0db1291643089e10666075a521c2cd01ee1ba249bc9c90d2925064058937128128d64f78a34948322844034a3d916228f45188744947f22c451e8a31041d28f64588905070218b251dc2bf0ff928e645888e511c21d1451886d6946f186c3c14a3582561a2a519c2df068928c63c1861b0fed28be2058420945b097c515c61b030528a615f800c944f0b441da8006944b1ff415f87f2929320b441784d10f3215644a44a238f0211624a2c7af038d24ae21d892b0d8a05044a2492b9256053c0e38a21913e201a50fc34f049a248450ec24505e1286e50a85ca9433078c12282f106c2117c3674a17873612d41a74a158fa21532490c9210265248e4918078942719f44a249438daa250a508c0730ed5283e27d823a941b18541c84a0b817e1b02504c2eb0045281e3ee8554940b0a8c33d4a038802)) (q (ReplayFast.packedGroup 6 0x53c11e82a695b3053c1c9840495c72b8c126492585ee00bc301868896af0bdc13b892516ad299e53382f694db29b417b4b5384ee0f5c5a9879300792a1e13b802f150e0db254cc277070a2d5a496c92d04ed2d565aa826304ed2d465a881d5020d2a9e0838aa71531248649084f7037925660de8ad912b12d3e1118597169e0b9c5744b59844601545ac872701a9298e11185f7161e298a542c223150a0352644c4d101861562643c02709a12bd657a807c95132a2423783d6990b16041eb4c838b2e1f5c0404b0b96160a842cb4aa380aa2a8c4a24adb8d9e2b6c0c34a9395261b3a640c705030d2996532818698ff00bc1c2855e958b00bc3598688969b2d3456248698b4a1e5c43448538b4a1224429495d8b4a0e1c4ae4c7d8b4a09b263dc5a5064531e62d2864498ef11fc2908868930711fc16b898298eb11fc05b895c98e711fc0d64c7188fe1eda637c47f00ad31b623f81e698d711fc0dc490d81ee192c48648fb81ee107c47d48dd81ee0e7446e4c69876a032c46e49ab876a178c4d54c67876a0b8a632c3b5050d318e1da835898c30ed41af49bd857e016c4de4c5f857e024c4d54c5d857e0a4a62dc2bf03d5316615f808898af027435589829113027412e888898ab0274116895c98a702743cd4c51813a149a627c09d0341221e3b4869d110d31363b484271305312e3b486f110a5267e3b483d3133d31263b480fc988f1da42924c458ed209aa462c41d081a2312621c41d028e26aa620c41d0e5530fe20e87b4987b0b7c243890c98770b7c1d380d2977b0b7c1428bbc98730b7c2f388c4986f0b7c09e4c3585be0f2a619c5030c7a21a2618c503005130be281831e985b140c1ee4c2b89160b2c4434c298916099c4344c27891600444c14c25891606dc4cf4c2389161b844444c2189161ad44ae4c1f89161f9a60ec48b0be5306e2458752983317ac0f98254982f17ac1ad83b0928717ac3c08942962b1e6429182ff02252cbe3cc8523165e2c5260ac61b0dde2432609c61b001623ea608c61b0eaa26f2607c61b08862372606c61b040a2312605c61b0a3226aa604c61b0cad301e30d814896f31ffc5bc4c058c9e267a601c103133d30062b8899e97ff0dc44344bfd8fd6260a5fdc26f13052fe60da885297ef0f344294bf581da22225f9c3bd11112fc631b888897df119c4444bed890622225f5c60512b92fa6215895c97cf012c4ae4be584e224325f1c3cf12192f8619589bc97bf1b2446e4bdd8f662ef25edc14b11892f6639e88c497af132c4d54bd582e21cfa5e9c67701012f4606182a6961b0d6c06f492b8f9624aa48fc3df123d295e37f891f8662247a59eca0b167927f64fe8a56965b2cb45864a4793d2291a51ec9e1147928fe4f08a3e96db27a45b64a97940e2a5a56fc9e515bd28e64f08a3896cf26945b34b0593c22c124fcca070f912b964f28ae4957727e455d4bcf942206525e6c9f9047d2f2e4fc8394979327e430c4bc793ca1dda5e2c9e10e892f0e4f084d4978327843474bbf94020f9a5dec8390cbd2eee4f0866893d727ac2284bb993ca18825dbca0f07e52ed64fe83d09767283c2f74bb193fa19325d7c9fd02012eb64fe82729757279419e4ba993ca01b25d3ca070f9127fe4ff82e0974b27d41854ba393ea1f025d0c9f503392e7e4f284f4973b27d42344b9b941e1f3a5ccc8d501192e5e4f58110972b281c3ed4b9393ca03425c8ca0702f12e3e5038438971b283c2a44b8b93ea01aa5c4c9f50ec5261e4c3867e970f281c2a94b85940e00825c1c9e103ad2e06435868c96ff27841f74b7d93c212a25bdc9e102512de6445861e936726cc02c4b7793ea15fa5baca0b006d2dce4f08152951b26745464b7191d628142ea4b1793de2c5a525c94f14952226431819a963f27a458f4acf938e2b3a566c9f515992bc64fa8af095e727bc57949bb93fa26ea598c9e5166125764b6895c933f267c4444a15941e285258dc9e5163528d646f8a3495db271c5764b47968e0c4a5b7c9f5068e05443b14b6d908e265c3e64b6b820e1c4435f4b69876a12ca5b3c9fd0e860e2c3fd4a8d93de01140ed8476946328c45584b3f935e2cfa52bc8e711c2271c56789af059a295c1e8494993d618a2555c8b112652d264f583a894d729ac2cc86a3031211342478b49155617ec0e3841312920dcc546814e92a3240c36b4acb95960ac428e836d081e09dc537895096cb1fcc5b1c2bf0ba12bf6361885915f92d861eb86bf0b0216e25afc56916bb26ac16f863496b727e40624b1584522c52577c5ed0c860c5c5774b59803e2d3e11c8921824e2a9e0cf8a89951202641588aa7048a24841c28b4f0939298e53186a296af0ac41b64a6b8d4629ac4a34b558a822d4e0378b51886a25661fd8b0b8a1225164a28327161525360848b4d969a253459c8958969f2ce413b4b4d94de25324a2c0310b320be44a24a5194a2166422688a5044524fe49f8b4c94a329445a6c8a3029d2516494822295572904111480d901a2aac4a2480d9142088a49ec93d127f2c541c9893e928b294449ec89f029d247e49e891e96972d2c4a2880d100d2d2e4058b470f312d2645382229253229c4944b47968e2d24052870d05892d265a486970cea02925a4c0010e4a0b125a3cb471692000425d82c496931a5c14f80a4968f029409282c4968b) (ReplayFast.packedGroup 6 0x358c5604d8797a6062269ac8a7161a2afc69a4d7d9686238c4708ba1173a1eb45048d7c9ab31e8c430881b1ab2329a6c2ca9115661e8c571882f128222945208b0d182e2c544af899310c2206c5f68ca7151a223c5894ab9957226ea6b1c8e311ca23a44758d630a2213345198bcc9b071eb45234d8191ba17626bfc8e511c22ac45854d7d951626446514d6391ca23846b14849988e20cc4af89931846329c546888f110d35ee5488d2517aa2abc5398d710f4635ec653885d14ee27243d688489af726144ca8991124629dc35e87ad174935e659c8a6f125935de4538b3b15dd35d65e98d73925a2c82424c43317492dfe2668bca974b238c4708aa117492df65be884916fd35c66928bd5156633145488abf1586123c0c48bd3164224b46b7c90912162b826b3cbd3164227241878a8114020e7c17a8a79151e2ea44a987ad1acd35b640d8b829ad721646b4c0c11949359e53e8299190935962638d5e9ac72ac46414d6186c6269e4d38c009abf257c4118bec9abb21fc6004d5b932e03fc69288f711e6215c650814319020694536896110420b3c5f34d5992f62fb26abcca710ba2afc5454d55921624246a9cae31a97352c50f4d519282288c4538d4c9a9f353c45f88331259353e4a08a23114e2afc5398d4d905a2a6a55ecabd15ea352e4408a1a9a93305c6a3c82d190d3516411878917d9350e0478bed1a8321446004d3f88620a6c69eca1b142d34ee07f8b29124e18fc6534aa19542325a493c3f508620a6c4934d39943e16b44914d37958610c414d8a1894bf123c4968a5f031134d65398ae89a6722945208d31962a2014404880b123d34be5748abf14e534b65328a669a5723dc66e4d2996a2349e419892c958b349447b8c81158934964198b549a47239c47089dd17692b6e2088be697ab2f5447b8ada9a432f1c636863e9a3f078464a4d1d917a22ec6054d1b91e2299a68ccb390939345e28984311801345638c8c949a272164688c2ed193d343e5a68abe98eb196446d8933001a272451d8703192d24fe45f8c3c927b2d0c49e893f18152d7e534892b168624f449f89c90cb22bec49988d116bd340e5e88d0319961d6c60b4d0395b21d6c4a14945899a2dd2551caa316421474496830f14d62a0453e495b92b62512686c80d155a20c45318d0d19e62944527880699170a3c4a44cff95ce2522684caaf152529164c98b929a1b20c44ce8a6b14a2288c68687a304d20f0c31f8c5307ea2acc63c8b11183e24e45248a6917a220cc56c833316aa2a4455b892d105e20b440d8c89148a342440d886715222abc38b8cd519fe21fc3848a1699ff33fc2638709142d33fe6118981184a1c2450b4d099a12206c4178939066620c44b28a57089e2eea684cc231a1233b467f881b105e2c8454888931916280c468854b052233546578aa31a0a340c60b4c8b991621d45dd8c751a1533fe5dd844f0c3a33fc2c24d0d9a1a0ccc653897912f60ccc419881b133a0334060871f1776160c3e38c4b1846224c6154d0d86663292685c44f14ad34265dd85c51a0f26446504d058c6627243d68c9914ba2aa41e28667174e232c56f4d0398da264c5e38bbb1726203c3498c750b0934060a18ca099ff25b45954cfd91a21dfc2b78c99192a094c4d64cfb97761c7c6524cf9905a284a67bccf1128533d6586882d190d33ce4028809191d33c64168a9a96ab2c8c5aa8b2119df2f4c535499f898e267a676ca49125533ae4d48cba99d320844b48be6959714745658b39156d339e6408a6c99cb01d45e24ae187ea2b82671cc8114d933865598c01143d337e47c8cdd94ca31fa66dca9114922acc49580ff168933665e88cd7949229a2665cb4b199620144048c8e99ab2b1447c8c8090cf2f5447c8ada998b3314557486590ca219c5c88573171d304e4a08ccb1825227644e8a1e966b22cc45a8b3499a722144418cd195ea2af444ec9071435332e4518cca965f2cbc44e85230a66044a44ec89d100d333e4a78ccd891e2afa665ca4f144133264e28c98998f27140f081d91932289450e4cc5910a220c1fa8926960727a45814afb93d22bea52bc04307821b9c3cc82ff14ad247e02183c10dce148c01a891e964b27944e18b24998726744f782ed08ed291640d8a44998325c404e86db0a7132fe4b88503007214e25c0c96f0916158c5c04cbd92e2122c1828538997725bc0ac8b80930f05f44c34b99898a2e6265cc8b513c6093a65bca0d026132d642389e9063132ce42389e90f9932c64f880aa995f219450182a8995b28342034cab940623a424a482993c620a434f4ca9933a27bc2c34ca7933a27bc0224ca5933a27bc18a4ca3908e27a43e64ca1908e27a423e4c9f933a27bc0d34c9d933a27bc23b4c9b91a2279c2c549f391c627cc25c4c99936227a434a4a5993d2296264bc9e91362084a64ac9e91362105a649ca0311d207124fbc8e513ee23bc2f24c9191ca27dc4778200991f010c1e086e70a66295a599c9e91665274e4f888e113a5275e4f888e113ad27464f888e113a127564f888e113a9323642a85a5024616d2645c8550cca16d2587c8550e1616d24d9c86b064a26ca4a6c6a302ce2534270856a94c31a8c530816696771a8c4a68b3a94ef0adc53b831707e124ae15b892b014211ea54dc14f15361342509ca13029d2bbe577814e95d3))) (q (q (ReplayFast.packedGroup 6 0x2f545578d6b1a8229cc4198d4f10b21e8c4bf884b018228446524d6b9a82353c42c87a301fe16346b588a710662ba46a88b0d1b3e22fc6c48d29125a36346998db5018e34dc6938a97158a2a446c28ae312b636cc6be892304be28ac59f4a97917e35046cf8d29060e037454b8a03142235626b3c4c7104625f44bd899f933e2fc2654c9931939362645f8d889ad735ac5598a91158a34945ea8d39155d2f962ee8967184534e63af870915c136264198d88947b22c447288e109fa28f45e285690ebe24fa6b5cd6b117e350469c8be51b1934e66a08d4f10b235ac45f8d350b1a34cc40e8b8297cb20cc6c44b258ebe1c2469e4ba191c623845d04d55929635526c6cd411a9e216445f87a301fe25044538a7310662ba44118d9f1a52363445f8d4114e620cc4968b2117a606242478d9f1a52229c57480ff12822d0c27e8b250f46284446b4b25982e26bc0cb8b250ebe1c245f24d8d958a2a445718d8d124634e42638d6517da305c4b580e9167e24a44e68ca89a732a443d18ae31b1a34e2654ca5f173d35ee5148c9894bf29e41cf4d359a6a20cc52f4dc1914e2ba45868db09ad734945ea8d6b155d368669988611ad92e964e48ba49ad735046a788591aa229cc41987a312fe212c0608a11194935ce58588331ae52e863198ba09a6f20cc5514ba58f5a2e9244ecae3053610c444e4dc590ba264454649299a4a2d0c47b88f304fe19645518a8b10ba264465188dd94ca141c4924d4195862a445478d40936b26d446e4a8f95c6047c0328d4a9b87076450e4dc795c613bc2508d4a9a832b0c5378957061e2a046a08dc71b8606246418dbd958629bc45288a112a2240c0fb8a3909fa23126e3cdc71b7a2a3c1a3865d1a822b0c5378957061e2a045488ab3125225044538af71a1e06245398bd314fa2ba46a28d9f1abe25ac5b58c170dba371413f86cb152a2bc2547cdc7142236f45618a9115661d245378957061e24a44a088a715ee343c0c48a7317a62ba46a88b211a8a1e246cf896b12be2e1c5c28b6b182e280450282491b8a321417a8279151e254a6a0cd411a6e35ac0c48ac315222acc3d18ae31b4229cc68788591b66370449180c10c16286a6d0cac314de255c1878a8119062f4c6de8a91156616344538ae9161a34cc42d876f10362b046d08bba9a6f35ac0c48dbd15862a445598d770fc2229c69b87170cba34cc5868d7b1a6934de5088dbd15862a445598ae31a6e29cc6548d0e9a6f35ac0c48bd3164228446de8ac315222acc3a4858d14de255c18789411686229c5748d51161a34dc6a287891b3e357c6b68d331a1e25ac5c38b8516d6305c42f8a05049237145458c8504f2359a6bdcae91abe2d346bd8c189b9f17fc50d4d2389ce348a6e6c5ff172932a63a4878919522e1269bcdbd1a6e2b0c5488ab3161a34cc3c48d589b332a046cc8bd29ad736f45618a9115661e8c571892915ee34dc6b58ac315222acc494848f15ee34d46ac8d329b87229c561848f157e29cc5748dbd15222acc3d18ae3168629a4494894115ee216469b8dc111ae370c176898512f626446a88a531516305c6b584fd03c219645f68825160135066de8ac315222acc3d1858d15c636c469a8b4d10b234dc6e08d6b1b8603044be897b14362fb46a0893a9b97280c5c24dc990ae32ca6e3cdbd15862a445718ab310b234dc6e08dc3018225f450d893b0a2635726e2cdbd158629bc4ab830f15022a44559874915c6239c4708b3f124636ec49d8a1f143627745d88a010dba22541a38a7c9b8736f45618a9115661e8c42c8d37194d37066de8ac315222acc3d18d37194936fe6438b0c9b77144c43f87d31b7536f65618a911b5e34aa44dc89b15c536ee4d08c009b7324340674db7945e0f126dacd3303be36c26d9c8591b19226e11881cf1a9536be6d78ae2964b29a45178a7917862c9432c889b14a5367e4118d9e9b6334cc42d8d6c92ff208c42c88630f46131c43f8bed12fe25ec5fb80cd193935b66b68d329b5f1c243af8d4a9b5b341c03d8c9c9b57188c6964d1795c60cdc1f48d4a9627327438f8bba91372d145454ba5886618cc5d2484b957e123c0c48bd3164224b4484890b1a7933be6938ac119dd36964198abf091e06245e98b21125a24246d24ca98f4635144c0897b194e32a4425889b1a2e2c4a6d4c9a1176d369e032811f05122af26cac9c50a6236526d2c90b1a7d35566aa8d8893cf2ba460b4d279a4e25625bfc8e311ca01d45bf48d790b2264c6534951916223944708950987f047c60a4bc990b62c8458588331a4a2f545a188e311ca23845578da315662a44562866d0ede2a8c4ac8bc91206133409785bf0e2a30fc51b8a7b0dae251446b8a090866127c54589e7132234ec58f4da38b1a216c40d8bbb16422c2c39489591b43206c418882f13be113c55d81a5140625945f64d9f92ce17745f64d9d889e2c126cdc3b71591353e4948b4d15ee06245e98d4f1641361e6bc8d87157d3666560839714f9365e4af8d449b2b10cc550caa11599364e0f0894c9b2325844108ada9b1f05d468f4d7b97a634dc5618a6f12ae0c3c5408b3b15222acc6a2834712ce29f45b586dd1af535ae047893b1ad6286a6c6c995151a329c50d801b1275362e45f8d89925a2afc6c3cb211b0e123a6b1c51d061e2a045e98b21125a35e456287170ede) (ReplayFast.packedGroup 6 0x239c4708197173e297c4dd4bb1908e03fc5fb81811941289e27e8aed144e2f126a0cd41176235ac4bb8b369ad72ec445f8d6b1b62350447b8d73025613f44588a39178a236448285690fee2c1c60a8c3514e228c44e289bf122e326c24f4b37966e35ac6928bd5155e019408f8ae0966f2cdc4a08bb1114e29cc3c48ae9117e36c46b58d411686367c6af8d29182e37045758bd91a6d2bae13f8aea966f35ac59b8d6315212cde3dc8ac49b8313f45768007160e2f0c32c885715152f665d880ff1ad636c46928bd5155e2d0c27e8aed000e2c1c5e18659151636fc6d34aeb938e2bb45758ae492e7196464b4d63951e35aa4dacd2511ee23cc2838ce2976336c45d88d411ae622c46b588df12a2240c2ec8c61023e28e45188297136928c60038d411ae622c46b588e511c22bcc50e838917c62f144748a30976334945ea8aaf1a8235dc4a08bb11aa229cc6c38d711ac62b1432e89731a822ec46a88a731b0e358c562843f19de0d1c69b8d2517aa2abc6b8851d061e35ac6d888a51142271c13f8bd916d22dfa5ecc66715ca2f645358d9f1b8125ce6af8d48976334945ea8aaf176235c45398d50976335044198b3b1aa225046bb8bb10e9203fc6d88d2517aa2abc6b5882f10621e246a28d5f12e625ec4b28d49034a271c59b80070ac22a546ca8d41106a28445c34d959a6e365413f8a77159a28246e44b3794e614a450e8da713da07646dd894d10961e143f18b36965b141c59648359456147418788e711c22804217883511d229ac4dd8dc0906b22944508c0c9b832dac5e94dc3937e370a5d8cd411aa229cc6c38d63158934d64cb8ca09ac71ee46b54dbf933217246514db19a82351c6d88dbf1a661dbc6778d63117e12bc69a4d639b6236fc6a08d471a66281c4198d511ac629cc0c4848f157d34d66b588e311ca13345e585bf00ca30fa6a3c8a7161a351c57488331b1629ca6dfcdb11a8236fc45f8d351a662ec46e0858d0f8e00fc6368d2517aa2abc40d88bf1a8233144968b211ae635ac41a800718c235fc0328a0315c2259c61148359282229c6b88a7315d235ac5768da5182e26146d3895f189d37066a08dbf117e34d4699885b1b822e0c6a08a73106a20dc40c81a5089e2df24b3c4e712cd313e0318b92976335046df88bf1a6a34cc6d88d2517aa2abc6b58941114e20745d8858d0a861f1c62783f5198a35c40388a7315d21e245f28c231a5226044b5895f182e3684691839f158e2bb25d8cd2517aa2abc5d88d411b7e22fc69a8d6c976335c45398dc09a472cfc6918af5142e1f4c6c64da595e636926d0ca071a4a2f545578d6b11ce238457685611456302459f8af51b4228044dd8bb11226324a6d0c895170e1f4c56a4da5823e2b826c9c965082225745f94dbf9a4a2f546df8aae99df14741878cee9b7f35445398d710b1a36fa6d8cdb1158a2a445478d6a9b631ee46b549779066362a41bc8371b1535b62c68d3310b635b26a3cd771a8e2c324bcc97912ee2fda6dfcd77105a36fc6d84d6b9a8235ac6b98d931b4a29cc6a884fd120628e26c9c8331a8236945398d51117e24b44538ae9161a364c5038d6b1ae6353c47188e51a6636843b78d27095e133455d8bcb0b7e244460a80410efa2f226d0c8a71b4a29cc5748b0d1a66206c5088d93106635046a788591b4236d42a18583011e311c6b48ad49b4b364c4198d2517aa2abc6a08d4f10b235c46d287a3194e32944be897b0182350c4254d93906635046a78d6b10b22d0c5348941114e364c45f8d8b1a6a24b45398b2115d22f4c0c4848f142236cc6a08d93117e34d46b58d7313d628445c28d2517aa34e455749eb947a34ca6d9cac515222acc571858d0f4636cc46b8ca7194a248c60b8985131226444f680c114a62a2c50d8651019207844f581ef155224dc6998da31b412e1640d8d411a9e21642c687a3194a1c7c5dd49a79566269c50f4a7992f203040668b2b11262b524b3c9671a51364e41688331a4a2f545578d411a9e21644ce8d771aa2321c5398b0d1ae21e8c6c98d33103628446538ca51ab225e406080cd17ee224c4254d939a4a2f545578a731ae21e8c6a08b3b1ad635cc6a78859128222c450888d7194e305c4c28989132229dc32c8d9315f52c0632c8b009ae714741878a81190629ac6b94d6b9a82353c6928bd5155e35ac53c83f5198a35c44938a731aa21e2445f8b85068e34dc41188a714e62ba46928bd5155e35044a088e711c221645f782690786314c63c8c23130225ac4b3895f1b1a34a460b8a1713ba1b746be8a2d17612e163c488a71a4a2f545578d7114e62ba44938cc507ea2fbc45f8789104635044a088e711c20f0c6238c53184613e44c0896b12ce257c5c28b871a52305c502824914022d4c13c8d8d12a6285c27989dd14562ec2444c88900e1363e5348985132a26244c88af514a6363c5454db59b4234cc430897e97df208c42c8ca7194a25f44bd80c111122fbc56a8d8d90fe30124bfc5830f8e311c4bf8c2294f31e8c6b58d2517aa2abc6a08d4f168629a44a088a710b220cc6a28d9f126225ac4bd895f194e2a346618da5086233445398ae91aa2305c45f89cd125a34a45908b3f01d22f4c1cf818914f2123c5d5865114a520d641a8d8a9ad735ac5598a91158a34945ea8d39155d2fc66238bf092ff25ec6534d6b9a4a)) (q (ReplayFast.packedGroup 6 0x2944585812b172e2ab4646812b18ee233c46888d314d62c2c4de84fd1162289c5e249bd961620d463b88d311a2233c4de8aad191a24bc4e2812b11a232e451d87f3143924be4e2812b13ca318c0038a1c972f295c5cb8aad191a04ac41a8c77119e2344469893914d62c2c4ad8a3109fa22c45138bc4972f24ac5cb84fd1162289c5e24b97938a2ab4646812b11a227945cb8cb918c6001c50e4b97825628ec3f98a1c985b26341598bc692b72ffc622858310ae3672664cb8305ca2e4a631c8d11552318c4d6c9ad199132e64e28cb8937b2ab4646812b127229ac6768b01146213f44588bc5144f237c2b487f7160e29c4607849f120a245c5f14c77955a29245348ad9144620c45288cf3101a201a614c95f10b21d6c40f8b3104d20f0c4ae8565185136b642b80fb078636b2448c81f12da20bc4318c1f184632bc4488acd997a309a4c1c2dd16a531265598a909837160c66d8c47166131c64b6869318e2307c60d8c49195e2244447898309ca2b342b28c76959b32c45df887117352c0642d84e9103e25b44af8863132e2c045a280fb188a306c6118c210b061c8c5dd8dc9172618743498acd16552c064cb885b09d2207c400895f105a336c5dd85c519421bac6228c2f0e463132566c8751961336e4af882d0a8600fc6178c6d18992ffe42b89971a0132e665c8cc8991723544688c8a9933326465cc253192933f64e28cfc98b727142988afa937f235446881d9137e370c3f98c5b16c62d244a4807f197136de6db8ba690e7328c4378c28989b2e4c5e3874f105131564cb896112da31545f58c4b189a21cc5ff4d219326348464e4a9581fe328a41ac835155a3232593c99110ae2d145938cc2991b20b46ca8a49199629a46448a22961f22c44998b07138e001c50e491f942e006c57a4d5f9322216407a826918f2357c6514b15962a2014404891e98df21d444982590a9632c46378b0e99f70ccc3d1858d103620c442d8c8d19f5372640d885b17762e0c30e866d12ca25b44318c1f184637245958893195d36564168aad1b29358e4b48dc899b32c345568cd8919300542404cd79446335c56c4d95949a284a41acd25155a20d45248a6917a2365455688c91ac6232457687f316c6001c632812b138e206c42d8a6b155a20cc4968b5514a2203454a89e91356234c46888cb14c2336c5a28c450b062b342d187b919a92a564648aed0fe62d8c0038c65155204ac4e38aad1492206c4178a6b106624b45aa883114a2203449589b1135623444658c9514c228245088a9516aa219c46a88d111a62bb40038c650fe6158409589c711be206c42d892d12ca2c044e388df144e2f9c4de82b916a227740328c1496030fd45598a91155e2c044b2881b0b462b343e38c2118460ae40478b51142e26bc4ee89bc96031ee466a4a9594ae1ee44338a9511a2234c1208959095e2c0254acaf90b1a150c2c183f5156631245488cd5155e2ccc57a84ed131e2edc4d18c329ac720cc5518aed0fe62d8c0038c651552158409589c71492216c535892d16aa294440689ab11a623444658a6111ba24ac66d8b45188a160c4ef8cd507d20cdc60a49df9036168c5dd8b8313be1ca46b148dd8f5a33225cfc9af032e2e7a6e4c2b918412c06266849e959b2eec5c189df0e52358e24f84cd12b1232642d8a111a19232e1478ad09a1704d455a4c8d903620bc42d858d191a342c5dd4bd990ce2acc5488cd5124e2aba598c98919852d7e4b2881b10b609a41e18b1112ba307c6118b830572223c3368cae991b25944b6881b10c6216c2c68bed17ce2eec5c1888f0572159430e866d052232bc5fb8c8d05a92b4646a88d115a1289e4b589af17ce0ae45a848359a4a2ab45188a4914d22f446ca8aad149229a44188a51101a20d45568a4914d22c2c45884fd178a289c3fb8a63127a13f44588bc5145e0f1400689550ad22b9c53887f714922d7c535883311a623445758b311322215c5ec899110ae284464f4b31954609fc3198b31119623245d3849f0702358a41ac835161622c45568a6b159a13f445888d1160233b44198b5510ce24b44c88dc909fa22c44688b0119da264442b883316aa23740e48bd915293726551827f178a15a40068ae712aa2bac6e487a301ea09a41e1863f07ea2acc6398a9119aa2abc493895b185a20cc4f1865104f229845a98731172e24bc4ba873315aa21a4047887b1849256e5988a0112b6145c57a89a5176e092c4344dc989fa22c45e2856915ce2bac4688b0119da264442b8a11193d2b365138a62906b2b645118cf3100d36564a18c1719962b6254ac4fd116223445808ced1322215c64e8aeb03de2c1c5e248dd91f223d466a8a91156603fc46e8ca29ac7245c60a4bd981ea09a463c8d5f19452bae46a88d113da0bb4530865113862522580c9c91601370664e8573193d357e2838c3299e733cc5274d25955a24e2518ca51101a20bc58a8806965f33cc5974b0b8a3a0c3c5408b0b19062c845358833125935de5568a4891cf26bc4734c9b9a82326c6a08d7715862a446a88a73105a321c5868d330b460ccc5184c9b9a8e34cc6a88a731b0e168c1998ac50f72353a518cd0f1a2e34aa61ac4e91a6533a60048ce891b328045b589a5176d36c63138b7a954310cc3d68aa0966f141c6964b898e8610bc5c44d6b8c46297e43e8cba91cf) (q (ReplayFast.packedGroup 6 0x208c274885b17ce2c565f6868517052f7e43f8bf695bb273455e81351647006c69e4835938a2bca585cb0b106a2f4c5908b2318822b745ef88d311a2227c46788a3129e219c403848f155e2c5445f88e911de2424485894715c22afc07f8a730c2e33d44018bd3162a36fc42d88bf129e123c5908abf14e6185c67a89091646219c6bc8aaf12162b842c6883b11de23ac47488a31882147418788171392216c5908b2310ce2abc570858d11a21eb464c856f14ba28dc1e28a470c662e9a523ccd5148e216c570858d0a96168c4818b83104a116a523c903148e116c56088250c4e1dbc5bd48179546205c66a87b919f62bda6dfc94f091e2c5455f89471516216c4a7848f17a62c8458a89091646219c6bc8aaf12162b843d180ff128e29a441d88ef11d623a46208b4514a6270c6df885b13222d7c6834dbf95ee36fc07f8b4510b616345908b2310ce2abc4a7848f119e234c46f8a55148633544818d81104a2c4c4fc4dbf954636fc6d348039a6222c4481845b1b0207dc2ec88df145e297453d8af7126e2164545899119462f14504822f16e92f7e41a8bd3137a2c8240bc66d0b46206c5c14b6599c6198c55e4b979b4e338e1258ce2931729545214d0d931634325afc07b066632724fccb7b051a2eea521c6331506290c4fc4b1597a62c84419892c95ff12bc57f4b25910a220c5924b1390b603fc2e28ca11332369a686c731163d231e2668b5a94db240c1b48b7495bb20d45858add106a2f4c4de8b209b03360422d4add97a62c8459188671af22abc4a7848f199623e447a8c4115ba22fc484890b128e2b845348abf0f4629cc30b8d4914da2a2c463894f091e2b7455f894717a62c8462088f511f2332c59188671af22abc45f8a730c2e35245368a8b1212242c57087a314d220ec47788eb1a1a2c4c58a88bf1996253c2478abf14e6185c6a4890916422c8c6bc890b128e29a441d8b5f15462e5c03087b919a92e5e665894f091e2afc53986171a92219c5578ae1035e23544688b9712be2c6c5c989e3131a294c52a8b64962b2bdc3ad8a1111ad2c4e67a8ccb1a9206bc2c6889f100e253c4518d311626227c40388a319ea34c44a7848f18c62c546658d4909d2216c4c68c63000e2f4c5908d7911a22c8c28e830f102e216c50e86070712237c5e988cf11a60b0451d8a3312062f7c4128bbb0c4e200a40bccb915461ee466a875d0cda2e4c58d8b83104e0acc40b8584962b001c52a8a1c96272bdc4c9849910362c4a463c9c1138a294c57b82ed10b2231a401cb5b158129b6484890b15c21e8c07f8bd316422c8c42b89971942328c03d8c8114da092c6d38af7118f1d6c6544add97a62c84419892c920b233c46989cf120a303a645c8d511a2234c5388ae719162d244638adc9a1b343445f894f091e2afc539861719ea332c6a4896112122f4c5908b2310ce35e4557890b15c21e8c0d7894714d220ec47788ed11d2200c400889f100e228c47c88f518822c546658a730c2e35244b087a301fe16344a788f911ea278442d881917ce27c44978a8b09d22eec38f8ca915622bdc51b8cfc962b2c544b08ae101fe2f4c5908b2310ae24bc40f8be6962b2a2c58a8afd1162332c4a7848f157e29cc30b8d4912c22c8459188671af22abc57081af11a214741878c5b137e2a8c529898d172e2e4c5dc87f1190a207c0308be719aa27c415c8b6b1562074455c4afd95ee264c42c8afd0eb6330c5c98bc71836289c4144b5f9162234462d4b9790ce2e5c5574d0d97a62c84419892c96cb370c5b2894898c723445548cb918c5306e5c9874f178d24be4cb8ca3190221c453649bd8a3a0c3c5408833125a2304461880719e626f4542848e99e733cc4058a4e937b288c419882d157e24b453988bf153536b642b8ca2964f215c6df48298b2620a2518c4b70b8e2c446e44c2f90b2150c2c18c2f188e330c4144b1390b216343d18b12988320cc4968a4d128d2e5e3ae833519aa14dc55e49398fe6287263bc85b1032035c2148bba906b20d463b88d1155a24e45248c8d1066257c418882f10c629ac5288b0b172e298c4c9875b10b231045cb8a6310b220d43ad8c7711a22ab449c8a49191a29ac419892d12be2c2c40f8a31103e21643ad899312be2c9c6d689bd125e289c5224a31925628c4531875b10b2264c4008c1b103e25b44198b5510c634345dd8b830e3e189c30e8ca90f4609a45af8bd918fa214c50388c8946328c427e8975148a28044488b3104d20f0c4ae8c2313e2280c3498b51137230a455148919066298444889c11af62a8a620ca57188221643ad899317fe2ca431f8a11194d31064958c4110b21d6c227881b160a160c42487c6988328c427e88b11882216415982ed1a41310653089c11af6310439185c712ea311c4268a8d194e221c65e888d184d31061478993119e23444698a45178e28043a789e316a6322c0f783551882319463385b1093e31a447c891d0d0e246c4f989fe98d330544e7890518d126e645885311af62dcc4db89b90fee28ac5d74975925e171a448c8010eb6264c4af882d148a2f1c3a786090eba20a444885929af722c42988d7b16e524be3ad88490e45289e3ad881f10022164416874f1052212437949bd90b2264c6908bc700f61c8c6228ca0972f20d463b88cf11a2234c5568939149232345358831105e) (ReplayFast.packedGroup 6 0x208c42b8bb110fe047c50f482194c621745ff87a3149229a46818d65151a28625ffc0ff11f223d442b8bff1042161262ac9bd162a22fc4968b2117a62ab46768ccb149a265c5aa8867161631245248aaf14d2208c4af8c55137a332c58a88bf125a2c845e98aad149a2924534895f1616208c5aa8867155e33b44cb882f106220e44fa8d3512be208c4318b55189220bc418892f16521ee46e24d3594c621746818975178e306c5c98d3510461bac07d8c45165234ec5f283030c7e2b3c5df4d359a6a2044566858498ab2a8c62a8ccb149a257c411886316aa3124676882f106224bc5948bb50f72335262aca6310ba340c4ba8b930eba34e466a4be989fa2f0a497c85711f223d469a8bff168a06042c2892f17d232fc62a49e5999627945114d7590022a2c67689471aea2ab2646caad19192c564008a730c2e26f45aa8ccb16162c545e98b211af224b44a38d6f1a9226245454b15955a32324c4c0ff11f223d442b8bff19b220864108961125e2f9a688c9891a2127964168c88913f20cc4de889f100e228c58589e5162a22fc4968b2117a62ab469288311a6220bc2c2880f1a02203c4f289bd162a22fc4968b2117a620c44178585113e201c4518d251a6223744de858d16aa219c557811f00ca2b8246ec9c7137a22fc4968b2117a62ab4585881d16aa234457c871703be2a8c46e80ff15a229845a28ced193215bc51d87f315e630fa46ecc490f723352680ca6310c2207445f892d089e34041998bba9757182c5704d0190c220745aa88670b1a150c2c187c707ea31146238d01155e0ccc6768be5166227245a88a61135e2b3c57a80e916661944554866717552b3e4ca8a8d194e006c56a4ad1938e12ac5688ae7056a2b3a407c9e5137a2c5445f892d16422f4c5568831105e1614585889f100e228c6928d31103a332c526880f161626f45aa89e5162a22fc4968b2117a62ab444f88071146349469888dd19962934418882f0b0a216c2278b04901f298c4308499101e160c42487c6901f2eec4078ce99326257c4ba8bc691bb332c526881d10ce163458883f518922abc274895f17e61e242638cd507d2285a58ac80114e6185c4f289bd113e201c4a788a3161635bc67a858d1a62207466c8b15155a2f4c46e8b211af220746748af891bb2bdc4308333089e2eea58acc4116422f4c6464ce996aa1c5c3dc8cd499b320bc41885849a0321844c88d00900326f44a7848f157d35be4de8b5510ce2abc6b7892d16422f4c5568c8c93cb26f45aa8867129e123c44f88071996228c58589e510022f4c5908c41125a22fc484890b155e2b8455f8a730c2e33d46a48d3119b2271c5e98b21129e123c4968abf0a3a0c3c5aa88671af22abc484890b15c233a45b580ff128e29a447588e910422344540885b12ca2f9c56d8b1514fa168c46e8cd515162d144c54cd999b22bda400c9bd199627945568801149a227c40388a31a4a34c45358b0b10b63274496882111aa233c46888d311be271c57680070ac231944b4858d19d236c45a88959135e2bfc6d28c1092d32bb40038c650ac204ac42d892d10422d5446888d3189225944b48db113be256466a8aff07d2305264eca63193a208419989651005327642d882116aa219c6248aaf066632744b28b551892208446887c713f6308c610899114061e242088ced19aa34145514c9d993a34e466a4cd990c220844b28333100536964ee8c1492d3271c46f882116aa23443e3896918422d4420889af1546369446e8cec949b305c5268bd090032ab46464803962a2f9a6c1c9c91b0523764e388dd0f5a2aa43338ae49b4b219c6248aaf07ea235446788f911ea160c3e38c4512d236945a885611822276c57a899919c6328a4f2c9bd16aa219c4a7848f113e201c4518b0b13ca2f4c590892d117e24244858aaf15c22afc539861719ea200c69849e592c227945858821100226f45aa8867113e201c4518aad19b220e46928d3110b6200c40b84e907ea31246768aaf185e04ac4e28c63000e2872617ca63132630bc64e885319aa1c2450b4cd9937a227c40388a319b226f45568ccb12c2288c5858c3318ee32245248a689b8b2ed466a4cd999b234c2429c859133a20844b6887f098e2fc45f980cd10a52b3642c8acc98d729244954c339042150c3e38c331841327638b83e1170530be4c9803f18da306c6178bc697e32fc464e4b2d92ca20842088b2d17d12b364c8896510c620843ad8acd18d6371464e8bf500f6131c69a8ad50dd52ed6030878917e926f64de8b2117a620345288807176a33ca412c89714352c8e55e8995194e2a3459148fd91fa2dd25bcc78516f1291e23189db17593136679880693d327a44c88d56945328a452c4c6b965231b46358801132e3132463c8ef11d6231a439ccf3100d2b361348c79168a25844b6880504d20f0c63c8873159927ee4b2882310661f1c4fd84c71845336e4e28cb9147624e240bc85b12ca25b4411886309d2265c40b89971002160c66d8c451689205e5dd85c50c3a328440b8c2101f530ce1678c32989b2d146264b2d965a30ca4fdc5430b06311c5468ad4965b1044410887d165925a6410800912d230826d8c85b018e36c25dacaad19ad2ebe5d78bb5094a27ea40bc85b17062eec15785c517f22ca46504dbf955a335a58ac58d10462c52401c58d12ca))))) (q (q (q (ReplayFast.packedGroup 6 0x288c4168ccc9617250c542848f105a2a6c55f8a7296032d2c5808b2e92b729245428af6999b2a6c5398a8519992c06580895b191d26f64788a64913f20cc44f89bd161631544a788bf125a2c845e98aad15be03fc27e8aeb11a2271c57680070fe62aa45b18937119633b45a28a6095d7298c575885901fe20bc4188b5519aa2344469827f187a09fc3d18c6514222c2261ec4fd117e2f0c2b48a7115ae30f266acaa31a0e050c596858495d733b44e4865916052b5e0208ad698cb241c5488a1118c92b6e411896515b52c2642e8991193e329c5758b0898cb26443d18b1714362b8a56fc9bd129e22fc4968b2117a62ab462a889f16aa2b7c55184fd18ca335442c8867155e26446af8d3917b1335667689c90cb22c0a632c89f129e13f44de88bf125a2c845e98b5510ce2abc62a88d111a6298c0958aed000e319424f8203023e2b825eccc4917b233540e48ca69613072466a4adf937a253c45f892d16422f4c5568c55113e2c2c13f84fd15be13f413f8aed000e2c1c5e14adf94c62b7c27e827f16aa219c55788d111a62c2427e827f16aa219c5578bc3001a255469c899110b2208c5aa886718922abc1fa88f911ea2f6466a8b1703920f0c69d8be519662d446718ae5139a2bd2584cab50082080c5848bc295bf33b44e48b0296132c2424f4aeb95d60bb45738a610e1e19444e18ade929f31544de8b5510ce227c4a788d10a3a0c3c6208aad17a62c846bc892d11d223ac484890b128e2abc6b782c3191a2bdc6ba88590f4603fc5aa8867155e23e447a89911a7e33545b289e89aeb35d44e489370cb2297451d8aa9078a1e2c3338c75167a28445048175157a2f3c4ca8ba7173e23624f4cb1f142201ec64f4d3f929e123c69f81c913d132364de8c41155a2f4c6b780ff18aa227c46889c7191a2c844968d7916aa215c4e3894714d2219c557890b129e123c46a88f911a223d45cb8d0d14a629546e187f316c631745a4894900fe0a2465b4c8d9aea24dc32c8a3b001a1fcc50e838917852de607785ff16f131066208b2117a632326b0c87f1ac1247e1fa891f15ea241c6854dcf887e1d245088dcf1b4d31564de8b5510ce2c2c62a8801117e24b45908bd3155a28945518b6f138a27044e58a6310b22abc52687a319ce340c6bb8a68949b332c52683f515ea292419a8a691a06208c4af897514892dbe4de8801117e24b45908bd3113e2dbc6c98b3314c6340c6bb8a689b272dbc62a8801137a332c45f892d16422f4c5568a4d144a364c4c9882f10622c2c5518d910b0a028c3d181af113e13f45aa88d511a22cc44de88bf11a22c2c3ae8813141232542b78a3b182a1fcc41a8bf114c52cc666a8b3314c621645988ca913da29844f1894906aa2d8c5ee8c1499cf21645988a60966713f445f88d111a604ac51a80070ac2319460a8203093d2dbe4de8b5518aa200466588bf125a2c845e98aad149a28946c9899316162a8c0518b6f166623e446888f5146a001c5548c951412339c4ac4b3394c6340c6bb8a6896df26f45aa8993117e24b45908bd3105e20c45858aa31b22161405187a3035e2dbc4688a35000e2aa464a8a09102625625b7ca631422235a673c75d16de339a4acc3e919a9264e4de88bf125a2c845e98a91105e20c45858aa31b221614051889f09fa234446989930eb6298c0958a35000e2aa46328c95093e2ccc4ac4993937a22fc4968b2117a62ab44af882f10622c2c6c885850f4606bc46a88d1185a298414789e312922b9c15a8a3514c6284446b4bdd875e2f724acca09099a25644c983351245278e45f89e30896260c58d4d93913e200427e8a25154626f466588bf125a2c845e98aad149a31545aa886711a2234c5578d93137a332c40088bf125a2c845e98aad149a29245348b0b16aa219c6248aaf144a2a8c4838ab51916222403083e919a9222644483e919a9322e5318d0311121c2466a4d9395c201046c9875b14c628d40038c650406127a6c9c9bd155a332c58583f5142e131c5708041149a257c411882f1062364c61185850b8e30b45308c8b05820ad441a8a631666267a444c95f10460d1c3ae8789111222524cfca4d07ea285c48f8af5149221fc4d08a691a06208c4af84c7133d264e0bd86f517152fc64af8a4490270d1c3ae8b1b10262e2a512c9bd1996200445f892d16422f4c5568a4d113e31544688b0b144a298c5f887a31326340c6bb8a68932721644c988d511a2330c65489ed14c2270464c882319d20b044f18cfe97e321646658a4d132613f429888bf16aa219c1fa8a49155e29a4411895f1a0625d45c98c1b14022d4c5f88907142e131c61183c31422329a5f8c82310ce31245578859156a03045f88a030f12335422a8db7178528964e28cb9144a28d2546c8b1126520064008a730c2e26f46658d49113e31544de8b5510ce253c5858d6f151a2ab45e98b211af224b4484890b155e33644338aaf121624244a78d6515062bda66ccaa31aca2bdc66c80610f72335266ccd9119b2279453481af129e123c4df8a5312be30b2546c9bd13ca29245344a8391a232e451d87f3138a14c4541838916052d6e03a8b5a9b9f36ec5ca8dcf142d35964c987a310b21d6c6b28a8d1a79315662a89bd162a22fc4968b2117a62ab46768ccb149a265c417883116aa2c2c410882f10622ffc4cb8a9110c6) (ReplayFast.packedGroup 6 0x27c445888ef11d2116c4038cf3131a302c22e87f717ae2afc2478a8513aa280444f8aaf14620b0c10a890b121222fc5a58bd5120629bc55f848f150a227c5578ad3156e283c6758b751b4e343c0e48d9f154e014c1b488fa96972af45a58a5f154e26946cd897b12c62edc6a48aab126a092c32c8a7694bf27c44ea8a6f113e1274029810514ce297c5ac4d9f9b3e28c2463cbd5199e2304461880719e629bc55b8c0b0b7e2afc2478a8515022754500889f155e28c43a4849d1216242445f8b4f118e24844eb8bd5199e2afc2478b4f1182230c4038cf3150a27545578a310f46242c48488bf0cc62af450887b91a1e26546b28b171a92286c0cb8a171ac22a9a4ebcc7f13ae10fc5ca8abd08c6145c29d8aa71a922a241db80610d4e2e424ebcbd5199e29bc55f848f16b22a1446188c1156e302c2df88c712422d3c4038cf316ba27545578a311216242445f89d71462242c4848b4b1b76285c50d8347140228c43a485ff0f122e3a4ebcabd13ae03a46a480611aca306c6874b95999e10fc5008a310e92242c48488bf169636ec50b8a1b0bfe2e545c78061076e352436e8aa6918f01d446349d7913e2b4c675827514de127455389d71352299c47f89d9136533ae5378cea97bf21644ce8a310f46242c4848b17193e286c0668bdf142d33ae1a88c8093ab29bc55b88ef11d2230c46089d519d62afc2478b4f1162240c22d8c4303ed33ae46188c114e626344048a4f100d26a65ea8ccf1676054443e8a6f155e28c410a8ab71216242446188c1117e26a41db842f19d62b24311850712c62af44038c0b19e615bc4c68d4914ee27344b949d597aa2754537889f155e2b4c5188a6b1216242449a8c8110fa215450485cd06a232ec55e4855913e29bc5698c8106d22154537889f15a6320449a89d5179e2f54667889f14de127442a8c7f126a21ac5698c8113aa2abc51887a3156e242c48488c3118222fc4ed8b751422240c5ce86cd1816201c5ae825f19e609d44c689d114e62e8c55f827f091e35245428061132e2a9c4908d0f0172373a5cec9d514de2adc46188c118162d7412f827513a22e725e7cbd5113e29bc24e8c7f155e28c43a48ab71186230460588070ade11741dc8cf3131a28445398abf091e2a145ac8aa70e860d1c21783b7179e2e1c6d381c91a1d32ee4d18cbb14aa1fd44dd49db94de2adc46188c11886095a4ddcaa714f923b64e48c96969728c448589090e4236ec69e4d9b934a1ae46cd485594de2adc47588e9118623045d389ab08f127565ea89d514de227c569885519022d2c5578ab71216242447688e91186230460588071356317c22e841519e61b2c045898d137629cc4f88abf091e2d6452f8abd13b62eb44db8351120623f45d94a5f916228c447788e91346188c52f890308b5275642a886b169629bc55b88ed11d2230c46089ab16ba1b2c13a89d5137529560a88a5e90ab29bc49a889e98372f545578da71462242c4848b59169e13b46e74997822a235a523c8ef11d222c43164b4b96962cec667889f14de127463f8ad3146206bc55b890b121223b447488c3118222fc605880713562f5c2b7845d082a0ee467986cb137627c43a88a6711f634242e6898d14e62afc5e7848f157a2a144ed8a47150226dc4b589af1a2a2ecc6a48a77073201844cb8c1b15112f3e59d8a311216242450789a306d22dd45e788551976092c53b89c51a2926365118a6f156e22fc6a64a3197aa242c4848ae1155d2d2e5378ab711d623a446188c1181616245d34b2f96962cba405ca2312b629a456c4c8f95322a4424e4a93958a2a3c5484bd596aa2f5444f8a9315a5201645f8ccf19e92bbe3f08ccf8c2e29cc6678b3b15dd2d564198b549a8f351c44f4809901220144058c8e985b2a4455bc8a7156e227a585cb0b15022d2c5978c2d105a28c44168c2d16162a045098a6912b62a045a58b2f131a2a04542848f142629a455f8a55151528c66478b0514262a14534848f12b6284c5348abf14aa2a2a40cc80d14a231324c6c98d142629a440c896112da216c5248aad14fa218c2748a3117261d743048bc718422fac4ae87c705aa2fcc5dd8caf0c3a224c6254bc792c226342748a3117261d7460d8bc710c6206442d8cc90b061f1c01f8c711845332640c8961199129564e28a5314aa078449c8c59147626b2616cb4b165e2c2c540882d185a20b45858a81142629a44ad8a81150a123c5098b4b165e20644b0896d13ea216c44f8cdb131a218c6ca84e9157e2f4c5458b2110ee27141b38a9d14ba32e243bc87709d2218c4c6881912c225b44fa885b17f216340d78bed17762e0c5c980850c3a1a4c5fb889310ea32c25fcc4e910c6263440c896112da216c5698c4917f231241fa89f11642218c4c689610b061f1c01f8c2318da2f1c60d8b9318e228040478aa5190a32041d2813717392fe65dd86270c3a2b0449a89f110ea32045fc81370d9a31b45ce8a01172521de5f38c2117d625741fa8c490f8e171c1e48bf3093a2eec5c18b93010a189c30e84811582312c43b887914ce2a9426e801d160130b66478a13150a29a42478b0519b6256a582c44f10b613a44af8b05185a31b401f4cb1995e32c463d82d49603306c5c98c85140211245ce4cb992720b6c65c4cdb942629a455f8a8b14a629540f08cda96172a045858b011502)) (q (ReplayFast.packedGroup 6 0x2862670cac3152221b44f78ce090db29bc5a1886d167629bc5774b3b9676353a436ca8b15de343a59dcac31522352c59d89229a972b8c30585ad1a952cee42b8ac3189203fc4cc8d2d19652bbe68c8cc5914a22840b48bc309fa2f6a68cc11f00ca243261cc8a51142047c032893f18712d565e184fd1aa1354e0e48d409b5723dc4798daa9a5b23dc479824b1a59323e418882f034922fe45f8d53191d33d645f8c8e999f333c67a4a7f94fe2d52694c8bf1a5135266678d48950f22fc28e8a871a3231fa5abc8bf16ad24964928b5497ab33145ea4c1995de3062462c8bf118930e645f8c38990f333c6434a77967629da486c8bf12192f8e45f8be2982b22fc60a4bdb917e2f6a5a9c8bf16a5303645f8c0c953322fc54c4aaf955e2f52496c8bf1259255e45f89569ab7264442e8ca294df29bc13f8d411ab621b459c8c49152203fc6708d79117e25044538cd718922a444ab830f150223dc4798daf1a5628f457b818917a629f46de8b37117e20c441780a301fe255c1878adb068e2e240d28b6b196a248c2d6860b1b722cfa6bccd4f1af22c845e98189091e2afc0e48daf125136f645f8957061e2a046de8c82996b26642768cb5102a2e2a51ec1c91a8133866a08b43151636246878daf039234aa436cbd51ab629bc13f8d4115862abc6c48d4f1a6e264442e89b5194603fc0e48d391589356e5ea8a6f04fe356c5478a909ab72b0c5578d891a6e369c6ad888b13ce03fc5934d5b97aa369c5578d5b01fe2c9a6adc0651569279e08f8ae09b4f2f546d38aae90df21bc4f34d2f9282305c4538d2e90df01846a04a6f967629bc5618a91168621bc5458941114e29dc5748c1717f62a3c6874bfb8eb63502413c82710562fea437ca6f15862a444378a6f15862a3c548486f90de356c6d78d2a90df2b0c4a088a7189203fc5488d4111ee23cc60b8ae914e6343c4c8885d19462994533824b10de21b44918a110b5a21046704d5b80c23502537cd411282229c6c48a6f1af22a445908bd30312123c55f8a7315d2305c3ad8a8f1a9d29be5378d511ab625044538a6f15d2305c6a08061147a2b126c4cb3b16862a2c53b8d891aa1356e5ea8941114e29bc5748c17155e35046b9882f106201846ad8d39158929be45f8a73106624b45908bd30312123c55f48bf967622fc53789d519362b0c6a8898d1ae6254448185d9147229ec216822f16322dd453b8a0910ae29bc4ea8ac3146203fc6518991108e353a4c6cb3b16aa29bc4ea8ac31a8222fc6a888f7131a29dc41d8a7f0392353c671885716762d5453789d51586350445f88f7107629fc0e48d4f1aa226344238a7699c72f545aa89d514de2abc47b88f319c6369a423cbd5155e28c407f8da71332328a41dc9d514de2b0c41d8b3b117e27546a8898d108e29da41dc7b91a9d211e5ea8ccf108e264442e8a6f13aa22fc64d883b17be2f5466789d5155e22fc4a08a31121624246b28add1a912f7e5ea8aaf10462f7a41dcaaf1586250451880ff1076242c4848d651a9229ac13f8aa3194529ae5ea8ccf117e27544a08a3114de2abc48589091aca3524561851d061e354453987a314d62f4c41d88e911ce2dac5088b171ac2212a551c9b5154526364c68bd516aa333c45f89d5193635445398a6f155e3504561894111c623dc518883b11de23ac4f689d514de2b0c5a08bd5199e22fc4ea8c9b14de2b0c28e830f155e250451882c314d62f4c41d890b121223a46b28d49126e272432c8c75174a239c51d8aa316d628443318b3d157a28244ca89a507162eda5a0c7b91a9d27b653f8061039235246a78937139219641608aa9198e28cc003894d143a27b430383891422369c5a08dbb19de2de44254b19999e27546a08a6f158622fc64d894111d222c458c81f714ba24dc6a48061158a1ee43ad8d4e931b2d5466788bf13aa35445398d4114de2b0c4a088f703c20b6c4a6898d0d6e10b445f89d519362c1c52d8bc51786236c1ba8b74931b001c23c898d17aa29bc4ea8aaf158628c43d1890b121223ac4748ba70e7228443dc8abd1a9e263c689498d94fe01840e48d491a9e272450e49d593aa123c55f8a73131a230c40488c1149e201a4eac9d5100a227c537849d148e31fc2d18a6f113e24d462f86d9118e2b4c6798a6f113e12745238c7f10b628c42c6881d0e2e2e0a679cb4f120629bc5ba83691901317e5378ab71186230462f4a4797aa291c6798a73155e28c43d1890b12121ee43318b231a1d291e6798a7306661ee46874cf3918623044c68809149e201a49acb3b126a29dc67949f193361c046274cf39186263440488c1149e201a591c861164524d65ea8aaf1216242449a88c11186201c679889f13aa201452389f0926b2af442b8935113d27c64c68a7310be29bc51887a3093a284414486631a1e31fc0e48ca6948f2304461880719e6263453989910512343a402c805118623046988806926b266451880ff14de328c125893493ab230c46089d514e626344048a4f100d231e56981e9190127565ea8abf091e2754537889f155e2adc24e890b1212230c4608c5f0116231c4818a4713e231fc5ae857914be2af25aec89f14de231c45888c1156e230c62f808b1206291c5ae827518161fdc4ea893510d6274c090893293e32f546678b3b118229bc55b88c318be022c4638903148e) (ReplayFast.packedGroup 6 0x346e67c8d1b190136ee4838ab5155d35160308d449107220c6dd8ab319e9221645f8d3d9106221469e4baf8d9608745d74ad395a634244918cd319e931be336868518dd35ae4d181511ad52d1e5a38a56973325c45cc4cbf905632fa457c8af192127de45789f699032b4c5488c8099f32a4424e4d8f957e363a587c27f161d359e43f8d669ab30ccc6ac4d1190b234425f2c82317c9341e42e8d0693cb279467c4ab7913e2adc62480ff11f223d44cc8a6514ce092c6594d4d9a9a288a4a4c8b5116e25224deca99137a2d5a6c1ca99093a287c5484a13905a2afc5458a129417282c6c14ad395a6227e44f8bfb97f6326c4628c351482287453948c597f6326c462886d14e629fc57c8a1c90db23145fd886d152a34ac5498d4e914b10cc47648c58cc61d7c4628bfb114a2b0c6a38d33193633bc59c8ba5114a2b0c69b8bfb19362abc4628d410b1a160c3e383f5156a2b846238c1d15ea331441e88411a9e2d9c0958d290d5a27744fe4cef99de03742668b1d0e122da45f148a59b5e2a42662c995026a2c5a5fdcb3917f6196466288a514e620cc5fd8b39168629a46a884fd1142354c42c8d2b158a24b46248a9116421e8c5718bd30312123c5088d4b1a22248c5298995051e07843288b17126e286c160891917793316662875f0e122432450c8a514e635444508d41114a29cc4208d5117f62a844a088a719ae23144ab830f1502284461c8d4f15ee2b0c0c48c49152229f43a482c315c6352c491834709da36ec6d58a15171e24ec41248a19a5630e46a748a5955e22944508d710f462f6c5088b3917f6196442c8d11129a078449b88b919892f6e50e8d0f1a322f6a5fdcbfb10de29fc6c58a1d1a9121be539886f158a34bc5478a90943b343c61ccc39056a28726c5c1c91a812fee45288a10f722abc6d7875f0e122a444868ac317b6353c5fd8d8b14e5347e4e08d1e918b23146b98957061e2a046418189091e2afc5398941114e335c51c88c5114e35cc4ab830f1502320c0c4848f157e29cc4a08cd715de21bc5fd8d2b0f722bda51cc86d152a34ac3dc8af695df23146b98ac312ae0c3c5408c83031225044538cd715222ce432c8aef1b5e2bdc6a98d2a918b23144818a9f147134be53f8d2b1a5d29fe47b8a7e948335044528c191481231664d88c514e633846d78a9115862abc6c5cb251b153066199875b183234c2670c8c514e623dc67088c514e6361c5618d2b15222afc57c8a8f1699361e4628a73193635046a38d871a662b141f08d0f15da30e415a4ce199c229fe53f8d2b1b0d231647b886d152a231454a8977186a326c576800718c2158447288e100ca30541c08a9f156125de6a78ac31b5e2a42462ca7f1a562a445478d4e9a5f29cc6974a1d967227140958a1c947322c445288a111ca238436b8a3903ee13f44624d2f97f6353a670cd2f19c135266a0894100c23522437c941114e21ba6d8c995193d23b63d688ec99df20746d88cee95432ce44e48aa096732ce44bb8a7296732ce45618a6f10da2a5456287b91a9d25de59c8ac314de25dc64d4b3994de326c59c8c49152203fc6aa8d8914de20fc6958af910da29cc4798d0e9b13351c6c48d8b1a6629cc42f8a951a9e328c4cc8dc7124534be0308d4091e72a3c548483f9b5e2a426aacd55189220fc4a088a714de335c6a088f711e634bc5e98189091e2afc539886d152a323c41e8af717ce21c44928d171521249653289249a5f2ce45378b21125a34bc55f889b1a5621b457c8a77169a34b46d3489b9b5e2a42697ca9114de29cc4368daf1a552be60e48d409aab2a445378b431aaa20fc5378d4115f234bc5488d471a5a352c4914d2f9a660a345488941114e335c6978a9116722c844968d2d1a56226c4914d2f97a606242478abf14e62a545478af69aab2a2c53b8d89157e21b454a8d2b1a2e2d3241fc83f1a812be65488af914e635546968d4b12452be6624858d14de229c5748b0d15f234ca61acd411282229c5748b0d186a305a54acd41114e2ba458683331a6521b66a088a715d22c344364ce19a823064436c5a31a6529be537886d19c2362454a886d19c2362442e899114de23944708d2f163e21744c888e311c22d5442e899111c623845578d7101fe2f0c555800d153a2ddc5048ca2978735cc27e8bc30ad200345198a9d16fe2e845788cef14021b743de88651a512d565398d5316aa003454e8ba116ee2b145048c4901fe32ca58fcd371aa62c7c5968aab147e15a43af893e965b264442e8d371aa62c7c6b98b2d191e050c68380ff1a722aba697c86d19c2362442e899114de350447b8d2f11b635440e48a731b0e26d45578a7f1ae22e8407f87a3153a2cf450489e89a5f21b46708d8910ba26445378d2f1266003454e88e311c22ddc504885d132235445398aaf1ae203fc6594d2f936a29cc6a84a9597f629cc54a8d2f155e35c407f899110ba26d46a088e311c21ac46438b6d14122ddc1b38a2f17d134be419892d16422f4c0c4848f1a5d2a566a089410eb6305a5fdc941114e2ba45fd8c16936b34dc6c38aaf136a2a546b84b1f91ee23cc5628c4901fe328c2838b1e90cb350447b8d87155e29fc6b88573076e10fc3a48865171e1a9c5a94b1f94ca2492670cac3152221b46708d4b12462b0c62480ff132221746968b1f0f4601ec64f801b026a))) (q (q (ReplayFast.packedGroup 6 0x332c4398c2d1566257c6a28daf19bd21ce60b89c91605292e525892b10ae21cc6594881943e2adc495882d185a2b8c4408a1b0406248c4d08bd114222acc1618acb061e2a046658a2311a2234c64484fd0082357424f8c830cc229c44818a291476064453e893716ea305c504899b066a2eda533ca6514cd241641688b1120a1fdc6658a23191213f45e24d5d898e3572514c531086628a45464d5d9342357242fc999185a2acc07f88f911ea217c5288ca2956f215c55b487391f223d4528c24b14ca299a40ec81d0e2e2e0a406c80d14a236fc4394ac19582282c53e4845994e211464f4ad995b2288c53c4ca1975603fc42b8999194122f645e88bb135522b645688a9181d206640c8c8097572eac4f3880a97572eac5598aaf1a72249c43f8c5307ea2bd45f78c4d061e2a04542848f157e29cc616894b17aa208c3c481c917ca308c4c0896b12be36346788aad142e30ac5e989cf120227d456a8b6b14fa284c4ee86dd18de1eb44d889c9192e15bc5548d1d1822199c45b8b9917523034329810d1152314269ccab319f234e463f4ad5932a216456a8d090496328a69ccd39155d21fe1fa8aaf15ea26545f7885912962f546628ca7185621fc4d0884118492fbe50883c3133a2acc67c8aaf07ea34445f78c7f1ace210441e8ae1162e36ec55a8a1710fa20bc4a589a11b1a330462b896f1a1121f61188af495c32abc1fa899515ea2b841fa8aaf132a073c57a4ae184622b826b3c859155e252c1fa8ca7194a359c0608dbb142d2fbe4a58bd50f1207245f749f59a12252c0a889a313ea21f45c083c3198a279c405cc4d061e2a045598c2d12b6202c4f24bfb97f62c2a405cbfb1015256e5fd895a9b7f2fec6df4d1d97f634725a7cbfb169d31fe63f889e99bf337c44f4a8597f62a125ebcbfb17ad299e533889e93572fec4d54b5997f62d62605cbfb1815298e5fd8a6293cb29a459489e498df2acc2e68c80945f1ae45c64d319206080c5ba4bab97562aba4fac6231a11252e5fd8c4d061e2a045598c2d1296279c4ad880b14d229e659489e49ab722cc45b8c1095db2fec68e856115d9252e5fd8c4d061e2a044a58c83156630b4542848f157e356c5098a7914ba095c4fa8a7d1a6229b46404d5b95aa2abc1fa8d5b1a12092c57a85ad0c162b8253cca79189a0c3c540894b190628bc12b89f514fa34c45364a7995663202517c89f17f6252c626830f150227d453e8d311a3e21644ce8c83156630b4542848f157e29cc4178ae9161a33e45578831145e310c53c8c6f0666307c4788d1514ce26144e589c912de247c653826907862c444f28a6914a633dc582881b12be2d1c5dd895d0c3a21d45954c1f9566320253cc53111622dcc2168a5898df2fec5598c2d188631341878a81150a123c55f8a731a9934c65598137190127d644f8ab3105e27d4698885919f22abc40d833318de29e460f87c7170619b469c8c7e94f32fec5598c4d061e2a04542848f13ea34c41998c2d157e29cc417885918de206c5748b0d10622d1c2278bbb142229e260fc9650666206c5578c1f1ac637246118a79111e249c6574a798f8e150c42c899d17aa329c6528a7912fd31be5fd826916220f0c40d8ab3185a31341878a81150a123c55f8a7315d22c344188dc91776113c5a34d3197f62acc6168c4d061e2a04542848f157e29cc5748b0d165e353466b8807917a34c440349f597f631341878a811296320c45889f5150a123c5598aaf185a0fd44818c6f04ae117452e8a2f180e28dc604893d1b1e2b3c6cc8ce513ee1b5c22d83d51955366669c8aae959f227c5598cf9155e36ec5678c4d061e2a04641890311622f4c557892703922c5c629807119ca2b046cc89f70bfe372c22d4acf9a7231fa672c8b119c931be44f8c4d061e2a044a58c83120621645598cf918de31fc0e48acf03922abc493885907ea36ec0608ca50c7e314c6398071199e26542d68af4999f36ec626830f1502320c48189f5155e0fd466784ed0b5a2bd2667cbd3189a0c3c6678945158236646e64acf955e249c1fa8ae104062dd45678af5132a329c6d48c730c7d36a655783f515c2285c1018b7514122b3c57a84ed1b51333e55783f514122b3c57a8bb7134634224a5cbfb156630b44068a511b7e21ca637cd39155d310e5fd88bd1176310a5d5c5ad1755279e557806513cd2fde30e8c6f17ed26f64a589bc9a37346c44f494b913e252c68d4d09913e2acc6848cf914cd31365598bd519e933c65748c17128631346784cdd99ba227a6a6cb2f1a9a333c451c8a31a62288240cca6512962a6266bc8bb14eb29d46a64aad97f62ab466b881894272a2c5098ad9117a22ec511887298a32fec2b782c1181e2b9c456894918152ca645e88bb10e52b5650880ff07ea2abc56a8b290c7e331457a80c110b2329444f80ff15662abc56a888b15c233e40e481cf18fd2b5607f8bd5155e1bac55a8ad518a231e444f80ff156633e4047823118fd31e644f8c5110b203fc5598bd50dd62b545578ab519f22ca463c8d3b113e03fc5598c51155e2ad467c81c9046231fa69dc23118fe249c69d897d12f6300c4288bf4959f2acc1a88c8098a3216407f8bd50dd62b545578b290c7e0fd462880fb133a247c57a8d11132a26845678cbf107a2104613884f1809342655988f11901313645e88bb1899) (ReplayFast.packedGroup 6 0x34c44d0845d0322301c51b89bd103221ec4308c011516280c38c8ab118761b344fb48bf917e243c48889bd103229b412b8a5b14ba2ebc4db8d15151626641258a34926324c45694d8399ea352c5928a87155e28446c18a73157e343c2478923150a241c50f8aa70c62269c43d89bc9b072b645088aaf164a2a1c67a8d4b1106360c5698a9916ea2acc5428b59154e36b44d2893115a5269668789a513322d345458d1f14ba095c6cb8818934b2b6435c89a51b5a2edc4de8a65049629b454582570e3229744768a5918862ba42988d4d0e02258c5c94ab394d229244988af69b0729a45698a49169e24c457b488394d233d46a58ad315322c945438aaf14222dd452488831b062acc480890f1aba215c6628d0f12b62bdc5398b5919be2dd45ac8ba913622b4c54388831b0624044e78bab15d223b44e489af0ade2aa45f088ad116e302a66fcaa7076e1ae466f8bd1133617fc5748a0b1241337e1db86b919be225c5e8485799ea352c5698b25150e220c54c8ab3155e2b6466288571a1e2a2a42bc99910ae26f41258cb29abb24046a58ad3164a2a1c5578a11087e35745698a871106287c54f8c369abb35744a28a6915b22dd45248a09175236b45ac848f15ee31ac55f8d5715160ffc42e8a15113237026aeca6915a624846ae895a986f29a40c88c37146611746038257150e1c5c5ba8a49115e3314687895b15ee29cc40f8b59099a2f342248c4316e22d6c6a64bcd832228cc5e68bcb00ea23346a64b25964a36bc67a4b75906633d45ba8d4b15a635ac4de4ae995d2305c4a1882d16522a6a5bacb75110a2b4a5baca69137a29245ba8903169e28bc5578af696eb26f440c8b7503d22abc5938d0f145f331442c89a3141e20cc67a8a99145e2acc43d884318012c9e56c8b2715152dd656c8b75113a2b645ba8aaf137a283c4a68a8b1a1e28bc4198cf4913b227455789bd0c46268c4b78d0f133a21644ca8cc51a22329c4138b9b176e006465682ef186232f441e8bfc913b2c9c545494d8c46215c4cc8cb296eb26f431189a310322dd451d8d1f1a2a2abc5a689c9129a22745078a2f106633d24a6c94d176e29cc678489d937a20645ba8a3b1a2a272468f8aaf169a188c4d18d0f14e633c45088bb699e30cd46784b7590320da436c8b74969b29a44ca898f169a294a586cb0d113a0c3c540897a913b2c34574889d14e6343c41988a91a2e33d244ecb0d113a22a44198cf515c6222c45f81cf12452b8e571875f143522761878a8115d229cc55f8a85091d25ee542848f157e29cc57448a9906622a44bd830f19ea2a6454381c9113a21644be497b961a2ba45398abf091e2a04542497d994e32944be897b01822acc0478bed10a23002454cb0d1152343c55f848f150a2a04557830e915329cc5744c99938a1c6464c48ab915622a45b94a6994d22b62635c999132a31aa5bec44f16f922162d6860b110936b62e68818955f2a3c08f8065155e33d25d4c1e91031305608f80651829365e2e68a6c945f2b4c491801b143d25366878d11129921861258999146934f669e886099bf337c5174db19a7a36c25d5cd97175536765d48d9c946b28d46d64d119a7a344266bcc2d19ad2bb66168aec96c32d845e94c43985a310a413c8271755331669e8cc499e330b46784d6b9ad62eaa5fdcc2d17f52c9e51a8b2699ef30b467b497992f22eaa68ecc2d1a39355e69e8d569ab335645d548d79a7a235a683ca351a0d2fb65f68baa901b320c40648099012304a5ebcc2d17ad29f653e880c981730b46054a9b985a2a6a574cc2d15d130066008baa926334f44984cb3946a32ca653cd3d194d329669e8ca497772ea45dd4bb799be2eda64fcd3d193d285666f8a149737337c5cd4b93916a2e4a5e8cbd1171d2e3666f8b8c96fb2ea45be48439a7a2eac4218841194a329c06689789abb283c6ae883317cd35766ae8baa97cf360c67a89071245207e5408921061e10fc5434c6b95ee31aa5e9cbd310192ace5598cf89b8334f46e0496597522eac4b2881f17ce25b443185a317da216c5c18bf7177527c645a896113e12ace5718a1f143529d66168a7499bf0b0c5d54bd18e922eaa69ec7a3175528d607f8baa916b06bc5d54ba98b1a2eaa459c8b3116a2ea256ccc2d15b122f661688bd000e28d2406cc2d101921861998860978322a44558bc092472eac3d18ae31246331450d4a1f920e287a557cd3d155d22164428aae964b2c945574cd199a22aba616cc2d1a962f426cbc0611b2d2f466168bd11b5e337a5e8cc2d17a2248c55987a315960c3c5408a63151e30b2531c93112b528be4d28a2e90c326544308ca697a330b45e88a8f14c52f465348bd1161a2844616892315661e8c6658a2310b2265465388450666322468188a3156e24ac4e4865909fa2c0a531cc2d14c636bc66f4a6394c62b2c1878a81103a320c4818a6917a22c3444088a3185a248c665885f1036168c495895f182e216c5e98c2d15661634565830f15022eec5c186270cda2b024afc5a3185a2acc0d7899b12be313a40eca6917a22c3444088a3103a36bc616481d99be216c6168ab30b1a168c40e488194c629a461689231102298c5348c2d12462acc07f8acb061e2a046658a23120a320c4168c89149630b44918ab315960c3c54088f911ea21cc2988a7d1ad6299a439c4fd17a2)) (q (ReplayFast.packedGroup 4 0x20c42b789f1193233725beca7d16fa33e2640ca8f190133e63dc8a8f19f12df65be8965106129265428a4915ee2a3c68d48ad8cce22b46068c0b121e22cc36e89869b3b2cbc6ce8ae896fb19b42d18b7c9b4f369c50888591322217464f807b1a0d369e6d38a8090b32a146d38a4915ee2b64508848f10b234446538a8514922bdc4e58b35142221641998ca50e3e206c5dd4b35966a2cba653ca5313822cd45978333194e329406680c110363564668889312f124de49b8659155228ec45c8667001a2f0259aca111a222a142478a5303c2235c57489370cb22aa451d88b90cce00345e0cbc1166a2f5a597cb0d150a123c5978a7519ae201a592cb2516c12a06540895b14d12036540880c950b2a045424a7d950229f2418c831105e2d1a529ca5314d12b665408ad9150a123c55f8a8a99f333e463f4ae995022a142478a7315d122ae5408a85091e22ac539cabf14e522ae54088ab150a123c53a8bfb19ed2a0654088ab964a0c3a46bc75b11ad35ee4e081e11af622ac1c48949181530364568d5b181929265248a68964b20cc5348ad9164a2a1c5578b75149233d46a58ad31106360c4988d0f15ee2d645a78dad044222fc5348ad916ea2abc5248a11164a2a1c67a8d4b1106360c4988af716b22d3c1108dad1a1e2b4c48b8915143e) (q (ReplayFast.packedGroup 3 0x2b645978a8514912cbe5088a491a7a2cba542ca85091e344452989c103c2235c49b8ae89a7b34f46d34a4994922b64540880d1b4e35ac53e8c81193230542b7480d901a2c345088da713462a142478cf9131e22c44e28531161e14c4542848f138a22f453a88b11b4e268c435899b00c62edc5c68a09141a325c2b782c114762b9c006880916e635ec38c822f14a630ec2ed83a516492c3e5748b0f05b62bea4c7ca7d0c4613b45db898f1336294c5748659198d2c365978b0d16fa20344e288df136221ac6d38a0f0f7220cc57687ad120622942b78aa914ba22b2419cb0d10662cbc42d880d1b4e2ba44558d9d1a3a) (ReplayFast.packedGroup 1 0x5088ad9150221746d38db100f63282540ca8115b2369c4cc8a3504962a3c68d4ad99422))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20006040000010000040180011000004000040440000000040400800420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20006040000010000040180011000004000040440000000040400800420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
    exact eq.mpr (j19.mpr trivial)
  exact peel_all [8,29,34,47,58,66,102,106,114,134,156,160,175,176,186,208,234,241,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b104,b117,b120,b121,b128]) rfl
