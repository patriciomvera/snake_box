import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56515293)) (leaf 931005867666333555936184696888)) (.fork (leaf 464852542219) (leaf 472235418401))) (.fork (.fork (leaf 4227393) (leaf 8246941245443)) (.fork (leaf 437603017411) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 4391265) (leaf 46440415236)) (.fork (leaf 76425118900227) (leaf 100615985504407))) (.fork (.fork (leaf 112706183635021) (leaf 112711552966797)) (.fork (leaf 134702322458677) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 91819355463811)) (.fork (leaf 443643552467) (leaf 54155709))) (.fork (.fork (leaf 106115288719541) (leaf 58384695)) (.fork (leaf 135805189939383) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 15976151900248694787)) (.fork (leaf 4424105) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 47834058006599) (leaf 136905775554793)) (.fork (leaf 4292939) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 103916265447477)) (leaf 56892171)) (.fork (leaf 50601672770) (leaf 452637237995))) (.fork (.fork (leaf 114912723574861) (leaf 43085619283)) (.fork (leaf 940910596906454227163330347068) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 121510062301261)) (.fork (leaf 655) (leaf 7147429601283))) (.fork (.fork (leaf 123709622493337) (leaf 4456873)) (.fork (leaf 1143928535060736335292688089166) (leaf 12644987756547))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4473301)) (.fork (leaf 120406926319643) (leaf 123709622395033))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 133)) (.fork (leaf 464718308107) (leaf 4571575)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4309291)) (.fork (leaf 70926889525345) (leaf 55237185))) (.fork (.fork (leaf 124802288099427) (leaf 54319569)) (.fork (leaf 51944013910) (leaf 58384705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 70926889590881)) (leaf 53942691)) (.fork (leaf 1049843277800734667185862017064) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 460288582399)) (.fork (leaf 4309265) (leaf 55630449)))) (.fork (.fork (.fork (leaf 4407735) (leaf 4407803)) (.fork (leaf 58399683) (leaf 140200686117023))) (.fork (.fork (leaf 44535523156041) (leaf 4456897)) (.fork (leaf 57088803) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 871577492225609516479488393296)) (.fork (leaf 641) (leaf 455858856691))) (.fork (.fork (leaf 4538779) (leaf 66528306044981)) (.fork (leaf 29140078370853) (leaf 140200686117047)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 68725718491165)) (.fork (leaf 4555201) (leaf 26))) (.fork (.fork (leaf 4358513) (leaf 53188935)) (.fork (leaf 4276521) (leaf 29139004465157))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 55531042086981)) (leaf 841863303177095435342177665044)) (.fork (leaf 4571549) (leaf 112706183602245))) (.fork (.fork (leaf 54352341) (leaf 4440451)) (.fork (leaf 141304358772929) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 58384713) (leaf 56351433)) (.fork (leaf 56908557) (leaf 441898509007))) (.fork (.fork (leaf 7194383321030331514884) (leaf 817101480593356630685620125706)) (.fork (leaf 639) (leaf 113810124972175))))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 40133315338247)) (.fork (leaf 1158785629363652716749034520660) (leaf 4309289))) (.fork (.fork (leaf 4391269) (leaf 37933755179011)) (.fork (leaf 98) (leaf 141303956119769)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 452771472107)) (.fork (leaf 1059748007188411278803332268172) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 4587981) (leaf 55810695)) (.fork (leaf 469282267927) (leaf 713101823203226734181224775704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(monoC true 20 7 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1188490447982663666200514658400)) (leaf 85214231765019)) (.fork (leaf 127008828317795) (leaf 99513654517813))) (.fork (.fork (leaf 4358521) (leaf 698225385127853240133640929290)) (.fork (leaf 80823433846787) (leaf 4522453)))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 4301323)) (.fork (leaf 35738356228129) (leaf 53332555735117))) (.fork (.fork (leaf 136901614280873) (leaf 39192829977)) (.fork (leaf 52822711) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 53332287332425)) (.fork (leaf 4235779) (leaf 4465183))) (.fork (.fork (leaf 139104664330421) (leaf 100615582834823)) (.fork (leaf 62129453998121) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 440690401997)) (.fork (leaf 841863304062539150880236142612) (leaf 451026428647))) (.fork (.fork (leaf 623) (leaf 4440549)) (.fork (leaf 46843117578) (leaf 99509896421429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 56924943)) (leaf 4456953)) (.fork (leaf 53332689936415) (leaf 4407687))) (.fork (.fork (leaf 4325659) (leaf 40133315338245)) (.fork (leaf 139103053652125) (leaf 4227369)))) (.fork (.fork (.fork (leaf 4399639) (leaf 141304224751809)) (.fork (leaf 473577759523) (leaf 55974555))) (.fork (.fork (leaf 120407060602907) (leaf 470624609051)) (.fork (leaf 4440573) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 25839664226311)) (.fork (leaf 123709085556881) (leaf 4211043))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 114912858316945)) (.fork (leaf 4210987) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4571563)) (.fork (leaf 665) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 58203051) (leaf 125906229502117)) (.fork (leaf 436126442177) (leaf 70927023824991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 657)) (leaf 4456921)) (.fork (leaf 140204578660475) (leaf 124808731320451))) (.fork (.fork (leaf 55450203) (leaf 4522493)) (.fork (leaf 4424161) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 55433817)) (.fork (leaf 85214097530891) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 17043571204103) (leaf 4424081)) (.fork (leaf 45501833335) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 473980461859)) (.fork (leaf 53332555767837) (leaf 42951385169))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 80823165411331)) (.fork (leaf 68725718556749) (leaf 58219437)))) (.fork (.fork (.fork (leaf 54139323) (leaf 4538755)) (.fork (leaf 101716973494325) (leaf 124807791796355))) (.fork (.fork (leaf 4210971) (leaf 57252663)) (.fork (leaf 130304007577645) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 841863304062557166928214392852)) (leaf 452368769771)) (.fork (leaf 56187573) (leaf 70926084087873))) (.fork (.fork (leaf 476933612333) (leaf 4358465)) (.fork (leaf 5014110) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 4391291) (leaf 62128917192781)) (.fork (leaf 46734143692805) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1104319288916514748262167855166)) (.fork (leaf 106114751766673) (leaf 4555261))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 139104127393965)) (.fork (leaf 437334549187) (leaf 4555259))) (.fork (.fork (leaf 55220799) (leaf 106115288703145)) (.fork (leaf 124808194449539) (leaf 4522395)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 139103053717709)) (.fork (leaf 100615985488007) (leaf 35738356146207))) (.fork (.fork (leaf 575) (leaf 29140078338053)) (.fork (leaf 4473241) (leaf 4489631))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 140200551833759)) (leaf 58383297)) (.fork (leaf 64328477483107) (leaf 51132995575837))) (.fork (.fork (leaf 54696447) (leaf 141304358969537)) (.fork (leaf 68727329169461) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 4522465)) (.fork (leaf 4538777) (leaf 53385567))) (.fork (.fork (leaf 57056031) (leaf 57826173)) (.fork (leaf 139103322218701) (leaf 4358443))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4456943)) (.fork (leaf 136905775308983) (leaf 136905775440055))) (.fork (.fork (leaf 94018647187587) (leaf 70927023825007)) (.fork (leaf 58186665) (leaf 105014032031887)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 43488321625)) (.fork (leaf 130) (leaf 55531042054213))) (.fork (.fork (leaf 42334217707533) (leaf 4243757)) (.fork (leaf 45631544647683) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 138003542139035)) (leaf 990414901474535384244131266576)) (.fork (leaf 14844279480323) (leaf 69825498701903))) (.fork (.fork (leaf 122606218076303) (leaf 140202699579551)) (.fork (leaf 24740152582149) (leaf 4538849)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 122606218076311)) (.fork (leaf 53959077) (leaf 85214097530899))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 70925010083873)) (.fork (leaf 58006419) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 135805190037671)) (.fork (leaf 4325697) (leaf 4342045))) (.fork (.fork (leaf 122) (leaf 1188499817268455153417690808416)) (.fork (leaf 4391267) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 58384727)) (.fork (leaf 101716973658265) (leaf 139103322218709))) (.fork (.fork (leaf 444985893593) (leaf 62127843418185)) (.fork (leaf 454248047345) (leaf 34637770743847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 106115288703129)) (leaf 103915996995637)) (.fork (leaf 44) (leaf 4506027))) (.fork (.fork (leaf 51809779796) (leaf 681)) (.fork (leaf 80814775779332) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 4268551)) (.fork (leaf 53332287348809) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 53017886822) (leaf 55530236715013)) (.fork (leaf 70926620958785) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 53331750412365)) (.fork (leaf 57613155) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 48453926946) (leaf 141303956119745)) (.fork (leaf 57645927) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 99513654550581)) (.fork (leaf 4473315) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 469013799703) (leaf 4334095)) (.fork (leaf 4407719) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4456849)) (leaf 4596271)) (.fork (leaf 141304358969569) (leaf 467671458581))) (.fork (.fork (leaf 62127843418129) (leaf 4276579)) (.fork (leaf 1010224360840251973481320841240) (leaf 4358445)))) (.fork (.fork (.fork (leaf 4440491) (leaf 54335955)) (.fork (leaf 4227429) (leaf 57809787))) (.fork (.fork (leaf 54663675) (leaf 463107498759)) (.fork (leaf 4530727) (leaf 58039191))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 1267728283084220674327277207680)) (.fork (leaf 128108608643271) (leaf 72019286777859))) (.fork (.fork (leaf 4506083) (leaf 70926889590897)) (.fork (leaf 4440531) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 69825498701855)) (.fork (leaf 69827243729007) (leaf 136904835670185))) (.fork (.fork (leaf 57662313) (leaf 43354087511)) (.fork (leaf 4342043) (leaf 66528305913909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 931005867666333557036501762104)) (leaf 101717107974313)) (.fork (leaf 4292907) (leaf 54893079))) (.fork (.fork (leaf 4489723) (leaf 57730333745161)) (.fork (leaf 86322065793051) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 72018749874179)) (.fork (leaf 931005867408065628105368862776) (leaf 4374811))) (.fork (.fork (leaf 44964896879) (leaf 4587993)) (.fork (leaf 911196408632676376074215096368) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 56138415)) (.fork (leaf 66527500738601) (leaf 66527500738633))) (.fork (.fork (leaf 4571523) (leaf 53401953)) (.fork (leaf 645) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 472369652513)) (.fork (leaf 4243835) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 53205321) (leaf 24740957921293)) (.fork (leaf 4588001) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4276581)) (leaf 250)) (.fork (leaf 53008689) (leaf 53328528793617))) (.fork (.fork (leaf 4456857) (leaf 4555265)) (.fork (leaf 35736342732817) (leaf 4325753)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 812149115899509319876720771140)) (.fork (leaf 583) (leaf 43891023967))) (.fork (.fork (leaf 4374801) (leaf 136904298930389)) (.fork (leaf 62129454227497) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53582199)) (.fork (leaf 58384693) (leaf 127008962797667))) (.fork (.fork (leaf 4292987) (leaf 62128917192721)) (.fork (leaf 48934106603603) (leaf 577)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 742796666782183246296282071052)) (.fork (leaf 123710025212113) (leaf 4440477))) (.fork (.fork (leaf 647) (leaf 66527500509225)) (.fork (leaf 67627683438675) (leaf 633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 53975463)) (leaf 52231030431771)) (.fork (leaf 4522451) (leaf 128108474425541))) (.fork (.fork (leaf 42145980485) (leaf 57731139051561)) (.fork (leaf 1044890913106887354177939357734) (leaf 4243741)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 767577834835439091427274276886)) (.fork (leaf 16079734143533146123) (leaf 127004935774343))) (.fork (.fork (leaf 53565813) (leaf 139105066262651)) (.fork (leaf 87420906365063) (leaf 4260209))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4440493)) (.fork (leaf 4432411) (leaf 4374817))) (.fork (.fork (leaf 4374827) (leaf 56498907)) (.fork (leaf 52229017165851) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 4506029) (leaf 48185458718)) (.fork (leaf 91818818592899) (leaf 4588003))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 56335047)) (.fork (leaf 1158785629363639204299945443412) (leaf 737863646672391243276268879882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4473257)) (leaf 599)) (.fork (leaf 45636067449) (leaf 460154348287))) (.fork (.fork (leaf 70927023808577) (leaf 141303956185305)) (.fork (leaf 4407759) (leaf 625)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 141304358985919)) (.fork (leaf 935920755438411884356153589818) (leaf 51132727140421))) (.fork (.fork (leaf 4243837) (leaf 4456929)) (.fork (leaf 4456961) (leaf 643))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 14844816416771)) (.fork (leaf 68727597867061) (leaf 4391293))) (.fork (.fork (leaf 40132468775) (leaf 44025258081)) (.fork (leaf 98416693764227) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4227441)) (.fork (leaf 635) (leaf 62127843434573))) (.fork (.fork (leaf 34636696870935) (leaf 827006209981051255601953849358)) (.fork (leaf 1188499817268446144018875940960) (leaf 51129505521691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4260113)) (leaf 62128917192777)) (.fork (leaf 99515801968661) (leaf 4440499))) (.fork (.fork (leaf 4563499) (leaf 66526963769417)) (.fork (leaf 121509793341517) (leaf 4489645)))) (.fork (.fork (.fork (leaf 689) (leaf 792339655980340863884071403552)) (.fork (leaf 18143888236565) (leaf 100617327796375))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 442032743119)) (.fork (leaf 53332690001951) (leaf 55040553))))) (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 911196409186092209084383756336)) (.fork (leaf 1143928535577249675705230868558) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 43756789853) (leaf 1158778375661147563935220793428)) (.fork (leaf 99517413531813) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 55827081)) (.fork (leaf 58384761) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 453979579121) (leaf 58384657)) (.fork (leaf 120407194820635) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 585)) (leaf 42336097181701)) (.fork (leaf 99516339658901) (leaf 134702322327605))) (.fork (.fork (leaf 67627952005219) (leaf 66524279119913)) (.fork (leaf 55401045) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 56728311) (leaf 4391281)) (.fork (leaf 112711552868493) (leaf 70927023743041))) (.fork (.fork (leaf 107211712913411) (leaf 58384765)) (.fork (leaf 136905775440087) (leaf 86322064891931))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 69827243728959)) (.fork (leaf 464449839883) (leaf 4407683))) (.fork (.fork (leaf 58384741) (leaf 70922862583841)) (.fork (leaf 46732801122309) (leaf 649)))) (.fork (.fork (.fork (leaf 4538837) (leaf 1247920940039705221737177612408)) (.fork (leaf 85214231748619) (leaf 40266702889))) (.fork (.fork (leaf 70927023349823) (leaf 4456911)) (.fork (leaf 87421443301511) (leaf 141304224768237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 136904835899561)) (leaf 134705544077493)) (.fork (leaf 58384725) (leaf 226))) (.fork (.fork (leaf 4325757) (leaf 4342113)) (.fork (leaf 1104319288879598739917588643902) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 4309293)) (.fork (leaf 11545476112387) (leaf 2698708711537573147103288501221146424141955106))) (.fork (.fork (leaf 4440533) (leaf 4243813)) (.fork (leaf 66526426865737) (leaf 23641312026627))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 671)) (.fork (leaf 123709890896077) (leaf 43433863553039))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4243789)) (.fork (leaf 4506061) (leaf 985462537371051437238592258062)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 38655893521)) (.fork (leaf 55530505150469) (leaf 4407723))) (.fork (.fork (leaf 105014032031895) (leaf 53328528777233)) (.fork (leaf 114912724066449) (leaf 4309347))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4407779)) (leaf 4325755)) (.fork (leaf 57105189) (leaf 4538781))) (.fork (.fork (leaf 4587983) (leaf 56711925)) (.fork (leaf 68726792233005) (leaf 4440571)))) (.fork (.fork (.fork (leaf 154) (leaf 106115691372703)) (.fork (leaf 4424129) (leaf 30239321546759))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 139104127590573)) (.fork (leaf 140202833862815) (leaf 443777786579))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 106114751766697)) (.fork (leaf 52212482138) (leaf 137997233135739))) (.fork (.fork (leaf 49796268086) (leaf 140204578693311)) (.fork (leaf 4489643) (leaf 4563499)))) (.fork (.fork (.fork (leaf 53598585) (leaf 14844413698051)) (.fork (leaf 4424149) (leaf 70926621089889))) (.fork (.fork (leaf 136905641205941) (leaf 4473271)) (.fork (leaf 141304224555201) (leaf 112713163448397))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 54499815)) (leaf 55958169)) (.fork (leaf 990414902064898750246514917392) (leaf 4505987))) (.fork (.fork (leaf 58384681) (leaf 62129722466349)) (.fork (leaf 69826572574767) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 58384669)) (.fork (leaf 1188499817268455153417153937504) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 134702322065461)) (.fork (leaf 35736342749201) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 70926889394241)) (.fork (leaf 53332690018391) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 99513654485029) (leaf 42414448713)) (.fork (leaf 54494462076) (leaf 4424089)))) (.fork (.fork (.fork (leaf 52828443) (leaf 136905641074869)) (.fork (leaf 140204713140347) (leaf 4473337))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 55417431)) (.fork (leaf 4260161) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4489665)) (leaf 1049843277800734667185996464168)) (.fork (leaf 139103322218653) (leaf 432904823479))) (.fork (.fork (leaf 16079800114231795843) (leaf 68725987057741)) (.fork (leaf 434515632827) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 54860307) (leaf 4243739)) (.fork (leaf 99517816021045) (leaf 101717107974297))) (.fork (.fork (leaf 56548065) (leaf 1267728283084220669928156954752)) (.fork (leaf 4587989) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1084509830362490931463398277174)) (.fork (leaf 137997098901619) (leaf 4292929))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 931005867666333557036501631032)) (.fork (leaf 137997233119347) (leaf 4571571)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4325717)) (.fork (leaf 35738356211759) (leaf 112705378295821))) (.fork (.fork (leaf 4391295) (leaf 476665144109)) (.fork (leaf 53330676293649) (leaf 118207768879239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 33538661785629)) (leaf 4596271)) (.fork (leaf 95115071037453) (leaf 50467438656))) (.fork (.fork (leaf 42334217805837) (leaf 4235779)) (.fork (leaf 54532587) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 41877512257)) (.fork (leaf 70926621089897) (leaf 4456951))) (.fork (.fork (leaf 31339772813353) (leaf 451160662759)) (.fork (leaf 69823350956063) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 74225826193411)) (.fork (leaf 136904298930329) (leaf 66524816023605))) (.fork (.fork (leaf 450892194535) (leaf 4571545)) (.fork (leaf 99509627953173) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1109271653573446052925511303232)) (.fork (leaf 138003407855771) (leaf 50064736314))) (.fork (.fork (leaf 4473321) (leaf 1010224359954776731096469012504)) (.fork (leaf 4522491) (leaf 54843921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4555257)) (leaf 103915996749877)) (.fork (leaf 4325729) (leaf 62129722662957))) (.fork (.fork (leaf 48934106603593) (leaf 4374825)) (.fork (leaf 54303183) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 476799378221)) (.fork (leaf 55073325) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4292909) (leaf 792339658304644129070137147424)) (.fork (leaf 53332555767885) (leaf 66528037642313))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 87421577486363)) (.fork (leaf 121509793800269) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 134702591025205) (leaf 871577492225609515379708264480)) (.fork (leaf 134705812644067) (leaf 56875785)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 53002939)) (.fork (leaf 455456154355) (leaf 443375084243))) (.fork (.fork (leaf 4530727) (leaf 4538829)) (.fork (leaf 461765157637) (leaf 99517815234611))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1105924)) (leaf 70927023743073)) (.fork (leaf 48051224604) (leaf 38521659407))) (.fork (.fork (leaf 4260137) (leaf 4456919)) (.fork (leaf 1267728283084202655529647472768) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 4588029) (leaf 54680061)) (.fork (leaf 53331750035473) (leaf 67627683438643))) (.fork (.fork (leaf 70926889525313) (leaf 134702322573365)) (.fork (leaf 965653078595662189055595044870) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4424093)) (.fork (leaf 58022805) (leaf 4571565))) (.fork (.fork (leaf 53926305) (leaf 128108608643239)) (.fork (leaf 141304358985975) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 601) (leaf 85221614641283)) (.fork (leaf 4555177) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4571573) (leaf 4227453)) (.fork (leaf 4407743) (leaf 53332555702301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 112705378295877)) (leaf 55056939)) (.fork (leaf 1079557465668652625655670014100) (leaf 123709890863261))) (.fork (.fork (leaf 57285435) (leaf 53746059)) (.fork (leaf 615) (leaf 447939044063)))) (.fork (.fork (.fork (leaf 4358499) (leaf 57269049)) (.fork (leaf 4211023) (leaf 16084238292916330507))) (.fork (.fork (leaf 130307497500845) (leaf 64328208916533)) (.fork (leaf 4555181) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 455590388467)) (.fork (leaf 448207512287) (leaf 56695539))) (.fork (.fork (leaf 4571561) (leaf 54483429)) (.fork (leaf 54876693) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 172)) (.fork (leaf 871577492225609516479488393248) (leaf 52642485))) (.fork (.fork (leaf 44535388905489) (leaf 1242968575345848894931856703606)) (.fork (leaf 629) (leaf 1158785629363652716749034913876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 871577492225609516479219892256)) (leaf 99513654485013)) (.fork (leaf 4555179) (leaf 4243797))) (.fork (.fork (leaf 4588005) (leaf 475322802985)) (.fork (leaf 792339658304644129070137081888) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 4489677) (leaf 4506085)) (.fork (leaf 70927023611969) (leaf 123709085573325))) (.fork (.fork (leaf 55614063) (leaf 1193447346517305449837751713954)) (.fork (leaf 56171187) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 140204444672231)) (.fork (leaf 22541129293829) (leaf 70925010329689))) (.fork (.fork (leaf 55530505183301) (leaf 757673105447744466510940487698)) (.fork (leaf 40134925950981) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1168690358751333830316596461656)) (.fork (leaf 4506001) (leaf 139105067032699))) (.fork (.fork (leaf 141304224751841) (leaf 87421577519247)) (.fork (leaf 58384685) (leaf 4374849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 140204577906811)) (leaf 4571537)) (.fork (leaf 68727060930605) (leaf 136905775325399))) (.fork (.fork (leaf 100616656707719) (leaf 47245819920)) (.fork (leaf 139100905971885) (leaf 4292989)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 4506063)) (.fork (leaf 48856629288) (leaf 39058595863))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4342033)) (.fork (leaf 40134925950983) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4227357)) (.fork (leaf 118208171548823) (leaf 95118829920301))) (.fork (.fork (leaf 4538769) (leaf 55990941)) (.fork (leaf 70926889607285) (leaf 112706183602251)))) (.fork (.fork (.fork (leaf 4424193) (leaf 5021748)) (.fork (leaf 52883652708) (leaf 56154801))) (.fork (.fork (leaf 40133852274697) (leaf 440556167885)) (.fork (leaf 66527500640329) (leaf 4292941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 7129)) (leaf 653)) (.fork (leaf 1247920940039705221736103870584) (leaf 4211027))) (.fork (.fork (leaf 4374829) (leaf 1010224360840251973481186525208)) (.fork (leaf 56531679) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 55794309) (leaf 97318390243373)) (.fork (leaf 62127843385361) (leaf 4522393))) (.fork (.fork (leaf 35738356211743) (leaf 466194883345)) (.fork (leaf 4522397) (leaf 4587987))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 136901614280857)) (.fork (leaf 53823291506) (leaf 53689057392))) (.fork (.fork (leaf 52228882915343) (leaf 130305886822477)) (.fork (leaf 53778831) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 4489629) (leaf 40134926016521)) (.fork (leaf 47830836371463) (leaf 58384753))) (.fork (.fork (leaf 53330676293661) (leaf 41743278143)) (.fork (leaf 448073278175) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 49259331630)) (leaf 1054795642494563965795006758954)) (.fork (leaf 53330676293663) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 56367819) (leaf 99513654485043)) (.fork (leaf 4309361) (leaf 58384671)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4506089)) (.fork (leaf 101716972740661) (leaf 95118293082253))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 62129856700463)) (.fork (leaf 1084509830362490931464203714614) (leaf 46173003905))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 470758843163)) (.fork (leaf 4588027) (leaf 54712833))) (.fork (.fork (leaf 4571585) (leaf 478410187567)) (.fork (leaf 1247920940039705215139034103928) (leaf 99509359386645)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 117110136316053)) (.fork (leaf 473846227747) (leaf 57072417))) (.fork (.fork (leaf 55528894341157) (leaf 54628696190)) (.fork (leaf 822024830477183337389646970892) (leaf 437468783299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 473711993635)) (leaf 4571547)) (.fork (leaf 70926889607261) (leaf 116008879808643))) (.fork (.fork (leaf 435992208065) (leaf 55777923)) (.fork (leaf 72019286728707) (leaf 4211019)))) (.fork (.fork (.fork (leaf 4473219) (leaf 435857973953)) (.fork (leaf 136901614297269) (leaf 478275953455))) (.fork (.fork (leaf 22541129293831) (leaf 4522489)) (.fork (leaf 443509318355) (leaf 112707257475149))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 34637770743823)) (.fork (leaf 4374813) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4424185) (leaf 4227345)) (.fork (leaf 1015176725534081272640691126410) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 55024167)) (.fork (leaf 4432411) (leaf 85222151577731))) (.fork (.fork (leaf 461496689413) (leaf 5014111)) (.fork (leaf 4358525) (leaf 836910939368709853920291733522))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 123709890928845)) (.fork (leaf 113809185431687) (leaf 679))) (.fork (.fork (leaf 128108608430249) (leaf 4506023)) (.fork (leaf 53331750395977) (leaf 53221707)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 70927023808625)) (.fork (leaf 4497955) (leaf 466060649233))) (.fork (.fork (leaf 51407077454) (leaf 4505999)) (.fork (leaf 955748349207967563039883952259) (leaf 140202699514015))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 125909315919971)) (.fork (leaf 4407711) (leaf 135805324288227))) (.fork (.fork (leaf 138003407790235) (leaf 35738221977645)) (.fork (leaf 55253571) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 467805692693)) (.fork (leaf 35737953558581) (leaf 57990033))) (.fork (.fork (leaf 4440475) (leaf 139104933028021)) (.fork (leaf 445254361817) (leaf 87421711769627))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ec4c04a1b92fe05ec4c04a1992fe0b644c04a1792fe00544c04a1592fe20844c04a1392fe161c4c04a1192fe0aac4c04a0f92fe10544c04a0d92fe17a42734a0b92fe0d0c2734a098f2225fa503c4ef12fd2816111897e940715841df82c49403169c4c049ff860a26024fec045130127ee3fa898093f315444c049f784fa26024fac9810062085244ec89d130127ce4c0857f042927c6291898093df196c4c049ed81de26024f5c713130127a60cd898093cf0bfc4c049e592fe162c4c049e392fe0abc4c049e18d7226024efc981082e25fa4eec981029625fa4edc9810ede25fa4ecc98109aa25fa4ebc9810c1225fa4eac97f06b626024e9c981013a25fa4e8c9810f9225fa4e7c9810a5e25fa4e6c9810ff625fa4e5c98103de08524e4c9810bf20852448c8911301271e4c0820312fd27161b18980938702944c049c18fa226024c8c99101e526fe3288220937b0c841a549bb802626e615f83f892eb25d44b8880f006a1164123824f03d204e42b78978936f18e44c0889d130526ce4cc899d08221ac43e0809508da1fbc4be49b58e1e14cc21089ab128a250c2378355136a25c44078975128a07a409c856f04e625e41b0824f056211641c881f501ea26ca4dac247006a0bbc0fa824f01ea227c4c9c2f7132606524d9c3f1032926ae3778945135526c60f685f5126624dc37849af83aa06524d6c6ef13571d1c0ca49a98f82269e23687ee934b21640db49a38eda134c10549858f36261441f88410e460f240368388930b25bc37380cb0c5601b43918845079126864cc899d134210443e0846d0d6202544be87ef039a01b44c283c910e2240c10349858a4e10443e0846d012a1ac44c249a1933a26643588411012a21d443c899f840e23fc26e49998a4e26760ce8685039a1e6c4cd899d108221144cc499d933a08b42e8868504f207343ea806d11be0f224cec0cb07121b9c4b7883f0e46236446d83c90faa13ec13c85d09337210c4238999900e25bc39189978c561b9a4cac24705de0d524c9c3f10c6926461a782a501b21784405848701561e0c06086da931f0d3c4858905131d261e37784a70e8e18d44c3498f903a00cc264898d89ba21c4103498b86560f224c4c127072213fc1f8898785ee25040ca498589ba25f448487ef079207340364983839e01624bfc79712fd260627b897f8bbe0ce24bec97d10e221dc10389010fa925f626e88ff120e081c43987d492f70d2c45d85ee92f322f445f8977869625742f749758f6a25ce3ac8971901e0a424b7c561090125b62b9842c92d712f42164969868e10b24b3c039085925963f1842c92c706e42164961885a08640b2495f885a1b5c0b2495d885a0b2c0b2495b88f2139a4acc1a709cd255e2d984e692ab119430949538a8e184a4a8c2750c25253e33f8612929b1874309494b86f6184a4a4c0bd0c25251e2cb8612928b184c10483709287184c3ec83709283184c3368370927f10b40bf80b2927b10b416d80b2927710b400c80b2927310b441280b2926f184c30c82c4926b184c1bc82c49267184c05d82c49263184c36c82c4925f1eac273492d8772139a495c71709cd24a623984e6924f0bc4273492589ce00dc10a492389ce19dc10a492189ce0f6410a491f89ce123c10a491d824a02ca48dc7450165246625280b2922f074c05949158bae02ca489c01f016524461af80b2921f02cc3e686d0921b02cc13086d0921702cc1e186d0921302cc39086d0920f02cc23d86d0920b02cc0d486d0920702cc18686d0920302cc02986d091ff02cc3ff86d091fb02cc30f82c491f702cc1be82c491f302cc05f82c491ef02cc36f82c491eb160427348f38546139a478c6af09cd23be1628145016523b61628765016523ae16284c7016523a622082c491cf0b7416248e580360b12471c2c50e360002470c2c50346000246fc2c50612000246ec2c5009e000246dc2c50ab2000246cc2c50502000246bc0e502c92356385816491a7118c0b248d185ea0592467c7e902c923362a28164919701940b248c9843e0592463c37702c923160b288370859230e0b2859d0859230615e8164917f05941b5842c917b0594135842c91770594339842c917305943438370916f05941f68370916b05940918370916705943a1837091630ccc10a48af80f20852456c7a5042922ae2858214915308dc10a48a78c760852452c20506e1228e1b8847f0c2522860d78370913f0dc40f08612913b206c10a489b842a018c273489989da085244bc2150436139a44ac215016e139a449c215015a139a448c3510429223e20e86d0911b053c368488b8eea1b42444c1fd0da1221e1ae86d0910b028436848838ffa1b42440c2830da121fe3688077016521f636887a3016521ee28486d090f31b4417180b290ef1b4401280b290eb1b4414c80b290e71b4435280b290e31b4420480b290df1b441e2800090db1b4407e800090d71b4423e800090d3046c10a48678e760852432c1c50429218e2e6821490c30c9410a485f80021e4c368485d800213cc368485b80020894368485980ea000242bc7a100012156280800090a715c4000485185260002427c6a10001213600087010589212e000845b0589212600086750589211e000873105892116000848d0589210e000831f058921060008061058920fe000878d0589) (q (ReplayFast.packedGroup 6 0x2bc44048b17962e064a527ca4f06392e3e39c861a971b07a428b4b8b827e1a743c44b89925e136c07f86c0970f28ec1c2895b0e092e1612e8833128d2e0e49783310d22054a5c0c1310f652bde15f86ca937f09cc58181ab025e08e401484c30e2226fc2f889b515ed26564ae834b132a093a5bfc84114b92df61888b7b8baa09924c9c993049d2de61b383ce96ef0e7c53d84dc96eb26e44154989913e26225a4ca57125e0fcc1c28b4895d31c3c2378ae906a92c261b38b09056d2dce16f809095d3258457488bb117a17bc1278a7d162b0bbc0f4824695d32c545744b7193fe20e24d7c9af03092db62028b6c96df0e941a28b6d89761a7c4bd4a878e1e25140c2858506aa11bc5434b6b8cc21ea2543ca87049e207c0ca87c516d316a40ea4b678bba03524c3c98708412d96124800911812d8e377842096c324bc52b86c096bf29941644b5d913e2624158853306c210841398b15130d2d6e532883896b3207c04c4b579142230429a848902d92d5620d816e96a70f9430d4b519356108257ecafd04412d3e53a85e6969b1a5c5a5c4b10c7a06fa588cb110e1d2d261fe8aad09b52d1e36d8621084d2d16046834b12e2145a5a1c3a50bde1a7c1a24adf880a07a412382ef049d2cc61c88b31094d2cae54084a707220ac42998361084209cc3778b2b0bb12c965328b2495b310e456c4ad782b62b5a56ac72715a92c06580802092eb25d4266499983ca26624c4cadf13112c0e581820095ff2bfc27f4b4195be0fc259fc24f0c9e0bbc3004b27964e1bfa543c89f150d264e56f889f13252cf63e2881f049d2cee00183b50b3d2ce61108b3788ce172a59ac2bf08c12cce1da8002919f29bc2bd88cf03152cc6127870f165f0bbc5884b2d94f211d2595c95f0696093c38784bb0b520e9440f87c495fb0c3c57e4b2987f618f2593c5ef0d3e17aa592c8b3116e0012591c103058d23f653188fc962b22fc4af8961069617bc58a870e964317ac3e286ff0d6925e6202834509761a7c4bc4977874a0d1425d869f12ed2c7e0fd851894bb29742d84a819502093a58ec6010c9d2c6e120858295d32ba41274b1987f60e5a58bc6490b792ad655a8998962b29f423784bb06aa0e942c24b138b521762588c35508dd2ace5598782961f28ec3824ab593362ad415b499b9416266a586c241020a2c2e02e84b496130414583c05d0ea9299e53380de960b1f3c4004b0390522c061198aff824e2b7e56f897503e92bf625880e9072e2bee2bb85f095f30d3c152824115db2bb425a4af78aee0c3c57ac4b1072d26b64d686bf007525ce177897301192bce20d855a95e31f9c4c0854295df18343374aed80ba1b6c0828621084e0d9a575c367020a0172574c95f069626563878971132a11ba47ec8fd126e24f40b54ae781a21dea572c78315c71784055848710152b8631a842095bf03d43874add85be0aca56dc4dd15a21b6a56cc4df15af1f6c0da8ad58ace0cec4cc4ad3900e1c8a568ca7b073e1784405848701561e0c06085cb032e119c24c837f0c420aec213860d06ce19bc082831b00ba04c425a87b3048200cc2c1834f0f8203cc236897d0e7e262c3ea87ef039a2aa41104acf8dee1aa2566c41b02cd2b2e54b85909593282c0b04ac78206038a562c6db02e618843644abf957e20fc391838913420e7c2f0880b090e02ac3c180c10db52b0e4618320958328344a182b30b2209743e5866308ba280c47588ef124d2afe4b786e7019626841cf85e11016121c055878301821b6a55eca890fa92aee2f086db10160304243878301552ae646c83c8956f11b42fb8206956b0794405848701561e0c559c0c10db52a4e549883c95630b1c5538158955f1dcc2fd4aad85a2040c392499b94661b324c5c8491316266a555c9f3045e18e418b497d854a1534180846d0f8217dc2c1897c955323744708984954f1dcc0bb4aa591e6256c1c282690cbd2a6e54d865e95470afc41e4aa183061bb43e585bd07f92a7e16f833c953b1dcc1684a9b8f86192441a4a99883610da54bc64903252a562de87250f961dcc37682d10306286426d4a93857e004a548c2d7076a002a547c83d057e20aa4d4c87110e613743ea858313512a363e0846c95172674208839f02a92a263f781cc9333055437d814713312a1e4a1894505ee06543a380d0950b0d2c1278971048e0bba541ca7d0bdd264e4a1894513252a060f4824705de0d54237870e94ff0e9425d834a94fb203c2b7497192e204e24b9c973010929ee3588998933b02544ce4a7981061eba53bc515047929d631f839894e7114c0c64a7185d200ba537c8190af929b615086ac94d7103c0a14a698ec61312533c1ed0be929961a6809294c71ef42904a6184a2196252fc3b101d9297617e803e94b71fb42a54a5987ce047252bc73d093529560e485ce94a70c9c0354a51818e1b8a527c43d02f92936411858894970ab435b4a498eda134a523c1f90c0d25fe209897e948b05244bf4a438ed225fa520c4cb12fd28fe0f9897e947b17fc4bf4a3b92fe0cdc2734a3992fe01fc273492f925e25fa51bc44f12fd28d60c4897e94670b944bf4a31805625fa517c81512fd28b62bc897e94570a7c4bf4a298d5625fa513c40d12fd28960a0897e9447089c4bf498192fe188c4c04a2192fe0e044c04a1f92fe030c4c04a1d92fe) (ReplayFast.packedGroup 6 0xf42e582fb132d2afe55f85cb08ce238c11049a182aa236c4d04abf82aa236c55f49979352088256fc58515be0e9259bcaa9044121364268b37132d213647082209513055446c89a197520e7c4d0499782aa236455f496f932e25ba5aec8bd16b92eb65e68bad08d92f365e68a89109a21044d74bcd9092264c3ea49af900e26124c9c993135e02cc3a482c4935f26bc36886a7016526be000875d0589264e4c989af0002130416249af8da20a740594993816604ac1624bb394ee083a4c5caa9039a238c470854d0fde1cfc4c587d4950f2a1c482896309220974223887d176525c646e8ba913420e7c0aa4b6d94e21e9a543c9a90b9600f428f840b089a01f42ae890504e6098c3bd8a87074a2db42d187e10e1e25c4123899308421f3c40085dd0dee1aa404781970e721afc4a289af0b5223fc47188e100762f345358bd51226241438789a90b9600f428f840b089a01f42ae827304c61dec54383a512e2091c4c984210f9e20042ee86f70d52023c0cb8b6d09322aa447188e1137a2eac0798af902a926f651c890512c6124412e82b30e1e25144d485cb007a147c205844d00fa157413982630ef626bc2d48a87074a25c4123899308421f3c40085dd0dee1aa404786bf007626f45e68bd503be23fc47188e10fc21e2c2d18bd3069612ec53e85ef117e093c17786010c9e055456d84f515a218b45e8892d0a6d2b4653584b90059244e30d89f3122626a40cb87390c361c3c4a289af0b52238c47088bf049e1b6c17786010c9e055456884dd07362aaa489c5ef14fa12ec1a588bd049e1b6c17786010c9e22a40aa8ac315a2275c26e822f00b12db65b6834497a729ac45e89f5049e0bbc300864f11522b0c4ff879902292f3e1178317111e2f3a5e8cbd1145e2cfa5e8c9a9011e065c39c861b13e608bc1cd8316967f295c26d4bd592e2091c5ea4bcd9352172c01e851f0816113403e855d120a09cc131870f12e2091c4c986bf00761dec54383a5128a26bc2d48bcd17ab2f5445f8407167d2f562f78a7d09760d2c45e82e1167d2f364d485cb007a147c205844d00fa1574482827304c61c3c4b8824713261afc01d84210f9e20042ee86f70d52023c0ef877b150e0e944a289af0b52258c248825d05e6111c5e68bd517a217ba5eaca7d17aa12ec1a588bd11522cfa4deca79137a29ac5e649bd94f226a42e5803d0a3e102c226807d0aba241413982630e1e25c4123877b150e0e941a28945128626bc2d489bd17a6244c48289630922097407b8a790b561c6451889a90b9600f428f840b089a01f42ae827304c61c3c4b8824713261afc01d84210f9e20042ee86f70d52023c3bd8a87074a25144d785a90e9623fc47188e1117622fc1a5824f0db612ec17784050c021e2c327815515a2137427a84b908a200b453480890a1d26f62f78a7d0d3e12ec2d1834b117a27d412782ef06aa1804237864f11522b0c4fe82f701a21d1c0ca4bd394f226a42e5803d0a3e102c226807d0aba241413982630e1e25c412389930d7e00ec21087cf1002177437b86a9011e077c3bd8a87074a0d144b1849104ba0bcc223893712622f442f78a7d0d3e12ec2d1834b13ea22c45e989bc97ab0d1449b893114fa1a7c25d85a3069627d45618bd393ca27fc08a8a0907b92f460cb8499150e0e9451c88ff10fa2aa447188e111760d2c36d84bb080a1e2c0aa8af915a203cc26e8bab09ea2f3c29b88f1140a060a5e7c62d0eae00b25e6c9a90b9600f428f840b089a01f42ae890504e6098c3878971048e264c35f803b08421f3c40085dd0dee1aa404781970932077c3bd8a87074a258c248825d05e6111c51c88ff10fa2aa449b893111c62384295868907760d2c08a84bb15e228242028a7d14d21e2c2f786db02aa2be456880f309ba2eac27a88170c5a060c47885369663299449b893101f2290433d498993122cc2549ca511416292454986c6979713c415d499d933a081a53dca4d03b926364f980d703652ad646e822108ce172c55a4a8b82aa242c482839f151629ec4c64bc986160e325bdc9f30d460c2c31781b316f60cba56bc0c115ad2f1e43e81a4978b176c50c87a897871fbc24f4bc18f6e171444c4bbf89120f425deca5309392eee34083349773199c4004bb78bba1bda5dac891036d25ce4b9824e976728e450288f50c4e060a567c08f0bba2b3a5d8c961109608840aa8abf0b96119c04786a90dee177440087cf04e52ebe528899a975b21d443c899f01b21784405848701561e0c06086da975701041f4811f13160c043ea4aaf924e197c55783a69357129c1c882b1014606ac09782390052130c38886510be208842bb89ab072e10842588533061d2ea606583890dce1c8c41f896e9503227c5408979932a2a0a56fc97915bd2e9e2ea8310974b119c0e14ba390161782597c42715d72bac25a4b21869617bc34f8b20933f0a943e085f70b06267a4c9c993165e26aa5d0c8a905c203325cfc92f14ae1b024d3c197093126a646e8abf02a925f6487890d12162414152897d13521cfc103898b0bee269c3ea4b9d80be275c34c497b92c2257c4b8c1e912e229f44bd4ae581822b925cdc3b505ad2a4e54986cc9307227452b89ef072a260a5ccc36f14361e1a5cbca51172b282c3668b939526268a56ecadd06792a9e1688aa713452e4653289371262))) (q (ReplayFast.packedGroup 6 0x33b652b892f0ef933ae52a831299d329542dc4ce794ae24bc0a94ce5948e23b43a94ce3941629443664ac994a22b22670ca0b14a21e2266fca511416084266eca5114160842437ca51141610aa531ca6310de1f7a66dc05707921c8c2a68c3092df201c391879b12dd2b4645183b5092e2b425bcc8a30c9217245684b079146045c56849ab8db605cc4d584f10b352b5e36d8ad702e52f2e36d89ab179530ce41782b718662c1a4ccc82f056e2de44cc4b0b905e30cc5854ba3905e2de45d14ad5905e02ac56a4aef856e2bbc18d83fe99b30adc4cc80ab090d2c6e0aa8b1b09b92dde5bb815497032e040aa4cd782aa09041524cd582aa0e7c2084cd3840e13240794b59849e2d643274b15962a093a5d2c24f0552095257fc2f7007618d435f49bd85ee09cc57f89bc96cf0bdc01d8aff0b1d2b8657082f695cf2b9c17b4bd584e60f845ea87cf00a92c06139803b16020d82594c273072226f2582cb0504e5244e489826304e52c0e08a81bf16062ca24d9c9b303be045258cc11516062c624c4c9890a2206fa4cbc1bf16ce265a56cc2210c362e9456c4afb84422bec0744cd180661372593cb2706952e365c6808c999f16d41f04b698e1e2da40ca49758e1e193c4ba846e96272c4c3874ccd8e1e011c0394ccb8e8e06525a0cb410329332601d83910b1d26fe01d86ef0d7d2d4e4df8b52914317543e988a0913317542498898998f17541974cc58baa19c24b1c1030cf2258a493c103074e249a661c1030a593306081883a928f0ed40ba8946997f0ed406e892694070ed43058a02997b0ed42574cbb876a14fa65cc3b50b7d32de1da8352996b0afc16a894699670afc04f8a0299630afc0ed4caf8152043c44c487b81521a3443d4bc78152097c5e34cad81521f5a655c0a90a7532a6054865c994f02a40d64ca58f5a029c4504ca38f5a1cd444c4ac38f5a0f7c5614ca18f5a074264fc7ad021132763d68538944710d40e38a22993710d43238926922310d420f8910993310d40a68a02992f10d43b04c9585be12444b14c1f85be09fc60f484b85be18a44254c9385be0f1a648c2df07a9323e28d86691141323628d81d910f5322e28d82a69913146c38f4c878a36183a460c495059a23024f0c495002e2782642c495095621ea641c495037a2b0a640c4950e3a2f1a63fc4950c2d31f624a855295731f5429b8301023d2f0e3ea853717862ae263dc6490e66258a63cc6490022251a63bc6490f2a288a63ac64908ba249a639c64903fe2442638c6490a62280a637c64906e92f5e0f58bd698db19f45614c6b8e6e2b0a634c1131585319e2e38ac298cb168c5614c6381722302630c4331181317e1b288a098bb09b44f04c5b8376226262cc3d711312f663978bd898af19945e34c5588ee2f1a629c48b178d3146094887a989f0fd443d4c4d821a258a625c26f12c531261ed8962988f1b744a34c458e06249a621c7f9183d31060a88910987f1de44884c3d89b2280a61dc1850ef530e6354808e986f1b842134c35869e03ca619c60d04cd26664058998958f0fa45634c318e7e2b1e195896e94cb29945634b4994de2d225c8ca6f17212dae5268b6a961b27ec5864b7194ca2dc2617ca65000930b6537805a985729bc1454a5f94be090a614ca5f0741309e52f8642984b29242124c2394921e02610ca490d8d307e43f868a94a7294c2354c1d94ee100260dca6507b9306651c8182982f29dc3084c1594ca19ea609ca65022130465328270981f29bc2b24c0d94de1a52605ca4d06693026526807a980f29bc1fe4c0594de2022601ca4d0a1d212e4258386980329dc4064bff94a6072a5feca7709c52fee53b80ae97f329a426b4bf794de205a5faca6f03152fce537845097e329bc1734bef94ca05a25f6ca7705192fae53b856a97d329e41834be794f201225f2ca790e312f8e537857a97c329bc0164bdf94b612b25eec8a30d852f6e524874e97b321fc35d4bd7918a192a5e8ca5f0bf92b46506806895b729240ac497d93e625f259fc92f167d263652b898c978f22745e34bb594a22ed25b0ca2f16c12e2652b8b88933729444cd49b794ae26da578ca6515e12e6653b8b9894fb29345e24ac393ea2b0a5ceca7717392d7653286d513be10c25d7c92b175d2cae5ae8b2a9327264c18a4bd3925e28bc59f4a21955e28845c34aaf9476238449a893112b62a9413488f3070a07c45578435112613a42174b1f822a1d3437b4b87918624d44988aa5170e2c7c1a94b2f876a12da586ca650efe0e4c41c497d94ae01640f184829663281c5984ac7926e24c45178b61140e0b4456383dc933f262c236899f048205524c7ca530ca92cde52983ae95cb2b942e586db032e119c24c8b37131e18840e680f3084e25f41b38b0d02a9263e36d898f0c422cbc3204af9857e17ca5d5c1d7046a2a1a4bdc3e10dee16d42ee4ba994060b7c3314ad38b3220d416f86490da6117449388ef112610ba422c8ef085d2ae627d822d07122ae4422884115a52ae655c8ba897031834337831b170126260978b0383562c0c05182b11312091c4bd827295b32b6436d49bd85620d82572c6db15ca2a2a489c55d17ab01f44d9c44d132f102c28f8996935704644dfc9bf15d226aa4cbc155132e0c8c0bc87830156121c40585e1073e26cc0e68b370db62b6417d8322932f) (q (ReplayFast.packedGroup 6 0x257c4b08e069c1f101c17089789ab7265c5a58d5a9b7f2d1c24c819718722edc582895f1b7d38363f08dc313aa33da705cd8112f1382626889949c0f101c1708dbc9a83244c6c582970c72112c6a04dbf92c236fa702cdd11be9265e582899697eb040464e851317ee2f8c27a852b16c937f65fb8be309ea37f26efc9c30c0a314a5bec9051be92b7656e8c28911b244c6c58b3d10ca267c4468db1179e365c5be8dc0911b21e44f988650b861e2c5ed8d97111a377c5e78bf513920a5c225879f18c6349462c4dcd93522d4c5c7819718722edc58289051b99380e6f38df3168d38066f2881d186a334c66b89051bea2baa6ffc95b150937f6541852b132937ee4f7897d19ee2a0c01189949bf321dc43c8de09bef242c6facb05168e37ce5db84991872065a6f8ca6b087e314c4e189b29b5330d45a38da89ba71f844318dd319ed37be535843f18a6270c58f49a79aa236dc6f38bb7134d37b63518deb830e36f26f4c98117f5379e5748b049bcb2f2c5c04de3961621946cb4de188e214a40d84ddf90ba238c46e8877033230c26eec40705c21bcc69f4ddb8b5e03326eccadf16222d1c5a88499032e30e45db8b0512be25845b7485590c621d443988e311ba2f6c29488549baf27fc6324dd5916231926e9c9d518a537464b0895f162a371e6e38a849b9f262c6e58a8c9b9b37344858b049b9b262c5468b4715d6372e58d88711ad537265a28b8d1b8f22ec5414dc590e233426e1c8690f8e314a6e0c6f919e936fe22582971b7b2a0c53f4dbb8c722aac4478be09b7322ac2214db7928a250c6cf4db582162efc6d8866b19ed36ce4558ba78b5e0e325e7c87910ca27cc5e7887910ee21944f9888b111a066467a81b10202099464e89c91a3622642898ba6979f2f6c2af85b71006329c64e808119ee2f3c4e9879f1add2e9e3cf8be097b3244c6c58b3d10fa267c43b887917b21be46d88cf504ca2e9c6cb886108e206c26d8c40508960a5c4bb4bd98fc2170c47188dd10ee21e46cb86f901d6218467a8c310cae215c5ec4daf9a2e10a45fd4dad96a225144a1844b052e2a045a08ae09b57241456f8b11168e2d44567c499160a2b3c0cb4da995d6335a42ac8551861369e43c887711c623742948471186136964718aa911ba2b1e55c8843108e21245634da3913e36865a08afe9b3f227c6cecb4115c1366e4a28d4c934f30e44d38b469b332c144d94d9781d62f6a6a8c913128a250c6a84d9589522a1a6c9c913128a332c4df4d918692110a64dcc9b112610d427488449b1f24dc4988a451835363668888351841362e61d894516d136263678c391696039c0ab86e91a1601444fe8a8095a325640338ad09b0f24244838c709b0b25045704d83900e015c4c98c989b0314ac2258c649aff240c4808a029afb0bac679496b96a62d1a4b6c96d12d630aa6bdc90b192935e62928c1e95371a8c0c38978949328cc495826911e62aa45ca89a30d3a239c41a801318f22a8c524894d19b92926524893f12722564479826915361b1a6bbca7b137233f26bacb1b133935ce66a8b7711fe26726b8cb3d1625352e4ff8d4a97e313d45f84d6f9a3601c45e04d6d91ea344261bca8d186e2bac6b588ff163535ae66b8ab69ad322ac62c4d6787160cb46b2ccd1156d358e5bb8cd510e226726b0cc35103a33444388cd29abf210c4238d5d900e336a489cbb912262edc6adcc3915c935663868d0a9aaf1f84458852b07d631944eb8cf6958713445614d559402342a6a9c2e118c92dbe2028b6e9aa3227c6a7cccb15cd35365a08cc89a9730bc5b8836d14c535265598ae29a8f1f842028cad14fe2e3401189f718d935165028c029a87262c63c4d41963a2c5446fc8df150934f65758afb1a7923e647b88f914f534fe5c68b4511bf25745414bbb97762c6a5e1cbc311be14dc2a6811e91bf236c46f89849a7b12645a34d3b92b22b4a69cc599002632444dc8a4f0d0229ea69bc39d07c634d661089bb14f52e5e502892b11ea266c5cb85a11a6712846884d3191ea28e4481894312b22b4c61089a311ce12845018cfa9a5f28b46714bbb99ae23fc55b49a191e615a44d14a89925224b45848a8913422ae44d74aa190fa28e45504bcf94ae29bc5e74a9594ae24bc54a4b95925629445ca4c3180ae0f2439187d5060230c2563c05707921c8c29b8041158d29365268a2917752e5e4958a33172d34b64f98a5705d6120a5eec9cb0baa00345ee4d2b9126175427087dc9a53272c244882d17b92c3e46181030f722c3a693c3b50c2a2112692c893015205743ee4d2391261eb43c287dc9a4310d43b5809a983321f421a82311831347e16f86d3108934764e6851b0096155a68dc8930a360da43ee4d19939612542c98bdc9a2f230c32483a9161d345632486030135344e32480b51089344643e86490dda3062687c9cb02e22f72686c9cb056a2f72685c9cb02c62f72684c893041a1f72683c8c301c22c3a682c8c3010e2c3a681c8c30a322c3a680c373108933fe43e8633183133f643e80cf183133ee43e838f18312f1652683e317892ac64958a51146a23cc5058a4907a61bd455882109717282c5288b8a9707295c5c149a5912229444d24aab94ae2aaa67cc9f314ae16ea67bc9f314ae016267ac9f314ae0c5a679c9f314ae06ca678c9f314ae120a677ca730039) (ReplayFast.packedGroup 6 0x25d26d3c39b150538fe7218b511c7e12e44ba4e3f9c7e2f2c5858db716a22c446d38973162e233a6d3cda71c1a24b458b8e3f179628c459f8591152e2c2c5a88b1115be2ba44da830f131625c46b58ddf16622c7c61c819709322d1c5d14e0d9c7e2f2c5858b171c7e390c5a88b1115be262c4b88d6b174625ac6d68e0c962f2c5c5e58e3f16152c5e6d38e3f11fe390c5a88b1115be1e2c57489b5061e36dc58a898b151a25c458d8b171c862d445888adf0f1636dc58a89790a0637f258bc97312ea383c6fe8b17032e12645a38ba29bff37fc32f4e3784522f826f7cb5112e225d46f7896b1745369e71f8b5116222b7c2e18bcb12ea369c5858e0b9316335c6b58c3510a9369e71f8bcb161623fc4c58a8d19ae2c6c61a8da71b4937be4558b511b6e390c5888b151c1e2b7c36787e11bde33dc06689d711ae382a565cbd315962cc26c7c4f91b1d233e5a88b111b6e2b7c721878b162a262c6b587c70a06233a510ca9d17a52c5e61c88f114d226a42248b1e9c8326e46a2497990221d6c4bc48cf919e2f8c5418811132938fe7218b5112c625d2540ca3d1a2d26a65048799135230641d5496396a22c4456f86cf1b6e2c544a289430972383c45580cd08860c2c5a08a8315c22654452852b18c938ce1948a869bdf390c5a88b1115be1f846d68cf49c33334461a4e398a5622c44088e38935324dc4988a0914823052721cb5116222b7c3f08db7162a25c46cd8e431c5226a471d89731bf625ac5d14e3b9c762c5271cc9f718c926a66db8b511622366c7218e29135238e45c78197187225d470c8ae9136a0c3c56f8937126221a46ef8e271bde38cc58f897315e208d40eb896301c5390e70c8d9b16a22ba44da830f16222b7c4b889751c862a046ef8e3f1c822d445888adf1b6e16b44b98e31150a29145c34e41963e30e40cb8499168e2e8a71fcb5112ea38645888adf0b8638fc5a88b1115be38646ef8e431b362ba44da830f03422c7a718c8ab09a227dc7184a819c862d444ba8d9b1b6e2c44713825b12e5389e6db8b5116222c547138a809c8725c47218d9b1c8209a45a889751c3221f46db8b11162a2b7c4d48b171872065c24c8b4715d6373c7048b8f125a288454288bb15060ecc71b4e43962e30e40cb8499168e2e8a704c8690fc22a6c67b8cf513aa035c6298e09150539065a889751c322c4456f85c3162e38fe61c8197093236a442acda5026a215258bcb5116222b7c70c8ddf10d221f46cd8ae9136a0c3c471893711c224c458b8def163e1d0457883ab01c62a5c48885bd181e0ecc4b18b0f948a2c3a71ecda503ce2e9a71bce3717a52c5e5888adf1bbe21a457489b5061e24dc4988def162e2c7a71dc23503ae371a719cd9b16a22ba44da830f13522e3c0cb8c3903422c7a58bcc07162e2bc26efc8691bbd2e9e42a8da49c33366c6db8b5117962c444c58e19174e35ac5758e331c5225ac71c8b0a9c672d446db898b1ad62bac5888b1512ea23cc1348e3312d624b471d8a21150a22ec541869119da002c5cd89a29c772d4457488e311c2310454e8bd29c7329e45a88b1115be1f846db8b151bf633d44b980d7046a2a0a71bcaad181938d64dd89a2950322ac5a88b1115be1b3c4a2894316822b8438689f91a16110c31786bd061631945404e3391562d445888db7162a2a6c711c5e51c49375e4fd88ab06b238c62ba8c649c3b1dfc5b84ba79c3223c46cd89351262281413486271a22306441a81f10cbe24844d1485d8c9a367270ccb511b3638646f2881d131621746cd8e1916a22c4456f87e11b6e2c545d38bab12e6386c6fd896a974f2d445888d9b1c322e9c56f86cf128a250c70e8975115638c445588f51b6e2d445888ae9136a0c3c5a38499032e30e46eb88ff15be1f8458a8de5186a33445028d1119f630642c88cb70756388c5a88b1115be1b3c5e5893512622f4c49089290cbe2bbc5308d909c4725ac6fd8cf719ea25cc4eb839b16622a0c7118b1e9c63369409a84431682039c570485d9ad62adc6698da510ba29e44ba88ab026a389242ec86516a22d1c24c819716222b7c2e18bcb12ea04d45ed885d161538a67148b149c5f096c4b94a1996aa306450c8b3e9c5b2d445888adf0d9e2ba44da830f128a250c5308697169616bc7158b4115c138ae45380e7071938a619883f31b8d389e25f857512f138965a88b1115be1b3c4a2894308862d360738d9c90bb30e45a88ae9136a0c3c42e8653169937a66f48c0290bb219461c8b5115d226d41878b1115be084c2e18db717963794499893517b6378c523885d0ca633445a580f1184e2a7c18c8c2b181a29ac21f825b163e25cc6f0886b1619388e4ca835918c9375e56f8a6b045603245428b1f1162375a5d3cd9b1c32387453c8b511b6e2d1c24c819718722ba44da830f16222b7c3678bcb162a24d44988a0512ea2a6c455896b11ea189c67d8d11196e16445e989211252197c5858aef14c21a5c5d38b4a9c432814688859117a624a42678aee974f0d245d34e1f996e33ea70ec8ff13162a3466b8b1b186a369c6d24e1995d6335c61a8da51c322d4270dc33107e62a1a70cc97117462194575898b151a35ac47f8b1b16222b7c2e18d97026a25d270bca2d167d38565aa8b3e9c272d1c24c819718722edc582895f12c236f2708cb470932065c61c8bb7160a)))) (q (q (ReplayFast.packedGroup 6 0x22942688c829c1721a44bb84051a8233d44ea80d718ae2d0c268895d14fd2b0e268886913ae27545618c56962f25dc4f98c9d1942350467a80cd13a61c1c6514e09954236b471f8dcd131638244898d8b167a2c5c7058e3f1c1938266c98b111c062c545758e091ad533e61d68d4e9c1b242c6fa4e0b9226362c59e8b171216170c71f8dad13162bac6b58e0b10d2377c6cc8df103423136134890b126e24d44988af117221c2459a83b3196e2a946264b178d9e1f8471f8dcd115636b44f98de51316373c5758b171b8233d467b80cd19a2274c3838ab710d2316258bc1870d46384a550c9131b162a8456f8b1c911b18144e18c809353242c71f8df518c72e8c4b84aa19542244c6c58e3f18c6223c7028b1c98c738fc6d68aa11216170c6d38df515d5223e71f8dcd1b5a262c5758d6b111e242c71f8ddf1b32244c6c58269087e2c744858e3f1bbe36643f08b1518c622ec54183b303422e42447c9751b25318e4858e3f160a2edc61c8197093225c45718b15150a2574541897d13de279c4b98ac50b5a1a045988a7d1b532bcc1d54acf959e36a26d3c98b19ae35ac61a8ba69543244c6c58dad1c7e373c5758e05163937c649c8b051be125de20281870d4625da6d6c8ff120a38fc6e6898b151a36b453c8aa11b4e12e463188bd117e35444d38b1115d6161456f8b1b0fc21e2c67b8cf51b7623d44f7888f077634fc5fb8d9914d226a2631c4b9115623fc6c08c6302020994663844301ce323a6d3caa11b5a29e471f88ff1b9a262c5468da7111a35444d38b1115d62b7c58d87e11b8238ba446c9131b1622344898d8b14f22c7471f887d1c021d5c6d288f114c223fc58b8e0d19f1223656f8b1c9b4f369c4ba8d509b4f244c6c58da7111a38fc6e68dad1542244c6c58a7911fe33e458e4da795be2c7267cc7e11c7e262c5468b1512e6381471c89ef15d62a1467c8b1b12ba369a446ce3f1b9a36b4550888d11e229e44898d8b163a233c58b8e0c911b2234550cdad1c7e37345508bab0bca2f625d5ca79122625144a1889f117a22fc6a88b4116222bfc2c28adf17561f845e78d3e97b32a8453c88ff1c7e262c5468bd91226362c59e88ab14f22eac6fd8d47080a318c5c6810104ca331c6fc844297b3364c5888e0315be2bac3f08bd91635351e4558a79122625144a186cf0886332c0738ae69bf72c4456f8b1512e61f846fd4df98e1a323a550caa11bf225d46c94aa192ea35426fcca791226362c5d58b1d15be25cc3f08bcf93de33da6d6c8ff120a38fc6e6898b151a36b445e88bf1aa2269c5888aeb0b0a2b7c58d87e10f1625d45e78639097236ec67b83bb11ea27bc6cc8d3f01f226a25e7cdad113e25145a0891312862bfc5e78e3f1b5a35444ba8b1115be170c43e8e01185236926d6ce3f11fe37346d688ab1bf218e425c8d8118c604041328cc70886039c6474df99c7e37346d68df91226362c59e8aa10fc223fc71f898b151a2f3c6c98b111c062c545758a9b17b22c6a550cadf1622364c1348627080a23d445589051c7e24d44988a0511aa33ec5508b8d196e06844f780d3154a366467b8d4706b229fa6fcce3f1b9a36b4455887d1c0223fc4f9898b151a36944328df91622364c61485c30abe16dc4018dab193a2bac58d887919de370467b8d1b13a62f02631ce3f11fe262c5468dab15d62c6c6e08e2e9b0312e431c88ab1226362c59e8e3f0fc21b3c67b8cf5019a275c46b8d8118c6384c5754c63915618e43f08cf713ae360425c86cf019a33d446b89d30f1627cc4c58a8d1636318c43c8dc11b7634940388c589a83101467b897d030e25da5eccdc11c5d2f3e50288f5126a24c431382691a2233ec41a8cb70cbe24844d14cef830e1a8c5b24c29826a21945ed862711ea38fc4828a051a2238bc22285e3148e24cc4a289350ca6265c34b8c2718521c546774dad9226362c6d68b1c9c5f25c45be8ba2911b38fc43e8e011b9a36943ab88651226362c59e8e3f10fa380447f898b151a22342e18bdb1c7e24145828bb71872065c24c8e2f168e2baa446cdab1b622bac58d888d17b22f3a717c8ff13162a344b88b1b168e03ac5d14dad9c7e23fc6e6898b151a25c456f8e050fc22bac58d8dad1c5e237c6e08ba29c5f23d45308e3f1c0a25c44ba8e2f1b2536b671f8adf1b9a24d44988dad1a8223c446f88cf162e28147068c1912e607c471c8dfe9b5b38fc70289711bf223c44ba8d9304d238ba58bcadf120a0ca43cc8a851b3222c458b4e0d940a2b7c71f8905126a24c460c81f10756197c598889b12b636645428b1793fe3602467c8f111fe262c5468e3f1c0a2bac58d8adf0f1624142b4899704522f845fb83bb14d2140c6cc89a912e5237e58a82970896237a6a0c8ff13162a3471f8e0515d62c6c56f85c310fa38046d288651b2e35045e74e2f8c4e38bc5d148d5940a096c5504e2f91fe262c5468e3f1c0a2bac58d8adf0fc21be46788a0513de38bc5504e4393da25f26fcc8ff13162a3471f8e0515d62c6c43e8e011bf236926f7c62711ea2a8271fcb51162236dc71f8def1b8e25cc53c8e4315be1b3c3c58b15128a250c4ba88ab097238e44ca8a8316822b8438689f91ab21ba431888d517c1371e58a85050952371a42ac98b186a215455b4d958a0a36526f7ce4316a237bc25c89749bdf390c5a88def12c6) (q (ReplayFast.packedGroup 6 0x244c6c58b3d152a37645758dcf13162a3458d8adf1226362c58e8a05154223c46f185910942344250dcadf1226362c58e8aa111e236b44968de300162e6c4d148d19712259c5f24c9f922625144a180e71a9d378e6d68a2f080a2a8449689131b162cf45e98b8914f236545a18b8d09ea378c3dd85030a26327c6508b9d973a234437449659226362c59e8a951bb22bac6e78adf1622364c4b28269154125966d68b111b26386c55088f1125a2f4c0058b9b13452a5671f89131b162cf454a89651b9e2bac7018e05163a38bc5e58b0a9c5f22ac3678913128a250c5878e130a56354c66589fd15cd25964b2800b154223c47178dad125a2e6c4d149659c5e36b4550892d11e22592717ce3f1c5e2a844788a950d9e36b449684a10ad2356c50d8aeb1b1f363c2c88a051a21363e482878b1b5a38fc4c58a8d163608a45028a2f17a630645c48a790756363a50dc9131b16380c7028b1d115616bc50d838c9c3f24d4498832912b6197a4b2cdad17a636b449a8931140a28bc5c48a8712ca259c70f865e9b1f2a1c5fb8d8f185126ae4f885ed134a0d5c0d84a958d9e042c6d68aa1125a244c6c58b3d1c7e2a546e78bcb15d6380c7028d93161623cc1348b1d115625b44d5800b1736268a4d5caeb1b5a244c4a28943167e278c5168a2513562bbc3b38cf91769286e48989451286039c6a7496d922625144a18a790aaa0cc41f984431b921c346a74a959c7e38bc54a800b0b222e6c55088f11b5a24b45028d110942268a54acaa111e221f46d6892d152a1b3c7054a959622364c1348e1b0c4e33b459f8a9512da286a672c71519c9286e50d8b87150d2b3e51889729c172c546d68aa1125a28bc5e98b8914f238a45418d9312ea22ac6e24aa19c7e38045508e0b0eae3692700cc351c02335c6fb8aea9c1738fc705890b11fe2b3c6d28aa11226362c59e898b12e221946d385c30abe16dc4018adf1bb232845758d6b0f8e32044ef8ba3163a22ac71e8b0f1c31369e71f8e0b1bee382c47f8aeb1b4d38666418b649c1738fc7008da51226362c59e898b151a382c71f8e011b4a21944898d8b167a386471f8e011306369270ccdcf1c322f2c5854e0b9bb22bac7058b1a9c7b101c1708b6498c7219471f8d971c5d382e43c88771bc1356e299830f1ab5260e71f8983133e2baa4c1c5c310ca38fc4c58a8d1636365c7174e199c7e38046d28de51316373c5758dd90b8638646cb8d64961f101c6e2c30b019930a62248d989bc7140c3ad8bf6933f24146fa4aa19c7e2a844cf890b159e079c6d2499f933e2a8655089131b162cf46d68de318522a826f1cadf1622364c6f18ba786620fcc5b74aa19c7e38046d2898b151a21945508e3f1c0236944898d8b167a262c5468ba71bb22bac6e28b1a9543364c5888e0315be2bac2e18dcf1636365c7174de39c7e242c47f8acf1b4a262c6ec8aeb1ad6218c49b89311bc6200c550888d1b32068457880e3152e16f46038c0f0e820ecc5878b6e9bc723fc6ec8aeb1b4d30a671f8df711fe170c5758da6933f38fc70081e71b4938565168e149b8b21e443b8de0974f38fc7008da51bca262c2e18ba70b86244c6c58e3f1c02369443e8dc5133e2bac7028c2916392e9e6e78bcb174e2adc6f18cd09b8b38fc7008da51b8a21946cb4dc59c7e38ba700cde5186a371470049d193a6274462c4e199bca21c470c8ba6954338fc535843f1902270c6cc4dad9b5a38fc6e68913131625c44a289431542227c45e88bf1aa2269c5a08ae91622379c575858515be2edc6b58dcf0fc230e46ef81971b3212644c18aa11aa22c4456f85c31b5a269c575898b1ad638fc5748acf1c1638fc5508d511bce2edc61c819709322ba45888adf131636b44d38aeb1ad6377c6cc8dcf1b9a318c71e8a6b0342313271ec8690fc225c457189371262314c4e389d5034234b45628a4d025a2a5c21f8af09c172e9c0f38da493072bfc6e189c713aa2e8c4b88ae3130634b469f8ac5146e2cc407c868107562bcc6054aa19b5a38fc6e689131b16262c59e8aa11c162a846d68e3f1b9a262c3f08e3d0c7233dc6c089d51b8635ac6fb8aea9c7b244c6c58e3f1c7a381458e4e3d9c7a2e8c4b84e0b9bb22bac6b58dcf067e1f1c4898d8b167a37646d8840512e2382c48587c710d238fc49b8931079632746568c810a26277c4e389c317c22f8c6cc8a6d049629a45ea82771b7e26c453f8507148a2a5c60a4e0b9746265e4348cf719ea275c4ea80d7178e31545b28dbf916231b271ec7e11542244c6c58b3d1b5a38fc6e6897115c638f46e18ddf1306271c4ea8cf712fa34b46df844b1a7e2bac6e7890b146e2c146cc8bb7166203e461c83ab032e2bcc24c8c0b0d022b1271ece3f1226362c6d6898b1ad62bac7028b1c9543244c6c58b3d1b5a38fc49989351542298471e8adf1bb22c445758d9319ae373c61a890b163a1bf409a89971b4a1ec40788c2702662a646ec8aeb19ae30d409a8da514c223cc612488f993a315a71ecaa10bca244c6c58e3f1c7a2bac7028b1c9c7b38fc2e18dad1316335c6b58dcf186a38344478e3c9543244c6c58b3d1b5a38fc6e6898b12e22a847058e3f1c12233c7068dad1b9e2f2c58548cf9c122e8c4b84e0b9bb22bac6b58ba310d2244c6c58b3d12ee22ac58b8e0b020209941e58cc7019a110c1858c8f16ca) (ReplayFast.packedGroup 6 0x2c8461d889f16d22c4c4464de792c2257c5b78bb9137e379c5898b3d1a5b227c7124dad85d636b46964e0b91fa30424efca69176e0c3c14a8449199e2c7c3f58a07181138f647a86271c8328147208cfc994314cc1878af5160a243448789af1abe2b7457d84989abf357c4248abc95bb2a3456e8871168e2c14575890b16352b76582890515da35aa5d0c9031202357c4c2488d92822b9a504ca09163d2eee5dd8a8c95772c1455d8a8a9b2b2b7c5884b079026337c5668b069be328b45494a0991ea28243cc8d1090ab215461049a991e609a44d14855973628bc553c00b173d245e53f8023171929961db8357186123564388b3911a92b2e47a832912b634564938cfe939b273468a4d499a9231026c8ca8d1a92335246acabb16ed375e5598cd89c5b201c6184e1f940e06846014937827a2d0a710c9e71a59303e6068253181d38964df84a71996250457f49fb95be084c5928b5b13f625ca62ec8b311723172620ccd5133923865198a92966b33c46d6c5a519e5357e6af8abc933f2f144dd8c209bcb2ce45d68bc3151a2acc5718cd49787357c5e14da9940e36a26d1c913128a250c6d14da1922625144a180e71b4134e669c8e011b4a37944c58a8d133e34e47008dad1b49267e668899f16352a862c885a1145e2bac4898d8b134e2cf46ec86cf1c062f4c53c844314e22a8466e8aee933f267c5754d399c36262c5468b51179634e459a8d3916a22c445748db71796386c6f2898b151a238c4708975115604d46208dad1a7131066688b1b15d631045a88db715d62c445e58b1511ea189c7128a79153638844b54c41956e31044398875065a2a744b58e2917a624a4577819f0a5206c259acd9b0c5a2c6c4ba8963161534e65a88bcb1b4a30d466b8d3916a236dc6d28c3519ae2bac5a38499032e30e46f2881d19a221c466988f5140a2ba44da830f16222b7c537862712ea33f460c8b3503e224dc58f8e1f16a2369461a8cd715d62d1c24c8197187225d45e58e2d1615387e70f8a851bae25cc71d88d49a73366c4ba8963161538fe28e8d9c933f262c4cf8ab710e621d46f04beb8c9a363e4578d0a926f24dc49880c903422bc26d6c8791b5936a649b89310342300c6d48af09b5b21dc6f04c6384b2314a70dce1b134e25c46318dad125a363c5f588f3145e35445748e3f16222b7c4c58aeb11fe35ac6ef8d99140e34e45848975115621d443986cf0216161445f88bd0bca26ac6c88d3f14f22b2a5f5ce1b1aa22ba471f8b1115be262c4d38aeb1b1e23fc6b58ddf1b32281c6d68a2f18c624b44ba82c30b0a25145a088bf117a22d444f88b31226250c13484a115fe370c4ea8beb166203e452083ab14ca2bcc48b4beb9a7e37742818bea922f245c6054d8f9c36269c5758dcf1b1e2a9c6314d8f98c6386c4d38aeb1b9e23c46d6892d1aa22c4456f89451682227c71f891312862984134856909422bfc6c78d5a98c7386c6a8897516222b7c2e189a715d6335c71f8e011b4a318c47f885498c7386c4d38aeb13162a3458d8dcf1aa225d45888adf0b8604d46314aa1922625144a18cf89c37386c71f8e0d1b5a2a8470d89a911e628bc47f890b125a244c6c58b3d1c7e262c4b88aeb1ad621cc43a88691be22c246ca86cf0f3a01bc202888d177e36644d58a07171a03e4598870907562e6c5798ba1184536566ca89711316386c47f8aeb1ad637c458483491b5a2a844d48ba30bca22ac4968e3f126624d41c68d9114e616bc53c8d5b15ba2f4a5d0c91518152b763d88adc9be336b45508e1b135223cc517890b125a244c6c58b3d125e38fc5058d391346281c0bb8ad31b322a744ad8ddf17122dba6cac9131b1638fc6ca8e05163936564898d8b1b2a2a844798df11316386c47f8aeb1ad626a46d6892d12e2370c4e38a2f1a722c244c58e1b11fe2bac6b5887310ea37c46e189c10362275408589a512ea353a6cacadf163934e64a288dd1a7137c64898d8b1c7e37c47028b1c989b32fc693c8931a4d37c64898d8b1be22b7c58e4df19c36242c71f898b11fe2bac6b58ddf1b3221a455089751b2637c40d08c4c9a732e5469c89a2935338fc4d48e0d1c3526a64b88ba31316386c47f8aeb1ad626a43e388691b2a22ac5308aa11c7e15a46ad85af174213f43ce8ca1198e38f4640851317c2277c3128c6916c92e864558b0f174238ac5ab49a992e22e8c6ca8a61154238fc4898945128609a42b48d931ab62c442d78adf0d9e38ac6d04d95954223cc6ca4b75915e35526cac9131b1638fc6ca8e05163936564ba8d951c3623fc4898d8b131625c45758d6b10e621d43a08b1d15be042c6e189c713aa27040d88b751612353c4d24b759b5a28bc70d8aa1125a24bc5058ad31842245448d8a7b16ea2d826a7c913128a250c28e8d4e9b2b38fc6ca89a91c0a386c4858e3f131623fc5758d6b1b2a2b7c6ef8d99140e1b3c6d68a2f14c225d47058d93105606844dc8c02935326a470d4d9592262c746c54a95922625144a18a6104d215a46c98d5b162225d42d78adf0d9e38ac5a08afe9c37244c6c58e1b1b9e2bac71f8e05152a179458e4e1b95422a545308aa69beb24146fa4aa791e236b44968a05145e2a9c4d18e1b1b2a20d40bb8d11153a330c4684aa7925a2a9c5e94a959226362c59e898b151a2a546ec8aeb1b9e2c6c4b28a1b12ca))) (q (ReplayFast.packedGroup 6 0x1f1c6998e3706ae2c2271bc92d125e38da699cb8f12ca34cc64083cb132d2a465488b9e9bf337e461c8bb717723274299830f15ea2bec24c8b0515162d1c5d14bb997722da45824c9d9bf230e45db8533061e2bd457d849915ba36ac46d8d5f19362c145458b47193a29241ab8b08993b37e461c8bb7160a24144ce8533061e2bd457d8499168e2bac58d8bb9187633345d2895f16de2a2c64d8add1b562aec6f38c9d1bf230e45db8b050a660c3c57a8afb09322d1c5458c9b15ba36ac497892d06ae38dc5844c9d971e25946998dc10202099464e8c8b198e144c4798b59148e309400989b9067e0d5c5fa8b091466277a565ca0b12562b2a71bc8f3188a38dc4738c209bff26046824dab960a24344878b279abe26125e8c52b1b7d2d66530856916962d644558dda9c6f28b44978a0b0b32004c69d8aa3170a1a746714a47948e08fc5a58455045238dc3bb852b17a203ec5934d7194b62fe24dfcd71137d37e664d884d157e33fc6af89851672351c49583571bad34ce14b844b164d363645584b9019938de22a8e369a8f2ce46a488f11a8e28144788d8d1a66285c68a4d8d894236326a3cbcf1bf7352450288351a2228e402183571bae282c5694d33940a23c44728a7b1a6604b25e7c8f313452f6609b8a2719c531165168a0b125a34bc5ca8aa30e8234046224bab8cc229f264dcc9b18722edc6508841193630e45db8533061e2bd457d849915ba14a45e14d219466282c5668af31446338460486831a41326e4268abf19fe357c4d788411786213455f8cff1abe14a44d74e318eae2f6a5c5cb331716337c0138946919f04041328d1b11312f565598ad496c32e2c4d64983871633c267fcb391b2134c659c8d909a03224c6804e0995d22c145db8c3916722acc56a8e0915d22c145db8c3916722acc5718cd5151a2eb455f8d5f1a622f0c4268985073a23cc67f8e0915d22c145db8c3913062ce45598ae319aa2a345d68abf1abe36546988bc3109a26bc47f8c41138222743f0810b10ce2724614895d16c224b456c897513da22ac62e8c5917aa33cc3f2834917692d865db8c39109a2afc59c8ab315c633545468d5f130a0e7447989af11fe31044e0889d1b2a084c4e48c21133e05dc5348a9d16c231744ca84d1119e2c4451b89731c6225d2467cd37140e26cc0078b7099ff33645058a331256238469b8c210d3a28742cc8d3b170934c65748b05176e30e44268529135d38265748b05176e30e44268abf16722acc5718cd5151a357c4c28bad11aa267451c8a0511ea38246eb8a0b146634c45748b05176e30e459c8ab315aa2ba45828bb718722ce47048dd715662b8c5bb8d950b86213455f8cd5151a357c4d7886719fe24a456c838b1b2e04d44ba4cff95d22c145db8c39109a2afc4c18b3915662b8c66a8a8d1abe26147048dd71466282c46a899d11ea281451c8b771b2a1f8467f8043189a1a3c0058a7b1362152456c88cf15ad34c65e1892b172e33fc34e8d310086326c62348cf87163882704cae9160a2edc61c898316722acc5718cd511aa26745468bad1c122acc5718ae9160a2edc61c884d157e33545468d5f04ae26ba704cbc31b4e2b545db8c391672213455f8ab315c633545468d5f135e214456c8bb71872213455f8ab315c633545468d5f135e27246ca89f316ee27b43f086f919e630a44ae8c5d17aa25d26d3ca05125a226c4d84a299452369a4d8ca2f1711226e47a800b0b222e6c6888d818942268a4c1cae9160a2edc61c8b3915662b545748b05176e30e44268abf16722acc5718cd5151a357c4d789c9175a36544c188ff188222744e08d811786226c495892d19b22b644f68c5d1361226e4c18ae9160a2edc61c8b3915662b8c66a8a8d175a365455f8d5f109a26141f188ff188236045e1839d11e626bc4e086cf042630844cf801314d226e4551889b15d22c145db8c39109a2afc59c8ab315c633545468d5f06ae26ba44dccd9141628cc66e8a7b14e2287450389b318522b4c302800f1136256c5b8897514fe2a0c2f28bc893632c444ba8b151b2a1f845418a9b13192d8659c89e913da2b5c56c84b316c136065748b05176e30e44268529135d260e5748b05176e30e44268abf16722acc5718cd5151a357c4c28bad11aa26744c18bc31b022ba45828bb718722ce45748b05176e30e44268abf15662b8c66a8a8d1abe0d5c4d74d819bae282c519892b1b012f560c38a9b14fd29b65028cfb1a222e6c0968c2517c7239453d498395d22c145db8c3916722acc5718cd516ee36544268abf151a357c4d788670b86260c6eb8be312522b641c58d97026a25d25f1cae9160a2edc61c884d157e2ce45598ae319aa2a346af89851306375c5198a0b11aa26746c0c8f5140a28e45658cff0086326c6254cff940a33fc6888b23025a2ad655a88e914f5345647a8a0509421d0467d8d271a292b2e47a8a3906522b2c6938cfa93072acc5718ae9160a2edc61c884d157e33545468d5f04ae26ba70cc79901f239026d3c54914f52e1e1c58d96985316145884de3945a337a5abcb6f0d9e381c20184430dd222a4453830b16ad345651c8a0511ea345250dc385150137be5028dee9c4b2ba45dc89bf1a5a2c4c6e88b1d0b5e38ac7124965839e08bc6ba48d187160cb46ba488d8c5a174c6424b6992c2257c590c8bd117e) (q (ReplayFast.packedGroup 6 0x15d45784d558b2a35625d5cd8b15d234b46788dd1163a2c844038bab05a635625d5cae9130e34b2581cd8b15d234b46788dd1163a238459e8b21094e25844af8a5900ce2b846ac80f91b912b960098aa319b9253e5198cdc91c32ba469689871b162ba46968cf11ba22c7447084a7129e298413485691992362c4af8961167a381c59086cf15ca30e407386e9111e28044fe8b0314fe0144541494f95d234b45b18ccb11e6253c545890f121a2eac6c58ae91a5a33c46e88b1d114e23845908b191aaa362c5748d2d19e237440738b1c9aab20c46aa4bab95f612645a38aeb16d6211c55e8985135e0d5c5848a350d3a2e526f6c96112be37b24a7cd8b12c2257c5748d2d19e22cf46e48dd1163a2384590890f121a253c6c5896112be2ba46968cf1167a37246e88b1d130e201c59082d31ab1253e4c28d5f16d62bac5a3849915f62c644c388311ab12d8625f830b0c5d2bc653f84bf150523866c58ae91a5a33c459e8dd1164225844af88e115e2201c5b08dc9163a0b4c6ac4b61946e2d8454b893d148224e45038c1096c304b45b04bb39766253c5fd4c05927624e41348c0495e3362c5748d2d11c233c459e896112be24f449c890f121a280c3848af114b22eac6e48a41140e30425d5cb2113f219346c74b61940e300a447c1571b1d267e4fc8bea91c32ba44c38d2c927f24fc49c88f30cbd33c644f898696d72a3448589051b952c864898d8b12c2257c5b78b211679356645389f91ab1376e37e8dda937f28c42aa8b3e956328fc2d68ad117b3167c5fd4bc3979a2f0a56dca8d1bae2b8c66a4df192822ba46654e0996522c4425348d591aa2ce46a44abb909a2afc4c28d5f167236426d5cd930bca25d2512c9a3144a16646488a4e909324a45168d110b222e22589c89f1b4634ec6964ae792262d8c696894315cd362e4898d8b1a5a2c4c5b14d6192162e044828d6099b720745c0cbcb1701211e4238843100e212466d4dfb909a2afc61d4d1596f210a265fca0d12b232fa69ec87510f234f45dd4dd795662bec5c74d3b96ce33246a1c941168130c65038c7693230ecc6074a1d943a29ea6b2c22f039e359249bc8b1118e346248bc405122e2e344ae8936986f27fc6df4bad91e609a46114deb92fa37ac67b4d7d93ce35f269bc7f318e933fe4f7897d19ee008c5b24bb1955a30aa696cd2d12c22c145d84dad93ce36b25d8cd2d17622edc61c884d157e33fc43f8d37135e357c59c8807175a30dc4398991186134de5db8c391672213455f8d311abe26144208cff0a522f0c549835715b92a4e1ce8a0b125628cc4798a93184234dc34e8835143a34ec6a14c439372310a56ecab319b133fe67f8bb71872235459c8d491a62210456e8bc311e2375c1ab8cfe9baf375c505892b1a2a37ec4d14ca1937228a256ec52919fd34b66968add187232845db4add95ba241c4848d2d135e357c59c8d909a5b2b744858d2d18722c145db49bb984a26ec5e24d2d96722f5469688f315ba2ce46d58ab31212241c6988d5f130a0e7455d8e0906ae3364505892b1be224244838d311abe26144958a0b11e62ce44e0839d1226219c1e98adb00262b4c4dc8aa317b22b5c5588ad913ce0bac4df83e314662daa6f8cdf115b233c46108013154632c44708a33133e34dc66e869d04b6287469d8b6c99e324ac47989c1073a244c43388e1146634dc50381370d3a26cc56b8605135a279c17581cf19e137c64958a0b11e60e745168df11bf2308434e8959002605dc4dc8aa319622a7466f8b3f16da14f45e24cf1911e33c24dfc9bf039e28cc5b049bf99e21f841e58b6f19021f1c4df4ab1873a24ac47983d315b605dc6618a9d00262a8c4dc8a0b15a62ac45168d2f167e23a45d58be495a728ec4ad8ad2943f285c50f8d36944b12cc5124dab95ba2ce447f8c4115662b8a6fcc8f3125e2b4c6104d2d8a5237924dfcd2d137d2b7656e8cff99422edc61c884d157e26bc67f8d5e952322bc62c4bb58fca2ed2512c92d144a2a444d14add95ba37e4299830f15ea2bec24c8b0515162d1c5d14add8a660c3c57a8afb093237e456e8dab11b6357c55d8b39174a2ee45828a8b15c624f449c8a331256282c61c8abb0932333436787e111e6292471b8b8f1c4a28cc4958a0b026e2ebc2d082c1159a2a8c5998b73192616343478d009c4b2b144f38dad1c4a004c5518baf0d3a23a465a8d3b143a26e453d4e258a660c3c5e789a114c238945a54ce990261d7c63c4d01952e15244798d0119d2263c5298a13141e284463a8c0912b2153c63c8c1b0c8a0d046b84bb99bf214cc1878af515f612645828a8b168e0d5c5844c9b93da1be46784ba59bf22104299830f15ea2bec24c8add0a522f0a6a3caf31811376e4558dda9bf337e45db8c39109a2afc46a8d311abe261459c83571bae24ac6a34df9976e30e469888410a522f0a666cccd0a660c3c57a8afb093237e45d28c9b17722edc61c88d49937326c6fc887116ee14cc1878af515f612645a38ba2974b235461c8bb715ba36aa666cca1176e30e44268abf19fe30ee6af89ae9937236c6fc887116ee14cc1878af515f6126464d88d5168e30e45db8add160a357c61d8a4906ae2c2261dcc9b10ce14cc1878af515f637e44e0887116ee2b8c55988d518722edc5828913187633345d2895f09322d1c575887d1bce) (ReplayFast.packedGroup 6 0x1cac3308b4913212b3e4398875036126ae69c88ff1c36262c66b8d6b186a174c6d249919322312a704ce091b6e2d445888b15135625d41348d9b1c1e353c6ca86cf14c222ac2214e09963a38324d5c9ab163a38325a9cb05176e30e40cb8499168d2f2e6688ab693572d446db89ab12ea2c4458a8a9b16a2388c4ba4c3390be216c62c49ab935625c46198bcb16a623cc4d18177153a2c745a88b111b6e0d5c1db8e231c1229e45858b3f1c4e2b3a5a9c8e311ba2d4c5a38aeb19ae37444858c3514c930ce584896b125a38345a88b1112e22c244d38c3311e6389c4b189a312e6366c0bb8a9d137d26ae6c5897515be35445a8810b1c1a3734702892d15d6374448588f3134626ac0bb8ae914412c761ab83b71c122c145758bb71872065c24c8b469797238c46e892d16a62d1c5758cd71ba2242c61a8a649a9f25144a18d4f01ce367470649139c36261c4c5485d928a250c42e4e3f928a250c71f4e099ba2242c0d8496192c238224d6c9ad12252a865e58aa09b3325846cc4b0192c22c024dec96113792bfe57f89129b172c746c5491192c2244261fc961187d33465c08cd095df2f2c5774c4992c23122625c961189532564b08c9498f7258463d4cd399b6334a639c96118e52ca64b08b2898672f2c6194b0b97962c2a59ecb3d1b152c164b08b04936b25844da490b931621cc43b8bba9ba3262c43a88791775353e6a7834912e9261e0e7822f1775388e4558e2295d3362c58e8dc712e52df645e88bf1a7d38365e5897116122bbc7068b7d1b9d25866c5896115d2261c6a88dd10bca2c724b0cd8b15d2261c6a88dd112c22c725bac83116e925866c58bcb1226261c4a2894315d225844d6890b120a373c7098aef15d6354459e8b5116421b3c4558cf91c22110a4b0cd8b1796244c4858905130e373c7098aef15d2354459e8b511a7225144a18b210d9e25844af893b127238bc6c5898715d235446e88b1d1b162f2c489890b120a261c6e78e1315de2ba46a88b3d128a250c59086cf115633e46f684429c5f37344968e2f115633e4134844314f22bc46158aad1b9138be6c58ae9130e35446e88b1c9c27362c709898715d235446e88b1d1c5e364c6c588ab1216261c69c892b15d2354459e8b5116421b3c49d89391aca37344b68e15185538be6c58bcb15d2261c6a88dd1163a242c4828dcf15d62cf45a88b211c5e2c2a709c9131b16242c48289871b9e2bac5748d51167a37445a88d39128a2c8436782690ad226b46ad8b1d1c22327c3748ccb00a22b9c70989fd111d35965e58b81130e2ba44c58e1b120a242c6b28d9314ae34e44958dcf16a225844af893b12722c2c4798a951466268c009817717362a8c661848519ba3014615853d1659261e4c38499168e2bac4878b6b108e243455e89af1be214a45e1498795d234b44c38d8b12c2257c5748d2d19e22cf44cf8dc91a1637c46b38a8b1466243c6b0890d10862ae44c28afb16c6332c3af869d19c2168454b893d163228046c58ae9164234b46788dd1111e2c0c58e493d927a24e45038a4101f230424cfcdf11ace2a2c4298b21133e2ba44c38d2c95a325fc5684bd996662f62583ca35147e2c1a6b3cd8b15d234b46788b3d094e25844af8d67199223847038b031b7123866c58d2d15d233c46e88b1c9acf243c4868d67196614a44034d679b1620ac5748d2d19e2374458e8d6711c22bac6858b3d16060a3c5ce8ded12d624a470b4af192c2257c5784d67979623845858d8b15d234b46788dd1163a29e46b388e115d62cf459086cf0fc225844af8d55127e37242aa896b1bd633d406b8a8314fe22a4432813513a21c1c0664d559b162ba46968cf11ba22c7453c81351739359e5c08d8b11c22bac6858ae91a5a33c459e8dd112c2257c487890d121624142948807135e31c46af85911ace25ac49489bf1c2e372453c8b1d127e04d45cecb210d9e22ac2214e159c2a0f32470c90f16d6211c4868abd0a5226ba556caad137d342e5e5890f1a162bbc5b58847121a2af44d78df10a522f0a685c3571be2133c5454d159a2a2fea6dccb210d9e15b46dc4a8b9ac2243c486880713132b1c4d74c638ba6318a6f8cd8b15d234b46788dd11be22c72618c97f186137c66968df1121e26245758b6b108e243455e89af16421b3c4558a8b1a1617941c64a8b93122e8c5454d0b9b1622ac5748cf1167a2c844b0895f0616261c54182d314fe27f46854df193122ba469684a71be2362c4b0895f15d234b46788b3d127e372412d88e09be333246c58ae919e22cf45b18b210d9e129c545896112be2e8c45584b91be22c3c5708a83114a29fc2958d52927f1c344c34b0381ce261a4c4cae91a5a261c6c58ae9168e126457d898916062c646968cf11ba22c745908bab9402229c3628be581ce342a4c4cd8b15d234b46788dd1163a2d1c24c8afb167a2c8436784a712c2257c530856904d226246648e07130e039c3748051111e2a0c4fe8a7e9607362c5748d2d19e2374458e88e1167a2c84253896112be243c4868b0317ca362c5818ae91a5a33c46e88b1d11c229a459e8b2105861b3c253896112be243c4868e07175603e44704bab9b922eac6598097127e256425c8e3915c229fc3868b9d15052f9666485ad1b922f940f88c99100e35544c34be596422ba4253893f12b22b840ab8d5895e3))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5cd8a4f13722a8c65884850d02253c4c88a7d0ee22db26fbc2351af533464c5887310ee242c55b8cd11bee2baa6f9cb3d1be626ac5758dd90d9e2bbc6e88b5111c637344948e1b1c023694143894511562a8454b8c9f15cd37ce4248dd116a237cc5758dcf12263734622c92f15de28cc4958a0b11e631143a0891b1bf131164978aef188a24ac4a288dd1449246e626891b154d37ce6e88b511be52b9e2218ddd16622b9a424cdd1128a24644d684b9193e37445a88945123226b447f8d39167a21246e88b51128a24644d688ff1a721b3c6058329150e369c4558dcd0c72110a605c6cf1ba22d444a28919135a302c5028daa9817373431c88ab088521266ec8aeb122628146e68dab0652369c5434a19943234126d5caef11fe34e46d5884915962a1a48cc62715de23fc69c892b1b5628146888835135130361e68aef1466303c60683b312320bb43a08c4b1bfe302a4c8caef128a250c4a7899116d9380e4f78cf29b5723fc4788d389ba32c445778a0b1ba236ac5758b0b1c0625ac7138963125e24a47148e1712e6002c2c882b3153a1c944b88aef1ba236ac575896b12522c2c7018963162238a470b8a9d0e4a2d1c24c819718722d544da830f0e82256c0218c2b18961c545a586fd169925c662688f30606048469c8a8118560ecc6bd4dab99ae30d46d5897104d236944858dc4969b2d347114dc590b637824b8cdab0e8204845308dd111562c4458a8d950d9e2bbc50589711b8a2c4458a8b531b36383c7114dc59746258c6e6892f125228b4626800b1712385c5418a791b8936ae2f28dab1c4625c44988ba31b562d364558b11162a36543678b4d1792367454188c7132936764a28943111e36725a6c94512862d326d5cdab12e224c45d18dd111562c4458a8d950d9e2bbc49989351b9a24a47148e1700162cbc2f28da115de37446e68929162238a470b882b15ee002c65d8b330b2228b44a288dd14e21eec4378973149e2b9406d825b173136861c68bc914e616bc5418d5b0e2a297a572cc7b12b6286a6d5c97112622e8c6e888ab16222c546ca86cf15de258c6e68929145a36ac4d58e0f097223cc2218a7115ca268a6d5c97112622e8c4558b11162a36543678945128636ac6d0844317922a0c5a0899515fe231c447496392c6366a498cdd116222c545a98b4712d612640cb89311b36383c711493198722bbc494892f1622282c49a893111ba38a470b800b0b222a745aa8b9b196e32e43928a9b11e6308c5528c4d18f6010c615891d19c92a6e66b8d9504262c444da830f1c36262c69c88ff181a2adc0d0825b1102220c58f8b0d12e537464b88dd116222c5454d88ab1b2a1b3c6fa8b11162a2a6c4f988ab1b2a1b3c3f0830b150626546328b11162a2a6c6ca86cf1bb62bbc53889a11442380a4d0caeb12262e044958a3319ba2a8c00989a91342366c6ad4c6588861bac0c08c6513ae2774679870718b137d62f280cc9ba32e8c5108b5297272bbc5c0892b11e62e4c66e485b931625144a1885f10b6374457589a7167a37646fa8bcb13e62a445a08ae097973744575896b1796262c6e88aeb1bea2d444ba8aef1252334c58889a71616258c7138e231b3625cc53c89bf04b62d546064a9193962a42669c9b5061e374457589a7131637d45a88b470932065c5778875179623fc66989151b4a2cf46ec897503ee28cc61c8b11162a21e470d84a11442388c7078d9b0fe236a46548b1f1756317a48ac98b1ba22bac6fa891516a209a46cd89750ad2362248acaef12562f2c5058933126a24543d888f31846166441a8a9f184e1efc5698c7a922b3744575898b1bea2d4448a8975131637445758df516a22c444d38e0d14ca25ca48acaef12562f2c6e88aeb134e2d1c24c819718722edc59e8dd9016226d41878933126a28cc47989a30b32004c54f89b91546300c53e894f140e09dc48c891514e22c7c6678c2702762d2c0e0877f03222f7a5e5c98b10f221d469c8cd1156e2f2c42e88f115de24ac5198e351a89217669c8dd115d6262c6fa8b5104d215a44ba8d891b352f2e4c58dd115d637d45a889a716222f2c4b9885d167a37644a28943163a2d045704a659ba22bac4d38b3d1bb2262c6fa885d128a250c58e8b4115c12c764fc888e9c1b26d41878dd115d6269c4c58df5168e12640cb8c39167a37644a289431b12366c2d68b1f17562d045704d89915626d41878dd115d6269c4c58df516a22d1c24c819718722d2c0c88b11162a2cf46ec89451286383c6c48d9c9797262c6e88aeb134e37d45a88b470932065c61c8b3d1bb226d41878945128603e458f897517562d045704df590f221d46fa8df7179537ce5a38b051be52b9e6cc8ccb16ea2b9a554c3bb17e5301e09a8442981b0f346068c0707660e1462548e39a7223fc70d88e3155223741f581cf19a62b1a577caef163a3832577caef12e2238c46e8aeb1612335c6e8890b186a2992577caef12d628bc6db8b5116222c546ca86cf1c1234e44ba8d4f1c4617944558a791c1e0e346cd88cd150626541d98b830aea2a744b9872504b6303a577cb511b2a042c7048b8115de38fc5674b819a7223fc70d898b19ae35ac61a832d1b4928866db8b5116222c5454d8e22959f34e447f88e3155223744f689a5099e0d5c5638acf19a5264612d8c0f123229f25a4c3cd145e) (q (ReplayFast.packedGroup 6 0x2d1c5758a8d1ad633545718ac501b62e640038af31a8933166da810b15be332c3948b65167a2efc3358cc5186e307437c88951b1625dc4548c68986f042c56f8ccb0e522d9461b810b15be332c59e8c6d1b7e25dc6c54c379b16042c56f8ccb167a2efc3358cab12ee22a461b8d409b7f2efc335810b15be332c3948b65112a32ac6df489593ae231c6794c6d82162b7c66588811b6a1ca45b28cab13e6158c14482eb1a3a31b44fe8c5e98db32ac636810699ff36d40858adf19961ca45b28b3d177e19ac2028cab020e27cc48b8b8d1afa27bc4fb8cff1a3a33cc4428c1d1102220c636c9e1112a31b260ecda502162b7c4b0830f15ea2bec24c8b4715d6316c3948cef191936d60858adf19961ca45b28b3d080a32ac4588db5122e2e344f789f71b7e18c460e83f71a1e317a60ec10b15be332c662872d1956307462f870d1b1536d66d2810b15be25841878af515f612645a38db5151a2e8c66a4db59b4a042c56f8961061e2bd457d8499168e36d44338ba31b9d36d66da810b15be28dc4568d8a986f275c63648ad9a5a22b461c810b15be332c3948b6511622efc62d8d09167a2d0c6678961061e32ac08389f312ee2f0461b89dd13962c7c4c38ae11992204c11a8ab09b6b21044cc4dcf900e30ec5d08d62915b369459c8bd499df21dc67749879162042c56f8ccb167a32ac6d8852b18d921060858adf19962cf45df866b13da21046a08d8a9083042c56f8ccb167a21040858adf1996261c4418cab18be2cf42028cc512ba29fc45689fd18d225dc6c548419686362c0858adf199632ac62f89ed167a2efc037866b12ee229c1d68cf311ae18ba4c3c9870216316c56f8ccb108e27b459e8bbf0cd61ca4646888519e625dc6c549879b4a34b40858adf199625841878af515f612645a38aeb13da333c59e89871b4a2a340858adf199632ac62f8b1112c20c3c57a8afb09322d1c5758841100e27b459e8cc50e5a2efc33584051b9e21c458d8d87085236d44628b6f1596245c5c68cf313f209344698c009b6b36940858adf1082201c5468ccb12c20c3c57a8afb09322d1c5758dcf10e22c6c6c385bd1956317c59e8cc50e522d0c5b283b3115a27f46da888318d229e460789169b6b042c56f89ed19962cf45df866b1a82362a4c3ccc9130e36d2565c1d7147a28dc12d8bb2981f096c6074a8795be25045884dcf9b4a042c56f8a8d19aa25841878af5177e19ac6b58bbb15f612645a38dcf1b4a042c56f8841100e35fc34789ed19962cf45df866b110a33cc48b8a3704b635126e7cc9b1745316e6d28adf12c20c3c57a8d3d179930ee4848907187533be5dd88469083042c56f8ccb1082042c56f8cef1b152106420889102162b7c5df89f31a12219c62d88ab1b15332e696889f1b0b333c6c28b1099df042c6778975080a2cf453f8cab12ee317c4fe88ad108621044f68bbf0cd633146798c6b0df21344628497592ba2d0c59e4cef82162efc33588bf15be1ca44f6898d19de362a48fc9bd113e25cc4b04a6f8c0a270c5ad49bd928226f24b7cbc31abe095c0cf896e96f7295c5bd4def94de37ba6a5cb251a95287e48f8a1e9aaf112c6ab4beb93f2055c5f54c6390c6318a436ca3312563372716c9931c59344e4498d129a3b21b468e49cd91f62732531c8b714c52d8e5b1897519952c465b18b11199531164ba84a6999f2c4425349b3999e26ca6fcc92d1bf136ee1178dba986328346184a6d91e229b242ac92d10a9318e4e18c629b9b24b459f4ac391622b0a6e9c32d1ba5354e4548d52986f0d6461b4e179252385a697c9291a5d35765e68d5c97432f345d04d938ba6314a6e5cdcb151935b650283291ad9350e5948d4313792cae2028b2a96a3269c6208b471611269e4388b4716122dda5b1cb631a5b36946964aef93de04f44c64dd18a4a2fe453e4da59b4a37445778975134e2d445758d931b9a31146e78a051b4e2b2c5434e1d86b238726c9c9a715d637444ba8d931b4a2bbc49589451286244c51989ad172626a448c8a5b0b32004c6e78cb116da004c4dc8a9904b630340eb8df69b2736946e8826912ea269c5a88d9315d6244c6e68c451b9e28142508daa9b4b269c5758cd7186a3694485885b1bc1269e4d38dd112ea362c5a88e049ba32bbc6e88db7134e2bac6d18b811b9a24a44d58b131a72354461488bf117a26c470d89a715d6262c47f8d6b110622045778a331aa236541098db7070a36a46cc877f164926c653f8a8313620cc4005882b153a2d545998cbd13721c945a489909b4737444d38aeb1b6e368c6e88d511b2a084c4d38aeb1b6e386c4c5884911fe35ac440888304d238cc45f88bd1aa230a45778a0b12562abc53f8a83076610fc0d08b909c6736643bf8b249b47368c4898dcd188a373c5028dab1b4e38ca424cdd1134e2bac48c8dce9ba337445a888491be6373c5758b05176e30e40cb8499168d37ce6e88df31b262bbc54f859919a224ac4798269134533466e88b511092334442d8e011bc2369268fc8931a3d2a7e54f88ab1ba237cc6c98b511c022cf45778933126a324449589291b4a373409a8b8115d62c2c6ec86cf14e6374464f4a73871a29cc2d78a5f1ab532466e88b51109233446f98d931c02324446e8da510b6378252fc69701e2297a46ecaef1466251446e894311e609a452d89a9172a) (ReplayFast.packedGroup 6 0x255c07c8d149a7b369469e48d59b4a235255dcda5157534b669d8d2c95b7369456d4dd79b4a375a674cda519d134c66d28d30971736945c54de59b4a37926c3cda51b0d35fe6d28d7e96cf2d9c6964cb39b4a32ca5d4cda5175133266648d2c95f7369457d4c479b4a311a5c2cda5170931e66d28c78928f36944a34c3d9b4a30f2570cae11a59280e6d28a0298e336946384b399b4a2ce256ccda515b1273e6d28c3715be332c4ba830b115625841878af514f236d44b3862f00de128c656898d15b2375c56d8c3915c633646e78a3d1476214c4e74b7f90a6219c1dd83ef16fe18942248bf2939f2adc51b8adf12c20c3c5438b111a52273c5008a75163e281c511878f0756001c6088c17074623f2511ca0b144623ec6904c379a5a369456f8ccb12ea25841878af5199e2cf42028c37171a37bc27e879d00de331c6438c7f177e08ec4d28a871622317c4548a3d03ae0e1468b8429159522a66648407097222a46da8adb06ae3572454cda5146e28f456f8ccb12ea22a453584f91b062584534804d17e6031453189b310622d726c1cbb3000e0d5c6c148a99b4a256c51e8d0506ae360a6f7cadf199625d418588ab0bca0e32655cae3112a32aa61bcda5061622ac4b0830f15ea2bec24c8b4715d6335c61a8c5b097e18bc3ce806f177e269454389f91a32214c4038a911c59345e4ad8d1695572acc5718d72974f2b7c6658ba7167931de4e68c7698bf035c62f4cff8c9a2a1a465c8951ac52b065068ac09b6b2b7c6658b3d0a0a12a45b74ab795be1d7c5884ac18b222b0447bc8f711f631da53ac961061e2b7c6658b3d080a27e45008b8d01f22c7a431cda5183a25841878af515f612645a38aeb194e32b45ed8dc110c634225ebc70d150d272e1d68a8698bf229c5bd4d0f9b4a343a655ccd51ac62a345d04c1d9b4a25841878af515f612645a38aeb07160cb46844c999b4a31544b0830f15ea2bec24c8b4715d62f0c6408b2b120632626a0c45716dd328e6d28961061e2bd457d8499168e2bac66b8c3518b611c42948e2c9a5736944b0830f15ea2bec24c8b4715d6335c61a8bc319022cac42fc90916172b1c4c24d23845e3702619c443114e2a1a44bc0e7150d343e4818901193131566d28909120e3262692c9c1039e370a6c2cd851a592a1e6968adf150e333c5704afd9b4a227c5a38d4315f9258656f896098b3002c5cd89a298af346c5e04ced8d2233b2443cb0919aa2a344438ba118812a4643988771a112bf657e849890f716146658b3c92fb36946eb4d4d9a9a34b26cfcd9f1a5932066e58bc2919f31145944b2b920e2404576caed1b95390e6d28b391b2237ea45dc8bf118a2dbc59e48d799ea369446b839b117627cc72187e104ca0f2c56f8c5b1656331c6c5830f1156033457a81810dd62bec46784991392276c5a38c8115d635d2721cd2d11ae0e6c45f88bb13e6390c4be89d713a627544f7887b152221d46e1886918ae314c6c586310f3e31646228d251992315424c8d0f168e22fc45d8a8512e6210440989989a1f2b846878a71150a21044b94a918d9e2a4444b88670dd603346ba8aeb168e315424c4a91952222ac62c8c331a46313c4218b0b1ae92a466968c4518aa2d8c24c8941168e2b845758a911aea217c6918843189d21ee6d289d311762b7c62d8b2b1b160c3c4558af515f612645a38aeb18ae33bc43d8c51189e128c69580cd0dd6328a443cb09134e33544848907151a2c9a684cbbb1742267458d88959212241c5934c559b4a3114594830f15ea2bea6bac807177630ec5d08d7498af22ac4ea886918ae346c27e889518a9315e43488ab13aa274c6518caf18ae128c44ac181019933164f9810b020e2efc56f866b19962cf462d8cc5112a34244438d8b12ee22ac6a08cf513a60e6c5e088691839221e0858adf110e29c46c58bbf0216316c44a8d0915be332c59e806f1956041c4f989771156110c3758c5e910f221c434810b15be362c5df810b18b622546848adf199632ac08389f31156317e62f89cb1781221e696810b080a2b7c6658b3d198a23145b78ccf110e33244208b8d13de245c5df866b183a22146794887845e073c60e4841946e28f44ad81d7070a2a04214825b17f522560858adf19962cf444a89771b152256085840515be332c59e8cc5177e19ac5778b8d01ae01bc4c68cf513c622546d28d2d198a035c5df866b19ea26344f1810b15be332c59e88c516de10145778b8d147a25841878af515f612645a38841199e01bc655887110fe08bc443838b1992075c6c5830b17ae29d455b8a710c5e229c62f4895912a29c46c5830b115618ba44acda51a5a042c56f8ccb167a33144628b6f199e30740e78cc903ae0cb451e8961061e2bd457d8499168e2bac4208bd91b4a241c484825b17f6167c0038a0315e60f8c53e4bd990fa269c6e58bc304b62f644364ab795d6335c5fe859f000e2ccc579825b1a8a2adc5a8886d178533160858adf1b16042c56f8ccb0e522d9466288951a5a36d45df866b02162b7c665872916ca33144648d7d119621044b0830f15ea33fc51b8b3d1686333c037887110fe1be46e08aab071633246d2823514d62bec24c825b186e29c42218a6116221d7c6f78b50912b134460e4c37986e2f0c44a8c4111e2390244acb4715c62c24562886d01b62ccc2cf8b98986f))) (q (ReplayFast.packedGroup 6 0x2e9c4e78acb17a234ea49bc93713fa2a1a49bc9371156320c54386311a312dee56f89371156332c59e840516f62b7c6658a5913ee22ac54386311a31296652c88c096f7229453f8b7b15be332c4eb8c8314b22302452c9f719052cee4558181088530de09b8ce0992f101456f8ccb167a325c5c68bd71a2a2a1a64bcadf199e265c6648d41192d24de44b840515be332c59e8937097e2e3453c8ccf132e332464b89cf15962f4469d4acb956e2b2a4e7c8bb16f6278c4e74c97992e25841878af51956375c56d8807186e0d5c5e18cd9156e21b459d8aca939f001c5aa8429167e286e4908a1a926f2b7c66588c1112e2a1c0ab8936932f2b7c6658997080e0b84460499791562b7c6658b3d080a265c2958a7f112e2dec4eb89cf150d2f466778961061e2bd457d8499168e2bac66b8c3518b60d5c1db8e2c932f22ac56f8ccb132e2a1c2028b3d14fe225c5bd89d702ae34624cbc8ab190627f45434db196722aca695c961061e2bd457d8499168e201c65588871a5636d455b8e17151e21b2619c92d167d25a65fd8969182d325e56f8ccb167a325c6198db1132e09946568cc71b1622ac25c8b0f0886230454388a517a1265e56f8ccb167a30cc6d88c9719de316c6918997190930ce56f8ccf1992362c56f8ccb167a25dc6194a5392c20c3c57a8afb09322d1c529888699df25841878af515f612645a38aeb10e633ba619cc9715be332c4b0830f15ea2bec24c8b4715d62cf462d8405115630cc2518cc7195a245c6628961061e2bd457d8499168e2bac66b8c3518b6326458b8c991866128c6568d7d1156325c4f98961061e2bd457d8499168e27244338bc1158633144f689cb176a33ca561c887161233645618cd5158a21c44ce8a2b04b638f2561cc33094632b44218ac318b6325c64289c1139227cc64c84fd15be332c6be8d1d131a316c4218c85110635044558adf199625841878af515f6126459e840513ae27b464189a714fe28f412d8bc517e604b24c6c98d13c223044fe8a86962f201c5488887162e38b248bcb8d122e2bbc37c88c113ee31a42688cef19092b0e64b8c5b1585326661984a3195a325c62d8c99100e210c5618c33094632644038ca71392210c55b8a3514a232b46be88ab192e316c52a88db11b22adc51a8d4110fe096c565800715e635144884a55990a270452a8adf199625841878af515f612645a38aeb100e210c62d8c8511062adc51a8a511a822cf420289d7190629fc51e8bd919122b8c562813719c22fcc2d04a559a8213f456f8ccb094632b46be8d1d192e27cc4b0830f15ea2bec24c8b4715d62cf4679898d13c229545a189e518862f62561cdc1158632125f9c3851a2d329e64b89c9115627cc4338bc11086316c09a8ca7065a0e2c6424ca7995a329c5f98bda993330cc2518cad1156325c4f98c991392219c5e08a53026a30745f9886299332adc6a08b7f19312fce22f8cf494a72adc6a08c999596167c0038b3310da3262501ccc5162f27b44e589a496ff316c56f8ccb12c20c3c57a8afb09322d1c5758cd7186a201c5488e2d167a219409a8c1d08d22dfc4558b1696ff16dc5ed4d4195be332c59e823503ae2dba565cadf15962c4248bcadf19962cf42028b8d122e380a565c25b15be332c59e8acb1a822e6264bc79d192d310e1d9832d12c20c3c57a8afb0932310c5718ac516fe28ac55b80db046a280c12d8b9898873354546825b178622541f18c4296ff0ecc196887d12c20c3c57a8afb09322d1c5bf8b0904b61a045298d2b06ae201a5bfccd5151a096c3408bc318862252529cc431b0e04b453e4c43873a310c5e24c9795be30cc6c54a03900a241c484859f000e280c64b813705f2294a63eccc10e4932262028adf19962cf44f78b8d13c63354546825b112a2fec5e28cff95e6001a561cadf19962cf42028cf719ea2b0c06b897514fd265e56f8ccb0f8e073c4cb4c3395be332c59e85e5112e25dc6194e0b98de2a5c70548b1880a2b7c6658b3d155225d453f89f7116233fc408852b18d22f745434aa995be362c4fcc5e5097e22ac67f8a8713f2055c68c879d0885296667f8adf1b1622ac5b0879d150e34564578d14995725841878af51bae2b6c6554b0d938a2c3268ac9f9139f055c68c4c37908e328a5bdc8ab15be332c4ba830b080a2cf45bd8b8d097e18bc3ce8a8713f2055c68c4b7b95be332c4ba88ab16f630dc4b0830f15ea273c68a8ab719b234ec6eb4d15986e273c51b8a3d15be332c4ba88ab16f6333c68a88ab15be332c4ba8961061e333c5598b39187217945e4879d198e08ec52c8a6904b6013407c8cc912f62c7c20380c5155134565718cd919aa2a344238d1515b217945e484fd0f3a331c6448c7d0476328c5e1886d1666167c5bf8bfa9a7725841878af515f612645a38b0919b22acc59c8cd5151a221c4038843146e22ac2f28bc909fa1e746638c8918fa328c11d8bc3125a2f4c41589b91a7617944558adf199e2dfa69dcbc51a8a2d425bfc25b01f233242038b7e9a2b24a45e9800b1666337a5bfccd5151a373c4b0830f18722dfc58f4a5994b228dc51e8961061e2b7c6678bfb0852256c68b827b09f2345458f8ae1140234625bdc0d716f529664b0830f15ea2bec24c8b470846201c721888718722adc52c8a37147a25841878adf199e055c3bf8ae1163e) (q (ReplayFast.packedGroup 6 0x24044818a371982201c638812d180533065468cd515c62f745028a3715fa227c1ab8b09156a300c347812d050a35fc6608d0d174636b46964bdd946e227c6a1830f15ea2bec24c8afd15d62a1c5ee8b51151a372c6b58cd5113a2b8c5848af7112234a462e89e9158a1a042598ce7105626e453e4b5196a2227c5ee892115ee31046af8c391a860c3c5408c2f18752a065408b1e95ef2bf444f8d43061e2bd45718b0915ee375a686ca371a1a2492540cb51146e2a043a5812d152e31bc57989211876272444a83e317ba227c6a1830f15ea2bec24c8afd150e29045038529109e0d5c5e18b0915ba33641ce8c41171e227462e89e7158a382c4258d9f129a304c60a8d79113e2a1c53586e518a6073c6964d7991fa312c4028d789097254c4a8884a9c1729041428cc1025a2fec60b8969048a31ec4b38e0a950322541f18a7c924322541f18c3b124220ac4dc8a7c924334a41f18a371abe30e444f8d43061e21ec45f88bd19ce2cfc3488921150629fc53e812d1502286c27c8d2d13fe2c7a5a8cbdd146e227c6a1830f15ea2bec24c8d6316a22b8c57b897d1a522be446c88db18e61644619896e95f32f7444f8d43061e2bd457d849916a2358c5718af913262f0a57bc891113e2a1c4f989ed18b9264e4b7819f04ae264a57ccd29146e227c6a1830f15ea2bec24c892d167e20ac5aa8af913722bdc5d48891179a211c57e8aeb19ae30d444f8a870a8222e445a89e918ba22746848bbd11122ffc35983571c592ef64f4889f150e150445c88b5177a292c53e4ba9958a2ea45608a3d14261d446254ac190562bdc694892f1766367c4a48ac09427284c51f85c11b3e254c59b4ba997f62e6451e80db18952f7655a8a0b146e357c61c889f1a860c3c5ee8ba91876373c6ae8c5517ba2ea46e78d5d156a28dc57e8aeb18ee2f745d48dcf15c630ec55a8a3715fa2bac44f8d43061e2bd45438ddf1b862ccc347859f180626044918bfb1a5a34a44b28dd69b87227c6a1830f15ea21b44a78bc312520cb46eb4c779aea31dc44f8a87042622dc45983bb08922fba63bcb1318ee2b8c55a889f1a860c3c57a88bf117a21ec57e8a870b8628f451f8a7f1b3e2a0c22b82351732167c599886d17862e8c4328bd7026a2e1c4be8929129d31de491886d08e22f0a62acb1f1482281c62a85a11666167c5fd8c1712d231ec51d896718ee09147054c5595c62ad457e8aeb113e350c1878af5150e170c4368bc310ca3154234894f1252375c5eb88d1026a2f6a62acafd174538c6432862d1c612ea65ee8807156a28dc6af8c3915fa2bac66b8c35113e350c1878a87151a372c6b58cd51752315457182c102be21b44c48dc3148228f451f8b1f1896367c63184571bf22c4a6e1c89f1a860c3c57a8a8717f625a46948c4b1bae075c1968dc297bb357c61c8afd15d6227c6a1830f17ba35ac6178955163d2f7655a8a3717ba227c6a1830f1abe30e44ff8955163d2f765898d0d124621b42948bc29b87370c6964c2f913e2a1c10988b71166003c3028c2e9a1b28dc43d88bf117a260451e8a3f180629fc6cf82851506330422b8df9846a2e62491c5a11666167c492cbfb12d2075c63d4ab58ebe204c6cf4955940e290451b8c030d1e04b41428b3319d233046708c1715a225546cf49ff913e2a1c10988b71166003c1dd8c2e9b5b227c6a1830f15ea2bec24c8a870fc21a3c0968b3319d233746708929026e375c6d68ac49abf227c543884d157e2ce46c88dfb1abe27244c289ff156a2b644f98c5d13da279c56e8ad7026e15244928b391b2237ec4268abf1abe261455a8ad91392227c54389f318ba279c56b89ed15ba04dc5598ae304b634b46928c41172e3792492ca7d0d1e04b45998ce919c137962948bc2956b34a459c8d911bf627244ff884d157e357c4c28ab315c62ad45bb8de5125a0e7459f800b1736308449289231bf137962948de49a5321ec45f88bd0a0a12a46de4ab596722acc571884d157e36446af898510e231045f18b391b2237ec5e18ab51252095c56e4ab5967236445598ae310e23104502884d157e357c4c28b3f001620ac59989b912de2ad25f1ca0511e224b459f800b10562e6c4dc8be3184127fe44f8a8713c628c462e89f315b12f5e44f8b63188a25045704b3b96822ca249bca2b01b62ff25d4c909120e2ea2477c8ef11d631d261fc8d911b630fa5b7c9611a862fac48f8b41165120fe41f8cd5151a373a4c4c8071212241c4c44e2199961f84710498393ce063c4c14ccb95be362c56f8ccb16de25d449b879d1156225c2f28bc896df2b7c6658ccf167a101453f8b6f0aea2f5c59d4b6f971a2dbc66482e1112e2cea5b7c40515be332c59e8a7f16de27fc1ac89370f3a041c4558cef12c20c3c57a8afb09322d1c5758cd7186a316c2f288970efe0e342d78a871a5234345ee87f70782321c2758a5d1a960fbc4ea89c510ca201c71689a514a52dbe2028adf19962cf453f8b6f126e1e744558961061e333c62d8c6b14f20b8446388c90aea33245c688970bca0e342d78a871622055c69487f7078229741f788671c8628dc12d8c39163e2d2c520843f0e2a1a5c5d98c7d185931ae2028adf19962cf453f8897167724dc3ce88ab08862a1c4fe8b3b18d6209c6944937912e2b7c66589371182101459e8b7b171a333c4cb8cc9192e) (ReplayFast.packedGroup 6 0x362c2f288971156110a655c961061e2bd46658cef18b613f42518cad19561f1c6468bb1199608bc46b4bb19bae2b52655ccc70476128c6568adf1b1617944b0830f15ea2bec24c8b4715d6332c6558c5b199613f468d879d15be362c4558961061e2bd44e48867178227cc6eb8ad49957201c65588d71b76073c6844a0395be362c4b0830f15ea2bec24c8b4715d6335c61a8cef18b60d5c4038e2d140632aa62bcadf1b16179444b88ab12c20c3c57a8afb09322d1c6658c5b110e201c4e48867088613f462b879c91632b7c45881571b092d565aa8bd29433256c47a8329143123b651884a9167d22c620288b1171930ce5178c32980f22ac6034cfd91ea33f267fccff14f937966ba8bbb1bc923ae47588ed1841345e13d8d169bab332c3f08b1512e62bbc5414bf795f612625abc95d150936ce66586cf1b6525d65eb897495d32f5c5744b3d967a2f5c5ab48df97ae237a6e4cdc9167925de4bb8b3c9c772f5c71d4ddd9bba2cf26e3cbd71b8d2a165eb8a84968b2d1459e4a7f94fe2cf2450cbd71141323e5eb8c8e994b2f5c6524b1597ae2c52630cbd718c12d965eb8b649a7f34fc59e4b8d971a2cf24b9cbd712e52fc627a8bf10d122fda4fbc4d113ee3752676cced07662ec2548c4491c39247e48f8b4116512cf659e8bd797ae2a44589887b180235744968bd300162e6c4d448bf84d2268a43dcc0110f622fc45e83311b7935766ae885115fa2f0c5858a8d100e33541ab8b089abb30044948a2d15222c4c43d88bf117a3574600892900162e6c4d4882b13723004516885110f627545be889f1a860c3c5438213116e22cc5e18b0b1b22201c59c8e1f1872108c58f8393138a2d7a6aece17171236f61f98dbc96172c2c4288afd15d6240c4848c809617227c6a1830f15ea2bec24c885117862cac57e8aeb19ae30d45854a918972275443d8ddd16fa227c54386cf11561eec221485195fa2bac4288a910a5211c46ae484d909a2afc6988b2690a314a44034c01913e350c1878af51802375c56d8ae31b9e214444f8d43061e2bd443d8c0115b6375c5718dcf15b230e457d8b8f10f227545be8c5d13c627c44f58cd915ae26744388b77112a0f8c09b899b16661a3c6178b1f140e29ea4cec89f1a860c3c57a8afb18022e3c43d89d516fa31746eb8ae319aa26744f18a0513d62b5c6a4854913e2336409b887913362ccc3478a7a98bb2f5c44f8d43061e2bd46008adb1bae2b8c6e789c9150e317444e889f1a860c3c57a887b1802375c5718adb1b9e2b6461c89d516fa2a1c16188b5116622645f68a6906ae0e4c2948cd9163e28cc4bd489990f627543dd8b7c980321ec4ea8b7d13de227c54382c3116a22cc5eb80d30f763002423c06716f121e643c884710f2226443d89d516fa27bc57e8aeb113e2a1c3f08a8d19aa2bdc4d289c7151a3354571887b13aa2df44f78afd15d6227c6a1830f15ea2bec24c8a870fc221c4440887513822c6c67b8807072a372c589812d034229344c48ba2934b2eec44280d317ad211e423889910f627545be89ef113e350c1878af515f6126457e8a870216269443d89d516fa27bc4f9889f150e27244288c5c934b201c6ae8887134a022c5eb49899c422b1244cc87b13aa2df44f789f315fa2bac44f8a870fc224ac5eb80d319ee221444c8bbb10fa22041968c5d1392262244cc89f150e1f8443d89d516fa27bc069888519e633dc45589f315fa2bac3678847179a2f0c4328135065a03346ba8d7318a227245d18707113121e644f8d43061e2bd46eb8adb15c6373c43c8ae306ae373a43cccd9125614a45e1486b8d3a3382442c88519ed357e51b80f917f527564ea88511abd27566af89d510d6357443c889f1a860c3c57a8afb093220fc57188b91589372e44f8d43061e2bd457d849916562bf45758d8718e2240c6e548b9913e2a1c2a088b9116a215c42c4d5d95fa2bac66b8c35113e350c1878af51ab921e66af886b15fa2bac66b8c35113e350c1878af510f22bcc55a896895e72bcc568887915fa2bac6af88751a12227c4ea8a870fc229e46948d49110a33da579caf31bf628ac5fd8b99147e367a4b4c8511abb38b469e8d5c910b22146794ab995722612568caf31bf628ac6af89c714822b445fd8969182e08743848c49048a23f44b38c1090f3357c428880692f7227c6a1830f15ea375c56d8ae31786310447887991c812ad66af89d5113e350c1878af515f6126457e8a87021629c455a89a5110d2bce0038af31bf628ac6af89c718052b465208dfb1456305c5688d9f8c8a367a6fdcd5f01f221d444f825b1a5a013407c8a691abe21ac57e8aeb19ae30d46a1830f150e139445a88b71bf625ec58f89c510f235d26fdcd5f18722ce46c888511bf521d64358afd15d6335c61a889f1a860c3c43a89c1138638b458f883f187236c457148cb99aa2a345d088ca97ff13e468b4d49913e350c1878af515f62e3c56d8ba11a91216642c8bfe93132bf45758cd7186a26246404d5f9abe30e457e8aeb19ae30d444f8d43061e2a1c2728213116a22dc4598bdd14d2013412d80f912f634b458f8bef16be096415c88071aea2a4443cc879070638b41678a6697bb2f745028a371806357c5ee8cc11742201c51b8c39113e350c1878a87042604b42948423178623c47208a6b164a2822660cbdd140a)))) (q (q (ReplayFast.packedGroup 6 0x296c6b188f1119638644838a0515f612644038423138a2ca462288ab0bca32545c349c5861e30e44e28e1d06ae275c66c8dd713ce2b14514812d1a2229ac5ad8a6908922ae270ec8cb100e241c6b18b77138a0d5c66c8dd70df2221459a8ab914d2096c70e8cc912ee1a8c6224a5b94b62dbc1874a5b94b6232c4038a9111e228144ad83291ada29b47208c19025a10641de826914f62fa43f58d05148a2fe2548cb0d152229b4134856917ce2d2c6ed80e71bba34b2548c8cb100e2c345368a6104d215a45f38db316952c3653586270f3230e458689c5137a2d145488cc8957338f46648c45175634b2483c8cb15f612645a3880706ae2662484c8df1a2f33244c18c4497cf31146c58cc912e638e45424be997d225745f34b4f8d3610a45fd8bfd0c6e2d3a5bccd1716f12b7e56f8909120e2ae2422c8cf0bca22ac5948c95119a25dc5f88d4295bf3204481890115712e1e5e48d4317e225da5c6c4031bba36925f8c9fd111d36064798d80992b039c6a14b71938a2dc2476c499168e2baa5b8c35916e1354e2958d5297132e244768c949b1f0b4c6c74c078c5a365a4c1c1870d4625da4b0c9611305332e6658c0692eb25d45f84b0d971a2c32442c9611109225e44b8b869c0725847014a91971a2a425b0cccb16c135f64b08d7c94df2e345374aef92c22bba691c9611a4534966928ade9b1f363c56f4b7596ea2b7a5f5cbeb15bd36366658d8c97572eac56f4e1d971a3872447c88f15bd376e6658dda9937258464d4b0f99962c3a715cccb1c5537064b08dc09b2f225c6cb4e399c722b7a6e9cdd315bd224e4498103042e21126abcd5715bd354e6a98ade98732c7c61c4b4b969630e25e4cccb17912dc65c68b7099eb258467a4cf392c233ca5adcb8d16b52ece66580cc9b4b332c2214bdb912e2f6a5ebcbd71b4a1a4a4c0cccb06161a8c3174c038d1e167c6018981176527de56f8a771baa2d5c01189f69a6f344c69b4bd595be33246968beb137923366658443119a0e32718c8971c6130e661c8bd5109a34c459c8c75178623cc5178ad915762b7449589a30b32004c68f89b915462ebc34e813711d22b5c50e89e7117e2aaa55dc3571575237e46f86391b152aae4b08b111a9a237c5558cf6934721346988c75178623cc4d18c2109421d041ce88e511aa28e45028d1119f604b46268a1714f528be4268d3118ea2f0c479892d145e287c46a8a051b4e226a50fc92d11e60e7450f885518421a442cc8ad31af531d62948aba917f09a4505892b146622fc5ca8599106a1a7463a895917092f5659c8bd493e72b7c4f98d6895572cd40e78aaa943b285450e497792ee333a59ac96116692cf659e8d8495571be45554abb900e2aea4dec973199d2cee56f8b3b1ab226f2430cadf10c21f1c4e08d92973f232c5178a0511ea23fc6d3892d1137226c5cf8c93179e308425088e51aed324e2cc8013192626e45148cea93f727144fd4977962a2f965ab8a8298e3240c4808c70967b039c59e48a795be229c2ca8be499971b3c56f49758f162b7a5c6c21315bd25863f08ade912f170c56fcadf1b16101444b8961171a12fc2ba897492c325841878af515f612645a38ccb174625dc5188961061e2bd457d8499168e2bac66b8c3519de316c41f8e2d0a523354546897715be333c44b8a7f199222c45e188f3125a09a462c8dcc92ef2b7c44b8d8b12ee25841878af51996375c56a4a7f95be362c202840705c225d64ba8a7e912f2b7c6c585e5112e22ac4b0830f15ea2bec24c8b471996316c22184fd0f3a346c5b2840515522e3456f8daf199622ec4b0830f15ea2bec24c8b47199e21042028aa9171a2b7c6c588ab112e17942218cab1462316c66584fd1a361e744588961061e2bd457d8499168e33bc6638ab7110e2c244038cd519462f04546889d17862f8c6204cc7880a2aa45c68adf1b1622ac44b85e5088632ac5188ccb1176256c663823b18b613f468d84a3116233bc5f0840515522e3456f8d8b1156225c2f28443195622ec6658c5b09fa346c3ce8a57116233bc4468a3d08462f044ec8d191b0928f651e8961061e2bd457d8499168e2bac66b8c3519de34ac5448a1897c32f84646889d10d21f1c5e389db195d21066648841156e26625b2cb6513ea2f044038ba3119536be62d8961061e2bd457d8499168e2bac66b8c3519de0d5c1db8e2c97c328f427a8bf117c229a45358dae97832b7c6c588ab1392219c5e04a5795be362c2f288971156333c2028a5713e6110c27e879d0946331c5018c571a822b7c6c588ab112e1794221879d1a2a36126a0cb8d156e35046568c5b1996346c56f8d8b13e622ac67789d315be362c455886909a232bc4ee8c8293a7314444289d713a635ba6a0ca7f18c232ac4208cc89adf35bc64148b195be362c2f288971156333c6778c5b080a29e44588cc91a822e344fc897514fe2e9c4f784430f3a128c66388a5195a13444428c50974f25841878adf199e22c46648ba715ea375c6658ad4916329e456f8d8b0bca225c455840511622aa45c68db51956110a458ca79080a25d453f88b11b6a14ac4fa8adf1b1617944558961061e2bd457d8ccb18b62ec427e879d0946331c68d8c83195a08ec4eb89dd1b222b7c6c58cef18b626dc6dd8c8c9b232e3c56f8d8b115636445598ae31b9e219c5e04bb195be) (q (ReplayFast.packedGroup 6 0x2d144038ae31abe29c43af8b751b1e2fc46a189e516222a144ad84f9170a341a6afc80705a62bec24c8b4715d628d461f887f07c6357c6a18b75140237942868a6e93032d1c5d1486b92e62d1c5848ba315c6233c457886b14e22fc46c589811a7d21ae4b98b111466201c43585a117fe039c6c54bff96ea363c5f88bff1a85357e6af80f9140e351c0034c3f95f612645a38aeb187e32044688b331c4230dc5624d5394622d146a9875f102635d26a9c80715f612646a98ae31b0a0f8c6528a35100e250451f8b4f12b228fc5bc897f150a350c5b88a6919fe2fea5a7c5a1085233845fd8d5f026e29a46a18b4f16e22d5a652cbd710fe28d4403886b194a2ccc69e8d2516ce096c6014d5395da14a45e14b0f9b1622ac2f288cd1b4a061c69f49bd930227f469f4b4595f612645a38b08946328c45468c9497ff27945ff8b4495d32bec24c8b47174532561ab83b71c5928c657d849914622d1c5d18c9515d226f45878d3f1aa6233a64ac871192a29c4494894f1666002c70b4c95951a2bec24c8a31168e2bac64a88711252282c497888f151a230a447c87711e6233c5ba888f17e2350c4f28b4512b613e46268d02946332544388a3115d215546e38d6b01ce3612518ca3112522bec24c8b3f15da2b7c5388cd7151e2f0a56fcadf1b662a3c3af8bcd186536ce5468afb093228c44948b3f15da230c5e14adf951a2bec24c8a3112522cfc5768a0b15be204c57088c3188a36cc5e14adf951a2bec24c8a3112522cfc57688c3151e2f0a6b5ca79108e333a66bca8d11852a3e4368a8f18652bd657a8cd697ef2bd45fb8d6a90ef21dc56f4adb95ea2b6a571caf51bae2b8a6a1cd4318712bee57a8afa9a7b21dc69e8c4e96132c2466a4e2d9a7a21dc7164ac5958a2b8a5d1cba319a9314669e887718a136ce57a8afb09322d1c66a8d430bca22ac5d18db3179236945a58d85114215a458a8c6115060b846968dcd11ee1c5454e80430e4a30aa461c8771a7a11c42948e2c90e32bd466a8afb09322d1c58449bd937a21c466488c306623722667cccf19912f364518bcc9aeb2d045704bcd928e002a64acc9506ae201a6afca411abd325657a8cd515f6126464a8bcd14e235d44948a2d19be16845998d3715d2039c4678a5b0a0a371c2548b3d1a5932565a38ba2979b2f341ab8806919f25cc6c24bcd9aea2f3453c8ae9115617946d24bcd945a24a470b800b0b222ccc6f18ce912e6254c5884d378016385a583ca0b12b2204c5838cdf1a6e16826bacaf519aa2bec24c8b47161121de57a88769a7b34f457acaf51a87350c187487389f2340a421c38b065a342247bc92f11e63734626800a967f361c2c88b3e9aa727f46a948ef98e223bc47b8c7297b711a45ed4d8d8c723632559cab315c521de43b8afb093121de43b8b4715d521de43b884310e635d269ecd3d1799211e45584b91b4925fe4bf88469a87350c45788cf192a17944668bf112ee2ca2676c92f1a4e32fc090830319d9254e66e895319c5335e57d8499168e2bac66b4a8d986a2a345a3849915f62bd4422830e951b2bac66b4bf797ee2baa571cae319a92fde5fb8b4696e3003c5b84cd599aa2a346048bc3119614a44034871937a2d141f98cc8981330244388b9f188121c660488cb10e2287c5bb4a5b87e60cc463d4b0f915612e45874c0998122bd41878d4315ea0c3c59488af188a179464a8bf1119a25da67ec62719f930266048a5b19aa2a3446588ff14b6232c66a8a8d100e26a42948bc291ff332447f8b771ac62e5c5e188610c5a2b546eb8e311116237c67a4c0994b63024465880719aa2a344d48529178526a64658a3304d224ac47989a9172a166400988e91a3e26e450e88be90c3232c403886710c21d5c6038d729813302452d88ff1ac62ddc465880710ce2bec24c8cd5151a365c52d88ff1ac62e5c4654d97978618b43ab8d9715aa375c6ab8a0512c225dc534829712e92e5e49588f5146628145cb88e911ce34d247fc8cb100e335454688ff188221845498bc29813296c6048cd5151a35345e188cb0a52201a6a6cd631a9a232a604ccd5151a232c5498cd5151a2f0c4658529100d25864658a3312c22b142a4813718121a3c5998ce114e231144c18cca9a9b2e5c34e8d4c94b7296c4938a3719b2232c1ab880699b333646eb88cb100e214c53488ff188227046928b01061e266461c860516b62804696499981f22f5251bc8cb100e33545468a371196201c57d8499168e266447988cb14b60e74493880711fe31041ab8cd9178a375c3478d2517362c046648c25138a0c3c6228a61169634b42d78e2a93330d5c4cc4a378a522f0a493ca5b11fe310449388cb100e270466a8a8d146e249c66a8a8d1196201c2948bc304b60e7447989ba946f28dc5e1839d11e6108c1f18c25002626e453e8a69034223c43028c39061e2ca448f8b3b188923c621188f1187227ec5ad8a011b0923c6187891f17d6350a51bc8cb0a52201a493ccd5151a232c40382690a522f0a52dccd5151a296c5e188cb0a52201a506ca0d12b2249a52dc8cb1ac6296c51b88f1140a201c5b7830f120e35b45868d10920f241c52d8a371196358c5b7830f11e220d44e28b4b1bb631146c5897317d638624e2c569047e309270ccae112822d8a6edc1911b66376c14d80e712e6361252dc9071ac6) (ReplayFast.packedGroup 5 0x224c4798a0c9aa72a346a98aec9b0f24bc5188d8714b6255c63d88c51a5a38e46304c33951a354c5768a2d125230cc005882b153a2e6c4dc88ea9aa711c42948e2c91df28c4521cda50aea12fc630495792ae290c4774a7994f236946a98a791b4a25045b14da5915617943dd8da49aa731145704b8b945a2e2c69b4a31951a32545184c6191423182518ca311aa6225c438884315f62acc5c78a79144e28d44958a791546253c4a988f916c5289e4b98a2715d1210e5468afb1462225c5598b8f1aa629e45768afb09322d1c5758ae9108637044328d090302374a513cafb093224ac6be8ac5144e2a8c4a98b1095472ccc5518b230d1e004c47548979aa6225c5188e3b15c62bec24c8b4712e6236c46c8a79174635f4562813713021684639887f1b1526065198ce114e2362c45585e51b4938ee53c8afb093228d45718b471c7624ac5d18d7d158a04dc4c08ce29c772b8c4038a7915f612645a38ba31c7628d447c887f187d38ee6c58e3b188a33246928bf70a522f0a43fc80710ce27244f988ab10fe17945d98da506161c1c07388a1191e33cc6308c5113ae134463348f9915629c42f28da4912f2bec24c8b471611354e5188afb1aa62acc4388b8f112e23e457d8a3115662e3c710886d14e21d7c5b18b15115617946d288cd12c921b651a892b10da2ccc5518b230d1e004c47548f992e623e45388b0e91f321c44958a3310da2ccc5518b230d1e004c475c8eb11f230f24b2c18717c93886710875f162138865748e2115d62bec24c8b469c432bec5188ab3171e388451a886d0b422ccc6c3868f0b3e25946f48cce9c43362c57d84991c422b1451a892b141633742d08b330b3e28fc63c864517fa29046a18bab1b09337651a892b19b937a612d8de8912f354c44b4aed951a2bec24c8bc315da2cac42f4897951a2bec24c8b4715d621da432c865112e3424294832d17b638b243bc87708e214a47164a3f9b0e28fc4ac893711de28ec63d4d5395f612646a9886b100e28c457d8499159223cc40389bd146a24ac5eb88a315c62eb46108cdf12a629c44a38b751b1e2fc46a189e5150a256c4394bad946a2eb43af8b10975b24ac46d88d919be16845518c7300260e745d68d8b199e039c31c884697af24ac51a898119be254c4098bd6937b2bec24c8b4716112b264b98b4716122b8c46788af16221a745648a711b1e26f46c54ac9915e24ac46d88d9159216845518c7300260e745d68d8b17aa039c5c64d53968e2e8a610c8db11b216845518c7300260e746104981925623cc46d88d90b422a8c6398013073a3082435ca3115f612644358afb093226046a988a31462))) (q (q (ReplayFast.packedGroup 4 0x24b46c04985930a2bd461a49859206240461e89851a1e2b1c71682571a1d38b60cf8e2c987b343c1ab88069a1f2acc48089031a1e2bec24c8c3d11262b8c51c8e19100e22ac2f28de3119e2fac45380e713fa2f2469f48cf9156233c3dd8da516c215d46304e199bc638646c58beb12e528e651c8a2d1252201c5a08c47160e2b845b188af0bca229c07389fd17922c545884893968e2e8a61ecafb09322d1c5844d0f98e2343c61e85a110e22e8451689291126254c5064ba195662b6c5d04de3945a24a43af8de305822ccc0058b88988f311c5f58a4316c5311e4b98b10941b2acc51c88f512522834623487d90fa2aca480c901156528e651c8ab29207240c559cab3151a325270ccc451c312ace5598beb14612ace4f78ab29143008c09e8b1493df2ba451889ef114228c45778023162a3612450c885146222846c289f718a12ace5598beb14612c565f28b1495672bec5598ae314622bec24c8b47161229e4516892915f612645a38aeb1a6e2ccc6f18d2f12522e2a697cd2f0a52201a697c9531a5e04dc47488e71a4e24bc5188a77128e25644a58cbf11e60c0c6408b5517a616346828c4b0b2220ac159869119da27344dc8c1f18623742559cab310e22e3c6198ae111de3112619cc33125e28b44948a0b1b0e20d40968d5311d6) (ReplayFast.packedGroup 3 0x30f457d84991afa2b1409b8a330df22cd4701868f025a25cc5998ce919c12eee5dd8bc314521a3c5998ce114e2332c6ea8ce90259375661e8dd512ba2f9a514cab3140a28a2433c87d187a201c43389c915f612645a38ba315d628cc6c589f3199e30f4559890901a6061c3518e3d04b634fa667cd7d158a32846678d231b1a2eec3838bc307d633d2650cab3140a328467e48ed90fa2bec4768d08951b2a3443b8afb11d933f65598a0519f924264848c3c966b2acc61e86f9140a2bec24c8b3513ce28a45624b35987a221459a8d169a4730f46678d8b0c72348a61ecab3187a35fc6388ba1106a281447a8cfb130a)) (q (ReplayFast.packedGroup 2 0x169461e490195f624044818cb295f72acc1ab880693db2acc4f68c3c95672acc57d8c71106a21c46bf88f5140a2a344958d8119f52a365468afb95f612645a38ab3172e21f25a3cb47161121f661e887d10ce2bec24c8b4717462bac5198d7d187a2acc450890912e6096c71e4d7d9afa2b1409b8ca11776) (ReplayFast.packedGroup 1 0x57488ed13da2acc4818cfd199230f462248ed95f623b267ec90119f930f64c18c3c93db30f44f6888495672acc64d8c3c9207))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002000040040050200010000000440040022040401000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002000040040050200010000000440040022040401000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  exact peel_all [9,34,48,58,66,73,77,90,102,106,136,153,160,162,174,186,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b33,b36,b38,b45,b51,b53,b68,b76,b80,b81,b87,b93,b102,b117,b120,b121]) rfl
