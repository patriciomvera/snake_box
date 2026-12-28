import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 136905641074869)) (.fork (leaf 58384693) (leaf 469148033815))) (.fork (.fork (leaf 476933612333) (leaf 38521659407)) (leaf 56171187))) (.fork (.fork (.fork (leaf 4407735) (leaf 140204578693311)) (.fork (leaf 1267728283084202655529647472768) (leaf 58384705))) (.fork (.fork (leaf 461496689413) (leaf 101717107974297)) (leaf 4596271)))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 43085619283)) (.fork (leaf 4424105) (leaf 117110136348821))) (.fork (.fork (leaf 136901614280873) (leaf 1138976170883411369896697168012)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 792339658304644129070137147424)) (.fork (leaf 645) (leaf 112705378295877))) (.fork (.fork (leaf 139103322218653) (leaf 56154801)) (leaf 4522465)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 25 50 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 69825498701855)) (.fork (leaf 70927023611969) (leaf 649))) (.fork (.fork (leaf 4571561) (leaf 53328528793617)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4456897)) (.fork (leaf 434515632827) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 99515801968661) (leaf 26)) (leaf 473980461859)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 100615582834823)) (.fork (leaf 70926889525345) (leaf 58039191))) (.fork (.fork (leaf 56548065) (leaf 53385567)) (leaf 55958169))) (.fork (.fork (.fork (leaf 51809779796) (leaf 5014111)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 127007083520135) (leaf 119311307448473)) (leaf 141304224751809)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 4 2 (by decide))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 990414902064898750246649135120)) (.fork (leaf 4407711) (leaf 445120127705))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 50467438656)) (leaf 69827243532351))) (.fork (.fork (.fork (leaf 56728311) (leaf 112711552966797)) (.fork (leaf 54532587) (leaf 66528305913909))) (.fork (.fork (leaf 136905641205941) (leaf 1109252612881106658073752371264)) (leaf 4424093)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4440451)) (.fork (leaf 55530505150469) (leaf 86322064891931))) (.fork (.fork (leaf 53565813) (leaf 54712833)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 53188935)) (.fork (leaf 4497955) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 68727060930605) (leaf 127007486189767)) (leaf 55433817)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 62129722466349)) (.fork (leaf 583) (leaf 46734412161093))) (.fork (.fork (leaf 55220799) (leaf 54155709)) (leaf 448073278175))) (.fork (.fork (.fork (leaf 4489629) (leaf 4456873)) (.fork (leaf 5014110) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 4555179) (leaf 40266702889)) (leaf 40133315338247)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 133)) (.fork (leaf 4424149) (leaf 4465183))) (.fork (.fork (leaf 53205321) (leaf 931005867666333557035696324664)) (leaf 56892171))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 43354087511)) (leaf 139103322218701)) (.fork (.fork (leaf 136904298930329) (leaf 4440571)) (leaf 141304358985919)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(monoC true 8 5 (by decide))⟩,(incC true 11 22 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 1168690358751333830316596461656)) (.fork (leaf 128108608643271) (leaf 4424089))) (.fork (.fork (leaf 94018647187587) (leaf 1247918824308831417896466317432)) (leaf 58006419))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 106115288703145)) (.fork (leaf 86322065793051) (leaf 118207768879239))) (.fork (.fork (leaf 457201197817) (leaf 57809787)) (leaf 103915996749877)))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 40133315338245)) (.fork (leaf 841863304062539150880236142612) (leaf 53025075))) (.fork (.fork (leaf 53017886822) (leaf 4424137)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 53598585) (leaf 4440549)) (.fork (leaf 57645927) (leaf 55531042086981))) (.fork (.fork (leaf 4571549) (leaf 4489645)) (leaf 97318390243373)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 467805692693)) (.fork (leaf 136901614297269) (leaf 141303956119769))) (.fork (.fork (leaf 49796268086) (leaf 26941189365801)) (leaf 120407194820635))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4424081)) (.fork (leaf 35737416605737) (leaf 7129))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 50064736314)) (leaf 135805190037671)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 66528306044981)) (.fork (leaf 665) (leaf 53762445))) (.fork (.fork (leaf 51407077454) (leaf 70926620958809)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 42145980485) (leaf 476665144109)) (leaf 124808194449539)) (.fork (.fork (leaf 123709890896077) (leaf 4538849)) (leaf 106115691372703)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4571563)) (.fork (leaf 1188499817268455153417153937504) (leaf 70927023808609))) (.fork (.fork (leaf 450892194535) (leaf 134702322327605)) (leaf 1084509830362490931464203714614))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 39192829977)) (.fork (leaf 55401045) (leaf 87421711769627))) (.fork (.fork (leaf 4530727) (leaf 451026428647)) (leaf 136901614280857)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 141303956185305)) (.fork (leaf 138003407855771) (leaf 106115557138605))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4555259)) (leaf 127005875314855))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 57252663)) (leaf 464718308107)) (.fork (.fork (leaf 443643552467) (leaf 1084509830141125496230477217846)) (leaf 435857973953)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 681)) (.fork (leaf 48856629288) (leaf 58384737))) (.fork (.fork (leaf 109411004637315) (leaf 66527500738633)) (leaf 4522491))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1267728283084220669928156954752)) (.fork (leaf 58186665) (leaf 473711993635))) (.fork (.fork (leaf 50601672770) (leaf 57072417)) (leaf 463241732871)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 931005867666333557036501631032)) (.fork (leaf 35737953558581) (leaf 29139004465157))) (.fork (.fork (leaf 141304224751841) (leaf 70927023743041)) (leaf 55056939))) (.fork (.fork (.fork (leaf 4456857) (leaf 139104933028021)) (leaf 4555247)) (.fork (.fork (leaf 464449839883) (leaf 53221707)) (leaf 55827081)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 68725718491165)) (.fork (leaf 1158785629363652716749034520660) (leaf 16084304263614980227))) (.fork (.fork (leaf 106115288719541) (leaf 4505987)) (leaf 443509318355))) (.fork (.fork (.fork (leaf 440421933773) (leaf 136904835899593)) (.fork (leaf 80823433846787) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 444985893593) (leaf 441898509007)) (leaf 4571537)))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 140202699579551)) (.fork (leaf 130) (leaf 5021876))) (.fork (.fork (leaf 44964896879) (leaf 123709622395033)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4260217)) (.fork (leaf 29140078370853) (leaf 4489665))) (.fork (.fork (leaf 53330676293663) (leaf 57990033)) (leaf 58384669)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(endC h 13 true (by decide))⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 139103053717709)) (.fork (leaf 70926621089897) (leaf 4571571))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4538781)) (leaf 136904298930377))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 55530236715013)) (.fork (leaf 114912724033613) (leaf 54499815))) (.fork (.fork (leaf 127008828317795) (leaf 139105067032699)) (leaf 4440493)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53401953)) (.fork (leaf 101716973658265) (leaf 66528037642313))) (.fork (.fork (leaf 54663675) (leaf 53332555735117)) (leaf 53942691))) (.fork (.fork (.fork (leaf 55450203) (leaf 62127843418185)) (leaf 4489643)) (.fork (.fork (leaf 53823291506) (leaf 87421577420827)) (leaf 4506089)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 58384727)) (.fork (leaf 18143888236565) (leaf 58219437))) (.fork (.fork (leaf 55530505183301) (leaf 116008879808643)) (leaf 62129454227497))) (.fork (.fork (.fork (leaf 54860307) (leaf 57826173)) (.fork (leaf 72019286728707) (leaf 51129505521691))) (.fork (.fork (leaf 68725718556701) (leaf 55531042054213)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 56711925)) (.fork (leaf 4506001) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 123709622493337) (leaf 72019286777859)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 54696447) (leaf 4334095)) (.fork (leaf 4587977) (leaf 4473257))) (.fork (.fork (leaf 45636067449) (leaf 53286355050)) (leaf 41877512257)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 460288582399)) (.fork (leaf 56908557) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 40132468775) (leaf 4571565)) (leaf 4407719))) (.fork (.fork (.fork (leaf 460020114175) (leaf 64328208916533)) (.fork (leaf 135805189939383) (leaf 33538661785629))) (.fork (.fork (leaf 4522451) (leaf 52642485)) (leaf 139104127393965)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 54483429)) (.fork (leaf 52883652708) (leaf 120406926254107))) (.fork (.fork (leaf 4358513) (leaf 478275953455)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 29140078338053)) (leaf 52822711)) (.fork (.fork (leaf 4456905) (leaf 454113813233)) (leaf 15976151900248694787)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1109271653573446052925511303232)) (.fork (leaf 121509793800269) (leaf 140200686117047))) (.fork (.fork (leaf 139104664330421) (leaf 4506027)) (leaf 4440573))) (.fork (.fork (.fork (leaf 4473219) (leaf 44025258081)) (.fork (leaf 1104319288879598739917588643902) (leaf 437468783299))) (.fork (.fork (leaf 55528894341157) (leaf 762606125262424593148619816980)) (leaf 123709890928845)))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4555265)) (.fork (leaf 47830836371463) (leaf 12644987756547))) (.fork (.fork (leaf 55614063) (leaf 4456895)) (leaf 4473241))) (.fork (.fork (.fork (leaf 4424193) (leaf 24740957921293)) (.fork (leaf 68725718556749) (leaf 4456849))) (.fork (.fork (leaf 141304358969569) (leaf 4522453)) (leaf 4268551)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 141304358969537)) (.fork (leaf 53959077) (leaf 56875785))) (.fork (.fork (leaf 4506083) (leaf 460154348287)) (leaf 46843117578))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139105066262651)) (.fork (leaf 1010224360840251973481320841240) (leaf 136904835899561))) (.fork (.fork (leaf 58384725) (leaf 85222151577731)) (leaf 53582199)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4571545)) (.fork (leaf 473846227747) (leaf 57629541))) (.fork (.fork (leaf 623) (leaf 140200686117023)) (leaf 4596271))) (.fork (.fork (.fork (leaf 435992208065) (leaf 55810695)) (leaf 55253571)) (.fork (.fork (leaf 53332555767837) (leaf 123709085556937)) (leaf 62128917192781)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 117110136316053)) (.fork (leaf 58399683) (leaf 136904835915945))) (.fork (.fork (leaf 58384741) (leaf 4407687)) (leaf 4530727))) (.fork (.fork (.fork (leaf 154) (leaf 1223161534459014884901141201006)) (.fork (leaf 615) (leaf 140200551833759))) (.fork (.fork (leaf 4440475) (leaf 1049828770395719859609753681960)) (leaf 671)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1158778375661147563935220793428)) (.fork (leaf 121506572230797) (leaf 46173003905))) (.fork (.fork (leaf 130307497500845) (leaf 135805324288227)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1010224359954776731096469012504)) (leaf 54876693)) (.fork (.fork (leaf 58022805) (leaf 97318390276241)) (leaf 122606218076311)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4522493)) (.fork (leaf 55073325) (leaf 97318389293101))) (.fork (.fork (leaf 57056031) (leaf 455858856691)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 1129071441200555326253214793800)) (.fork (leaf 54494462076) (leaf 585))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 70926621089889)) (leaf 125909315919971)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 37933755179011)) (.fork (leaf 121509793341517) (leaf 125909316690019))) (.fork (.fork (leaf 4473321) (leaf 16084238292916330507)) (leaf 1054795642494563965795006758954))) (.fork (.fork (.fork (leaf 54352341) (leaf 4440499)) (leaf 57088803)) (.fork (.fork (leaf 123709085556881) (leaf 67627817787491)) (leaf 85221614641283)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 472369652513)) (.fork (leaf 4588027) (leaf 62126769446957))) (.fork (.fork (leaf 128108608430249) (leaf 99513654517813)) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 43219853397) (leaf 70926889590897)) (.fork (leaf 123709622493385) (leaf 141304224768237))) (.fork (.fork (leaf 124802288099427) (leaf 95118293082253)) (leaf 4555235)))) (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 66524279119913)) (.fork (leaf 58384761) (leaf 4440501))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 13745036271621)) (leaf 629))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4456929)) (.fork (leaf 53778831) (leaf 56924943))) (.fork (.fork (leaf 53008689) (leaf 443375084243)) (leaf 54680061)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 5021748)) (.fork (leaf 85214097530891) (leaf 85221748859011))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 112706183602245)) (leaf 4456961))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4243813)) (.fork (leaf 35736342732817) (leaf 4407695))) (.fork (.fork (leaf 48051224604) (leaf 4407723)) (leaf 74225826193411)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 42414448713)) (.fork (leaf 85214231748619) (leaf 4555261))) (.fork (.fork (leaf 7194383321030331514884) (leaf 67627683438643)) (leaf 653))) (.fork (.fork (.fork (leaf 4588005) (leaf 54319569)) (leaf 98)) (.fork (.fork (leaf 66527500738601) (leaf 107212249784323)) (leaf 35737416605713)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 55024167)) (.fork (leaf 76425118900227) (leaf 53331750395921))) (.fork (.fork (leaf 48453926946) (leaf 128108474425541)) (leaf 127008023060679))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 442032743119)) (.fork (leaf 1044890913106887354177939357734) (leaf 99517815234611))) (.fork (.fork (leaf 57662313) (leaf 881482221023039860632889884708)) (leaf 53332287332425)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4473289)) (.fork (leaf 4473315) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 22541129293831) (leaf 137997233135739)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 4563499) (leaf 53328528777233)) (.fork (leaf 52229017165851) (leaf 4555257))) (.fork (.fork (leaf 56187573) (leaf 66528037642341)) (leaf 24740957888517)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1010224360840251973481186525208)) (.fork (leaf 101716972740661) (leaf 55040553))) (.fork (.fork (leaf 134702591025205) (leaf 136905775440055)) (leaf 114912724066449))) (.fork (.fork (.fork (leaf 467537224469) (leaf 58384765)) (.fork (leaf 54303183) (leaf 657))) (.fork (.fork (leaf 140204578660475) (leaf 139103322218709)) (leaf 106114751766697)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1188499817268455153417690808416)) (.fork (leaf 69827243729007) (leaf 4506057))) (.fork (.fork (leaf 53330676293661) (leaf 127004935774343)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 57285435) (leaf 440556167885)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4432411) (leaf 114912724066501)) (leaf 70927023808625)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4538755)) (.fork (leaf 437334549187) (leaf 461630923525))) (.fork (.fork (leaf 53926305) (leaf 226)) (leaf 4555181))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 871577492225609515379708264480)) (.fork (leaf 56531679) (leaf 633))) (.fork (.fork (leaf 647) (leaf 39058595863)) (leaf 599)))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 68725987057741)) (.fork (leaf 140204713140347) (leaf 4260209))) (.fork (.fork (leaf 135805190037703) (leaf 56695539)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 470893077275) (leaf 55417431)) (.fork (leaf 40134925950981) (leaf 4407779))) (.fork (.fork (leaf 57105189) (leaf 1257824460501553204927940493436)) (leaf 4407803)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 66526963769417)) (.fork (leaf 112711552868493) (leaf 4563499))) (.fork (.fork (leaf 55531042021381) (leaf 62129722662957)) (leaf 4407743))) (.fork (.fork (.fork (leaf 601) (leaf 451160662759)) (.fork (leaf 68726792233005) (leaf 70926889590881))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4588003)) (leaf 455590388467)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 80823165411331)) (.fork (leaf 123710025212113) (leaf 4440525))) (.fork (.fork (leaf 453979579121) (leaf 4522393)) (leaf 4456921))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 54628696190)) (leaf 98416693764227)) (.fork (.fork (leaf 22541129293829) (leaf 447939044063)) (leaf 54335955)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 125907840344261)) (.fork (leaf 931005867408065628105368862776) (leaf 15971647750865510403))) (.fork (.fork (leaf 4424185) (leaf 123709890863261)) (leaf 140202833862815))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 134702322065461)) (.fork (leaf 24740152582149) (leaf 56515293))) (.fork (.fork (leaf 34636696870935) (leaf 4473337)) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 58384695)) (.fork (leaf 91818818592899) (leaf 4366867))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1158785629216065251710269030484)) (leaf 58383297))) (.fork (.fork (.fork (leaf 4489723) (leaf 26941055115281)) (leaf 46732801122309)) (.fork (.fork (leaf 136905775308983) (leaf 66524279136309)) (leaf 121510062301261)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 475322802985)) (.fork (leaf 46734143692805) (leaf 72018481422339))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53689057392)) (leaf 1158785629363639204299945443412))) (.fork (.fork (.fork (leaf 4506029) (leaf 136904298930389)) (.fork (leaf 141304358985975) (leaf 103916265447477))) (.fork (.fork (leaf 99516339658901) (leaf 66526963769429)) (leaf 14844816416771)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 478410187567)) (.fork (leaf 437603017411) (leaf 47380054034))) (.fork (.fork (leaf 62125695672361) (leaf 85214097530899)) (leaf 250))) (.fork (.fork (.fork (leaf 56367819) (leaf 472235418401)) (leaf 4522397)) (.fork (.fork (leaf 448207512287) (leaf 130306155323469)) (leaf 43488321625)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 38655893521)) (.fork (leaf 52212482138) (leaf 53332287299657))) (.fork (.fork (leaf 43756789853) (leaf 54893079)) (leaf 136905775440087))) (.fork (.fork (.fork (leaf 4489677) (leaf 55990941)) (.fork (leaf 1129071441495703231432567619656) (leaf 70927023824991))) (.fork (.fork (leaf 58203051) (leaf 30239321546759)) (leaf 452368769771)))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53746059)) (.fork (leaf 4555177) (leaf 121510330736797))) (.fork (.fork (leaf 4440533) (leaf 4407683)) (leaf 67627683438675))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 136905775554793)) (.fork (leaf 4506061) (leaf 49259331630))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 76424849481731)) (leaf 72018749874179)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53002939)) (.fork (leaf 16079734143533146123) (leaf 577))) (.fork (.fork (leaf 4571585) (leaf 467671458581)) (leaf 955748349207967563039883952259))) (.fork (.fork (.fork (leaf 452503003883) (leaf 1193447346517305449837751713954)) (.fork (leaf 141304358772929) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 124807791796355)) (leaf 4473301)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 130305886822477)) (.fork (leaf 871577492225609516479488393248) (leaf 643))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1025081454921766890906921844766)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 125906229502117)) (leaf 4440531)) (.fork (.fork (leaf 641) (leaf 46574649350)) (leaf 56351433)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 172)) (.fork (leaf 4538777) (leaf 53332287348821))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 452637237995)) (leaf 4407783))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 134702322573365)) (.fork (leaf 940910596906454227163330347068) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 575) (leaf 990405230067978467210733617168)) (leaf 56138415)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 47245819920)) (.fork (leaf 101716973494325) (leaf 26940249612297))) (.fork (.fork (leaf 107211712913411) (leaf 95118829920301)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 4358521) (leaf 87421577519247)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 113809185431687) (leaf 55630449)) (leaf 767577834835439091427274276886)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4342113)) (.fork (leaf 4424129) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 138003407790235) (leaf 4465183)) (leaf 130304007577645))) (.fork (.fork (.fork (leaf 54139323) (leaf 470624609051)) (.fork (leaf 99517413531813) (leaf 53975463))) (.fork (.fork (leaf 117111747322053) (leaf 4440477)) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 114912858316945)) (.fork (leaf 455456154355) (leaf 464584073995))) (.fork (.fork (leaf 469013799703) (leaf 7147429601283)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4538829)) (leaf 35736342749201)) (.fork (.fork (leaf 120406926319643) (leaf 625)) (leaf 136904835915977)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 48185458718)) (.fork (leaf 68727597867061) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4571523) (leaf 124808731320451)) (leaf 4587989))) (.fork (.fork (.fork (leaf 4538825) (leaf 35738221977645)) (.fork (leaf 80814775779332) (leaf 112713163448397))) (.fork (.fork (leaf 4587981) (leaf 466060649233)) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 136903761928345)) (.fork (leaf 4555201) (leaf 62125695688749))) (.fork (.fork (leaf 31339772813353) (leaf 127008962797667)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 41743278143)) (.fork (leaf 99509627953173) (leaf 140204577906811))) (.fork (.fork (leaf 35737416622125) (leaf 69827243663455)) (leaf 4506085)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 26941189365777)) (.fork (leaf 99517816021045) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 4538769) (leaf 34638307647519)) (leaf 4588001))) (.fork (.fork (.fork (leaf 52828443) (leaf 4522489)) (.fork (leaf 139100905971885) (leaf 106115288703129))) (.fork (.fork (leaf 44) (leaf 55237185)) (leaf 470758843163)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 56498907)) (.fork (leaf 1059748007188411278803332268172) (leaf 53332555702301))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 1188499817268455151218130681952)) (leaf 4571547))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4473271)) (leaf 53332690001951)) (.fork (.fork (leaf 4522497) (leaf 72019286745091)) (leaf 476799378221)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 452771472107)) (.fork (leaf 11545476112387) (leaf 457335431929))) (.fork (.fork (leaf 122) (leaf 432904823479)) (leaf 106114751766673))) (.fork (.fork (.fork (leaf 4440491) (leaf 466194883345)) (.fork (leaf 139103053652125) (leaf 1105924))) (.fork (.fork (leaf 464852542219) (leaf 58384753)) (leaf 140204444672231)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 128108608643239)) (.fork (leaf 4432411) (leaf 443777786579))) (.fork (.fork (leaf 120407060602907) (leaf 100615985504407)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4325757) (leaf 56335047)) (leaf 137997233119347)) (.fork (.fork (leaf 4489725) (leaf 1267728283084220674327277469824)) (leaf 57269049)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 55777923)) (.fork (leaf 4497955) (leaf 125908377215173))) (.fork (.fork (leaf 70926889525313) (leaf 42951385169)) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 4538837) (leaf 463107498759)) (.fork (leaf 457066963705) (leaf 138003542139035))) (.fork (.fork (leaf 53332689936415) (leaf 136904835670185)) (leaf 46440415236)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 66526963769431)) (.fork (leaf 68727329169461) (leaf 54843921))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 55974555)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 51132995575837)) (leaf 66526426865737)) (.fork (.fork (leaf 137997098901619) (leaf 105014032031887)) (leaf 440690401997)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5b426748b5853a018a459c0ab0b6122c61c58134915f1af424c48ad8462162a455c627080d22a60cb85008ffb0d9c3fe48a7821a1ff2452c4010ff9228e0c887fc914313e43fe489f8ffa0abc20b489d8ffa01bc20b47b18f621ff244dc3990ff922660a087fc912f09943fe4895804e1ff2449c6af0ff9224624487fc911f08a43fe488d8b021ff2445c1050ff922260de87fc8fff1ff428c87fe910f1ff405487fe910b1ff41c487fe91071ff409987fe91031ff412b87fe90ff1ff400a87fe90fb1ff435d87fe90f71ff424b87fe90f31ff411787fe90ef1ff4273841690eb1ff415b841690e719043fe4871883a1ff2437c1bb0ff921b62388327048921ae25a87fe90d309fc3ff486780821ffa432c6910ffd218e23487fe90c3083c3ff485f8ffe00b40d7472f8e5e1ffa42ec7ff091e06ba42dc4430ffd216606387fe90af176c3ff4855829e1ffa429c2790ffd21463fe849b0ffd213e3fe82330ffd21362c687fe90971ffc1b487fc90931ffc28187fc908f1ff416787fe908b1ffc34987fc90871ffc0c681ae90831ffc27a81ae8e231c443ff483f8ffe06843fe483d85b61ffa41dc0930ffd20e633c87fe901f203c06448378a7a06e241ac297057920ce0098831847e0d323fac7f50fe21aa401883a103ba07940c3810108f61fda416c81710360d942c28669010a0eb434687fa905f175422a8371104e1f1c3e283af059220bc3f886a90fea1f1c0c3810108f6081c3fb82d903ca08d41d082fd0326032c416482f83ba00c4136819303ca032c398881184ea20440a4482d86920522413c5b90f8e209a415c177029120a62dc88278c020522412c66910470eb434648218c4e101c0d348018c92200436b86d90bce0cb403282f490031fbc2da80af0a3e01942f386dd0659207e40b881b103e0d9433483ad0b0a02143fd868d02e20194400832d0df61e140d14801888e0d9433483ad010a1614400481f9036205c2c28365010a1bfc381881d83461e042074817888e206e0a8856102e2192440c881b0db21b7440b481b9036070c2688561041605c433d80650ebe0cb240dc0af05ea16d43f786d70bce1d643ad832d0cf6109c10584d090331b6c36f88178d3e1fbc2f388158a3e16d2409c1dd04da0b22408c3490a4d203e161822d016e138c35283c3012a18cc05385a890170b0c3c68787101520362dc83df0c02149c401480b8d6e00bc1ff8809881e1bec0d1480785420cb2402c0f305fa10a41a4880384ea1f0c0a44801881e1fec3c5868d065a05c403247fd8c8a1ff23ffc4230ffb138415847fb8ff61bec38081a30f0619ea3fdc40f0f021e240d186fd0cf51fe615e874709d51fde3a4874b057a1f7427547f58cc21fce30a87f18d5208723f7c471077d1fb6240837a8fd70fc41bd47e985760dea3f3c03506f51f96341837a8fc7059c1bd47e186f606cc08f47df86f6169408f47dd86f6092c08f47db876a105a3ecc15d082d1f5e1d4850a8fab052c28547d388be142a3e8c2090a151f3e2ae850a8f9b144c28547cb8146142a3e4c4a70a151f1e28581a505c51f16285867d05c51f0e285854f05c51f061bd813701391efe1bd825901391ef61bd801701391eee1bd86bf01391ee6285850f04891ede28582e904891ed628580a104891ece28585a704891ec632c84168f5f0c7c20b47ad8bba105a3d5c3b3082d1ea613784168f4f105c01981ae8f4b105c2ab81ae8f47105c19b81ae8f43105c06c81ae8f3f105c1e481ae8f3b17fc04e479b87ba02723ccc4d701391e5e12e809c8f2b006c04e479385ae02723c8c09d0cea16823c7c09d03ee16823c6c09d065216823c5c09d0bca16823c4c09d076e16823c3c09d02be16823c2c09d051216823c1c09d009a16823c0c09d0d3216823bfc09d0a2a09123bec09d05d609123bdc09d014a09123bcc09d0b5a09123bbc491082d1dd611584168ee7160c20b4771848a042404e476f848a188c04e476d848a0ff404e476b871e09123b4c13904891d9e12d82448ecb00641224763848a178c0004761848a055c000475f848a0a14000475d848a011c000475b848a11ac0004759848a084c00047578622047a3aac5cf023d1d4e139811e8ea31a1c08f474f823e1b3c1bd474d823e12b41bd474b823e0b7c1bd4749823e07fc1bd4747823e154c1bd4745823e158c1714743823e0d1c1714741823e03c4171473f823e17f4171473d855606ba39dc06b035d1ce621881ae8e6f07440d747358a5606ba399c2e3077a142a398c2e30306142a397c6b5035d1cb607a81ae8e57180c0d7472987c606ba393c17b035d1c9626d81ae8e470aa40d747218c9e06ba38fc42f035d1c760e781ae8e3714a40d74719835e016420b4717835e18f420b4715835e0dfc20b4713835e025c20b4711858a06ba387c19b0b411c3616985a08e171a542d04709842a1682383c5a100d20272382c5a10ca20272381c5a104c60272380c5a10042027237fc5a10446027237ec5a10af6027237dc5a106be027237cc5a10776000237bc0e7035d1bd61e981ae8de713340d746f1853606ba377c06700011bb632680008dd711f400046e9843e0002373c57700011b9600085c704891b8e00083a304891b86000855504891b7e00085ef04891b7600083c704891b6e000829504891b66000805704891b5e000863b0489) (ReplayFast.packedGroup 6 0x5624eac7b1117216424e9c8c3049124b620d892c93a31cc44a2823508aa0b641b88207130a20324e7c8c30da126862dc89a109b127361b6812693970d0428849c9904e0dc24b7c96f0371271e1f3852d02d126064c085d492170d44485840c938b16a428b8378938701ec15e87f1087524b64518485125927060f08048934b1f8427581e50baa15d425b82b9134926fe18484eb0aea0ae2402c35b030e077413681e493570bf44d583de932f230c4cb493b870e24ea49cc119127124de2f5893692eb25d400e47f58fea100a40bc185102d25164a2880492ef25dc0cf497392e610a24dec945069126ee0f2853b04da13ea471c73111c520464a28731102126e633686b903c926de0dc89b58756132a4aac14d07a226b426583ab037224240b8882d060a255427149b3913e1f6c45385cb1222077c4d8c23f074d26be18e8002935b24dc2f580950c66029c2d447519196122c3a88142935707942ea89a984da26024d3c7df057a07942ea83ef096e269618489a38d7219b24aac9550d4925be145896e934312dc2ea499f8df6115433b828b040e0f9c3c68301081e16a424388d509da0c1406284e307a21a9428b895392a60cc24aac33112aa16a24cec57f057d266e1a7852c932f1cfc3a180049183023c06982468eff23043bf49858e961f7c3f082bd09d626142ea48038a9618b439888030e96265c1b88677040e1f7c3f082bd09d617542ba84b7133313a433685c50b11200e09e84d902ee02cc40149978fee0c2424a82c90e6220341d785d48fef0d6c15c83ef0aea1fda4cac199087924b643b892c91bb23740f2499389f614ea4c8c189090e0c041a7815501c1263e0ec8492929f253c0f2498d893e11524c5c34f0601262629b84c292c3121c4b04915922a205a4c3c1990ce5261646b83af07de0b241848494930712dc26c498185920eba489c9130c6525fe44f85ca922b206448a8238903321d440c493f8fea100c49f497d83b203544bdc05107d525e606a897180a21842462c8c50179250e33b869a92c71ee43da87b30ec61d8421f8361072e01b4237837112c6250c10381f90cee163c34d803709be06042e080e10afe256c15f814700ba19c42f6897092c70dc422a828b07ce0c0424387b90f6a1ecc03f895f031215fc0a3805d0b8219c426f81f50d36056c2a585ed12c525de3618975839625ce0798945928a1fd40c9497183ea056a4afc07f0afe257c2e0496f87ce0314180896d890e13b24b5c2c3045a07644abc95707d525a6243828b12cf0f9c18049659052258e2c7803692c3062402e47f384da1fcc03d495f87ce182c18080e1090e256c0c481b700b925761b6846c92b71a143ff845c92b3141c2a8495780a216a406a89558a2e254e1bc82dc92a30b7406a8050929f1f7c15e88138baa1fc440983ae8eff1dfc3dc87bf02492536059862c929718cc4a4c4e3012a0f0c35249478a4e0dc24a2c0cb0ba9250e37d878d1283103c49985a8925b017c34b892d099124fe1d785d4925724ec1c385a8927b1fd420187310a9618b449e854b0c5a04f43fa84030e6205dc49585d4927b17540a4892b0f861364059827492570ebc25b880d09f60dc424a86770612081c3ef87e1125524ee20989398cfe059449bc4750566205a49ac69f0bcd24ce46a830509c61a941e180950c66029c265814d07560f441768517047a0de428382dd0aa20354148805101fa0fac32f81d9005e124c161866901920eb43fd85f9100e19ec3468171121206e2498c0e100ba182c15f85c10afd24be1b68120925b14dc0fa492b857a13ac46b83ee925316a409485170b31247e48f86d70bce0bd440f830509c61a941e180950c66029c2d449278e9a0a5a492c715038d248e43b87c5046e12840f986710a8e0e94436876d0ee21ea2490c72f107219bc0ac491f8fde16d4057881f060a138c35283c3012a18cc05385a8923b239433d491b89c616a435280a7078618cc04a49198eb20cb248bc3ad09e6068a48ac1850d4a0f0c04a86331227029c2d448ef91de1b52488c8c3036e178443880dc921f091c4838116921b18ac27b490b849e034c2f44819912e1672403c6e1100e20623fdc22d08ca09ec1d6866909e6124c3fd49098eba1d8440049078c5604ba482c7750fb60bc40fe854091fb23f42a04903847e1b52480c13b0b6e19c4261835091ff18ac12748fd8cd614dc36648fb86da0e1247cc72d0a7523de0fa88f58a6e051a479c4c30bd219c431585b7049e04ec440840c91e3114c477c23f002523b612a831d001523ae01d84cb04ee06e43ae87611002044c0b8882d060a138c35283c3012a18cc05385a8904b1bec37e840f0cf6124c41248e98cd20eb2473c81b06ca0c1408948e58d1a05c240bc1130b86042c40b48e38f8a1f1c13a81490c0202ca470c2bd03ca1fc40ee826c91bf235c27548118f8a1f1c40848dd830e077413682c9075e175246dc30907de0af246cc14d00fe15fc2e084df0d3619dc1b883df104e0bf411a82d905160f9c180848709da03140dc48d78d5211ea3f8c7f102011fce3f9807291ab161440b481b810a206a469c0710cb9234621c81d4919f0e740a248cd84d200aa465c6b3091923261b18106918f18841fd48c5831613c2461c2c1010523063338440917f079c29f48bd8d16118a45dc34301d122e62fb83d4916f)) (q (ReplayFast.packedGroup 6 0xae43dc87b311ae15d41f784b3057a217c493885190a221a407088730675280e0a683d113be0c2444e87810e0a24243b187610e8e0af42d483ef06b618e4089896b1266032420789ef0842280c22b877310de04ea501c5210c2600a2500c825099600ec21f8361072e01b42378787040e07e42ea87f103ba20442c7803706e219dc34d84df0b8215fc03f814d07a2060431689df06121f8c1e581f304e20e4444e87810e0a24243dc87b30ec61d84225856506420af407083ef12b621cc1ad88d7118e18e427585a9022625ac49980c9081e27bc21086b10a4204ec3b98456928b230c3dc87b3019e22942ad49ab928a26aa4afc8b310ea22ac4af859691ab107c11e481b9036068a404c8af02fd24563ae81b90756132c48a48e782261e343c3830511ce23544044939814e24e24ffc70502b127f626e88810ca927ee34683d893f322d41eb49f78a961a6a4fac4df0b811fce3f981e493e7227443787770a3604ea4f8c7e10dc606e4089891f09960eac03f857f0b82137c34d8677040d207637f8703103a02dc27186a50786025431980a70b5127be01e834501da201c13d867a921b1ea42a0890d0615209e1ef82fd046a02440b080fb03a600941fc85d70a7a13b40dc8487104e0c041b883e708aa0a2a4f6c0af05ea16d42f386d70fdd237639888dd100b204c46f47f78fee20124b1c3ab02d5275e35284e293530de44a8c95107d5266615e84eb0aea266240ec22d0cd213cc249881c902320444d48826933f1ec445c8590904705341e848258eba247c08947fb8f221e3c3c68787045a1fec41285f90346201c27988230cf5269e02988490ae11fe63f087df0fe3061c3f888d70ff1252e053894a931b0c7412a495f91de1672414c2e1110618d24d1c8b3132321d42ce88f191de20824d6c9ad11e22082483c24f120e20824a9c8c30f721ecc4ad86a1131326240a348f991620a4a4f4c65713d124f62fa85109343061c21d4803820615cc31b492b8f6210340688590935b1ecc3da815a92d3227c17887db0b951bd60f986cb0f91236607e865e93d327a446c8985104e06e41ef82fd046a02440b080fb03a600941fc853d02261bec3c6840f11aa0c1427186a50b521bd438f87290a220d0428b837905ba0cc4363493f847e166a46cc8d9127e1cb429d4837840e25dc0b080fb03a600941fc85d7106e13b4417896890271f7415e881303c9236610388d90dea1c7c39486c70a2217d44d646f593d216e426c895500fe15fc2e084df0d361bd441c872f0e0a24ac3ef880313420f140ac8405057a1fc40ee893d11f124ae495893f0e5a14ea495c20711b20f440f5892b0472205c352871f12a5204640881e4927b13ec13681e50e9624f24a9c5a90a2e254c36349a585ba0cc2475c30511aa103a490c8310d8924ae4f485b909b2044c4aa807f0afe170426f869b03d6112437a88390e5e1c1437d892b0f1a1e3c3c887bb0f7e261420785a907be209c46a82fd03720c1411a84e301221a940b080fb03a6009440183c512420564475807f130a0f7c17e8235012205844d2805d0312121c18083e70516115424f803709fe2642475c8eb00ba187c06283d10a2e0de416e83310e3e1b1a495c9e912aa150c0f584490dea20e449589a3127e1cb429d48eb87be0bf441387ab10ea23ac0d582410962091c0f986710c56151c0a3808f10da20a427f85ed12be00dc4c6828a9053270441449a58afe17044c283df05fa17842a28037093e1154145860b09fe0382401c35b100626943a389a692431bd438283c51241238e011841b0d2d25163988944934701fc2bf85c109be1a6c10386770f5621d445c87b107be0bf411a849f05b200dc14583e70c160c04243818900ba268c2dc86010f5621d43978705078a056427f80e113ce15ac0a481990206000c0d549a386b6200c4d1830905720fbc2ba88eb03561b5416886c5081a0a9c1a587f8921722e43d8834b05e2242a475c103105124ae4f4892b12aa01fc2bf85c109be1a6c40188050b72136439685d5096e13ec29d492b8dea1c141e2892093d3255403f857f0b82137c34d83710cee081c4c289e89383040c4e049858baa0ebc4c282c893d311244aa837108aa0a2c1f38301090e062402e89e90a8a232c03f857f0b82137c34d8677040e1eec089892b053223ac2a5862d0dea20e4397870511c625541b8807f0afe170426f869b0226267c38f86c691c706e43e388e31056275c3a3896293af255403f857f0b82137c34d83710cee081c2ea84b703ca1f7c15e87f103ba09b427d872d0a7527a61b8895500fe15fc2e084df0d3619dc103854b0b1e18b437a88390e5e1c1401b89e912aa01fc2bf85c109be1a6c1b88113133e1c7c36349e983721f1c471882b13d21d1c04589d71349258e4d283c502b206544b149e992aa01fc2bf85c109be1a6c33b8207134e27a41ad48038e92200a4bcc2dd12f208e24f5c25f010126163f0898493d30f1437a87051241279e43885e1086526164c287470e9213ac0f288d7129f09b40c381dc930b26144a749a38b7213642ea81e5134612da4aac11312aa1c7c36349e590d21b42415c82b027927861ad89e093c70c2415c89e187de15d43fc49df8baa1f1c09e849505920ebc47181e50d72052433689dd896e05da4edc4df01692036406837093b316e41b849d7878a) (ReplayFast.packedGroup 6 0x29b629b819d0f2529ae29b845110d929a629b82e690bf037c42f4a678966217a426c201109927fe1e289fe94cb036c3f14a6384061f8a530c3390fc5297e03e80c294bb16ac3e44a5b8b921ea252cc40b10d9295e09e862c94ab15fc03f4a538b5e0de2528c2c30191293e28381fa902f1a9440b49e5868a2792526c5f913cb0a843f749ad917a26b2485c8cb1215254e465895291c722f4471480b90ca202a496c8bd0e661f6449649e7915e279a461c8c313c9292e46180049493232c10c4a4791560dda522c8ab0821290e455859694831c1c2b348b5916a1762468c8d106a928fe461833a947b227409d4a3b91a2142251cc8c30ab528de46180dc946b230c1024a33919611ca518c8cb0add28be45782ac945b232c1a84a2b91961a82514c8bd050d289e45e8696944b22f40ad4a23917a0122510c8af08651b8e37182f2943f23443534a1d916a05ba50dc8b501d52866468809a942f231c2044a1591961ac2509c8cb02852846465839a941f230c0914a0d91a2086a505c8d108f128264698280940f234c0214a0391a6177a499c8d309712506465848a91af232c01448358e66164a3cbc87700bd26a645e84bc92fb22ac08b49bb8f6226ea4ffc72f13fd275644989d4925722e44954819916620624adc8c312b520a64688828924f22bc4fe485f90be249a4d3c8d1134d2046408828e8ff71ec444989ba921b227c3b087b70f661f6c48281fd0eea0bc40c7890d07021c4c20c837c932b038430585c092d31d343db87b3120a25a44ca82c69017230c31882ff0da125164388944936b22d418c494b9296132c2d4814d07560f444da880b0a2e05c406483790ff60b744be8112901716a44058517135214c2502c23f09dd280619e85c1097e137a4b5c7830f0a20844d684a9123321b412f8546926b12a4366825f0a6e168c1d287a90ee21c4c1be46dd8ee20df24f6c42703860bd44f686dd0db224d24f6c91913d923662838551052223624f7c02503a61fe607d89ab82c225de4bb8091046a26ac0ee87f9040d24ee49d85a890a308d416c494b8b52252c47349e188de01b4372c397105b0d8421f8814904f039441bc837130a209a40ac113102a0a640988633012a0f0c35284e3060a20b40b889b50b5224ec13b8298902b00ec26582771029247e48f84cb07561d8c0dc491f82261d6c48f4815904a06e23fbc4950fee0c224dac9090371239647289b5102923963b081b8902b044c3ac891e8fdf20543f749d18e92274240ec795103a0eb23cac79511ca1b9436c882a8f2b1b84408867a90571a7c4004811902220ac04e8605048920ae41585a10afa0272415c0010c360912408c811105600041fa824490571684113809c9023027407b824493e723440d44807921205c43b1876108ca1a342fc88070cf5277e4ef87870fc60f2c0f983910e0a27ca40fc75d13da207c18281128fe3233432949df904a132c01d843f06c20e5c036846f0f0e081c0fc862d13be0c242ea87f103ba20441b886770d36137c2e0857f00fe05342fa87c7105612dc3ca87870baa2094265803b087e0d841cb806d08de081c0fc862d13be0c243f881dd10220dc433b869b09be17042bf807f029a27841e889090ec61d8442889ef019225ac0894851913a1e1c3f183cb03e608dc2ea87c7104a132c01d843f06c20e5c036846f040e07e4316882b096e277c18487f103ba20441b886770d36137c2e0857f00fe163c01b8851140228143cb81810f021d8c3b08639096620d415e83ef11ae13ac3a581e504da13ec29d81131282232421089330a42280c3d78456926723241f680288f2b14443ca8825029a17d428885d50f8e20ac25b874b03ca09b427d872b0a751e5627588d707de0af43a481e504da13ec395853a93c3278415c483591921d2442f81e504da13ec29d8737124e21a432380e09407280c44989ba94071084412807f029a17d4265803b057e14440e2826700521ca44638607117e115c4d6805c937722e42064a058fe207745024a01904a132c01d843f06c20e5c036846f0f0e081c0fc85d50fe20774408858f006e18b44ef83090f8e20ac25b8a01140b28143a5835d1375281627588d707de0af43a482611375280641284cb007610fc1b0839700da11bc3c3820703f217543f881dd1022163c01b83710cee1a6c26f85c10afe01fc0c0862d13be0c243e3882b096e1f8c1e581f304e20e445008a05140613aa502c8d7140a0fbc15e87490e6e26ea428c8d310a22324500485191a62094265803b087e0d841cb806d08de1e1c10381f90baa1fc40ee862d13be0c2415c87c70f8a20ac25b8851106a1e543c387e3079607cc06688d30972177c44a8825099600ec21f8361072e01b4237820703f217543f881dd1022163c01b83710cee1a6c26f85c10afe01fc31689df06121f1c41584b70c121e043b187610e8e1d2c15e81e50b520fbc136835b09f618e429d81131266103c21083ed073600a446380770865214627588d70aea0fbc25982bd0e92217c0f2826d059213ec1d7853b0e6e249c4338275016618040a4483591a62094265803b087e0d841cb806d08de1e1c10381f90baa1fc40ee88110b1e00dc1b886770d36137c2e0857f00fe060431689df06120ae43f183cb03e609c41c887b90f66280c27588d70aea0fbc25982bd10be1cf44288834940b))) (q (q (ReplayFast.packedGroup 6 0x2c5c58e4ab792a22a8c5288ab716391c56153834b13bd2ade40f871f13ad2bae44889ba938f0d741308804905b20b44e38aea90971a04592884b108e2adc38a8757160e20125a8c35d04c22c8a5a7cb33168920b64a1882c969328544a0842116912d3641d84ff13fd2cb619089ce906f1e1c5a24825904a20dc49e814d14aa27d44a1878716592cf659e8b4313892d2e59d86b714a224ec5518787168a2542460c8c113512d2646f844b10252d1e3c68b45928627145a1c9f507a229540a646e591920e344ff883b0dc92c7e52889c5163d2d06464838d13fe20ec4ca482395ca2c8459e89f510452cfe38187010ec61d740a981eb14992cf64c289429677235446c4b39876211240b14b3786ba09842de875e966b1fdc4c089c513920f440a68a5513ea250c3ef87e113c521a64348a6696671f843ef8b31929e1d1e3a388e0965f201c59588e8965b2cb43c68942965b201c47489c512a22cae4c786fb15e92ca64e189a10e8f1d1c46f4b278df62a7a592c6f70cde27fa591c8df11b52c863e387c5163523de47b8a2491bb27243e387c5072a088446e89bd128d2c7e4a88aa2963b1d8c484875d13cb27b436d86df0dc227924b9c731137a25ca58dc731137a251a58cc7c715c52c5e39687f49047295441189c4962b250c3724ae593ee1f1c3e28ae496270f844ef49cb93ee1f1c54e89ca95072a0c389838108321b7251fc7b90f66229c51f4b11958a1b345214b0f94ae1f1c4ee4b0d92ce167c52a8961138e030408a89251586012c43388dc8f2f1f6402d879696171e2c3c48a6a96131f0c4a34b0788960e545334b0593021f6c4704b038f0a1e0c43647eb8f8626f2524c83713891fb63f687eb14912c063c68a7e9483111452048fd8af204fc40248ab912e1eb40fe87751212264441085730ece1b340098a73120622ac3e68aa8915722ac3e087bb0fb21dd40fe88fd0b2d2bfe4ce89f508aa250c145894b15fb259c4b04afb901220c455c4af9931e206a498caa111d61e0440d4815902a003c1ba893095ef1ddc5624a5391d2294c4a88af50f02263a57acaa3122d2bce44c8aaa95e323ac55086fb10352bbe52886b7153e1bec49d4aed8db61b7c4f0c69f154d27de4fb89e113ea2bae52a894a95d3174c5614ae790d62b0a4f1c35b13c52b963988a9d12992b8e4de8a9a95c3244c4a44adf90de288256ec80714e52b6e4a8896d15b51d7e4d089c30fba237a479c8f3131d27ee4fd875f08ae1194076475f8eb61d7c4004adb87a2271256cc7d912692b5e254801314f220c447c855f10112b56181833f12ff290c4198808934721bc3d687771032268c258883587b62b124e0c891155d23ce5518781122d2406382889d120122e645c87b111e526463d688b313212936027832d0bce19ec13d8a4c93cb013c19685e708ae00f44f249a38f5a225c4d148bd917a2702421c84309aa003441a474d8e9a034c331897e95a70c7428686dc95a30e043128088947b1c141c081c914792b3e12f85a30db92b3642183cd094620d2565c74d0a6e0c344bf4ac98a6e13f40444ac78a6e027c36e4ac58e0a14dc2db8a3c9587210c08e883495831d340ef897e957f1d3403a897e957b0b9436e4abb8e0a149451e4ab98e0a02c451e49fd8e0a0bec51e48af915e0cfc4fe490f8f5a22cc44c877510ea22ac19985bf121e06aa401c8751166200a4d9c74d084a26ca55bc85d1172130255ac8b90f620dca559c8b90f6218ba558c8b705191dbe45c87b1022122a6454876f0c1d2abe43a88b30b392ab643a88b30c6d2aae459887503552aa6459887503552a9e027832d0bce119452647ef8d3e179c32487ee8f2f1ccc18e83cf0f2d205e399853709921e5a4b8c73301c61e5a413c5a90252209c20f84aa927316a449c812891ab16a441388d4949f1b1c11c8a4f12e126963638239134a205a4bdc6c7149e25ea4ebc6c7134a275a49bc6c7012a24da4acc23912b20a441a94aa58472205c04a83c2931f044c4c7840e91d723ac08948d991b2044a551c11303b208b2550c113060a0d9249dc1a307fe03224a7c94f03c925ce13a80370a4e163a428c275040e25cc42849db84ea00dc4b9849e928f251c13a494d929a09d24bac207006e25d416c49ab840e0bf442849439286081a4f0c9e103f2081a4cdc0e102d226ac4cd46e58dca0604070498b81c226ac4c547f98ff210d40b4482d82d2276c41649ef837201744f7861f0189258e0dc851112c624ea4b6c1b912da031254fc02f081d26864d0807a92ef25dc1dc833c933b01744ce881493bb17544ee81488feb175429d87f5075d260e4c185d4953b18040a449bd937a052254dc03705fa127a4e5c0370b72163a41bc83713951f8e06985590fc51f2606983830f911ea6069830b0f512a66069844c952f034c3694a95863a04b43e44a93863a02ec3d4486d863a14144364a91863a0f92547c31d058d2a3611f82530f91222611f806111112a2e11f808d10d92a2611f817c950f196c0ba4a858cb6035a541c3810a6a1ea23c9c38106de1e4a540c381021e21b253fc25f07961f8a53ec25f062e030a520c25f04222902371c25f0a3a1b8a53dc25f065529e612f833494ef097c35149ed8cf6115c13d80ec93f719ec22b89fb13d929d629b85f10fc529ce29b80110f9129c629b8643111129be29b83a50f51) (ReplayFast.packedGroup 6 0x2bfc2a2877513592c4e5a587b7117e2c4a5a2c78716892c4e3b9893b0f5e21bc449890710421c5458986cd025e2b1447f8a991509241e3d789070ff51ede4fb8b0f1372201c47487b7166a2544597898f102625ac4098b4b13ee2c3c4dc87b7166a2544597880711d2263c19987f713ee2c3c4c9886f16961dcc5aa8aff10d212841ed8ac492d7232c5a5877312761ebc5aa875d10de224c4b587f713ee2c3c4c98b4b0ee624ec3d7886900162634410496b95fe25ac410844f0d9a04bc56288ff15321fec542c92b0fce280a434c93b11260d6c5a587af13ee2c3c4dc87fb1256234c58989bf134210844348665085610dc5428a870e0b269c3a98924902727dc58789b90f6e2cd44a88b2f0fee26044e5881303fa2d2a409c93b1302272c38a8b4b0ee61ebc3fd800b131a20823dbcb5513ee2c3c3db8b2f12a22d3c4c9872111aa25ea3dbc7b700162d2c3b9881312761ebc4c688208f6f204c49d8b4b0f5e1dcc3db481396aa204c5a587730e0a24ec3d783db08ee0ccc4168aff0eae254451f84a110de2b1251fc7870c7224ec5aa880711d2263c0df886f11261fec51e892b11a60c3c51f475793ee2c3c5a7872113251ede49d87fb12761edc3d9886f112624ac4ef87e50fce1d5c2a04a3f93be285451f89048e0b27dc5878b550e0a2cbc46a8951169e25ec39089928e0b2d544098705001612844c68b4b0ee624ec3d7886f158a0f6c410470596961dcc382893b0f5e1d844c089cb03fa1c5428d8ab3137622e43f6888312d2277a3b0c93b16961ebc3fd8b0713961c843fa4b2794a22c9c5518b4712a120b622a828b105924161c98b1490d310ac30c8a14969721a45a54a65854e0d2c4f1486996aa2d1c40f895110d2275a58fcb1f0ff52d2e4fb8b0f16aa2c9c58e8b4b165e25445a7872d13252d2e5aa8b27163a1c7c5aa8812964f2cec5288b2716952a3e3c68b44936307f43c687b90f6e1ecc4ad89530b9a26c418d8a8f120a29924c4c78d16aa2d144eb881e91df23bc55748d792ba0c3a434caa314a221a2372c7bb12861b9249dcb55104a24ec572872b0fe924ee5aa88250e5624ea3dac7b50f6617b42a28a24927727dc587893b1325204e40f883713ad24ee5aa882516aa2d3c40f871d13ad26ce28d877712012d564e4898116422d544d987470fe6234c49d87f70b3e18e44a787c70f8a1fd439c83ed14ce204c46f89bd128e174c4318ae9124a148c3aa88d68e8f253c21683e10e8d2c4e2168b12936727244d987210fe92d5649d89c916aa0fb43fa4b5596aa23544bd8b21139226045aa89890fe61d8440f8751029a0f444e289d69313262446e87af0ec22d5446a88951376128447a897b139226043fb8985105e0a2c403881f15ea2d344a2899514aa05341e889c513ad23765aa88d512f61d845aa893b164227244c0894f0fee201c40f8af513ae292446e884a8ec31d8446a8b5512f51d864c48b5513661ebc3c0893b139226043fb8639130a20bc1458b21129e201c474881f131e1d844c48b5513661ebc49d89c913021fdc31c8985105e0a2c590894f100a22045a447618fe61fd44e38b490ec205341e889c513ad26ce4e4881f0fea1cac52489d693132d544e488d50fea25ec5518a51131128fe2128a3e8ea327244c08b210fee24ec53388e114aa2614417828b12ce18e44a7880715ea19bc5a68751132a10ac4d98960909718e4337884b11ad22063b988c7085616ec4408995133a0ccc4d6476194aa1dcc4b388c70ec226541c987e3066625825abc83115bd22063bb87b90f66191c440830f12b52016355861910091d463a8894111be1aac4094b5593921c843fa474d91422b2a3b0c8730c8e1d843c9ca3d061d1f8e3b9875d072625ac4b04b1f91fe2aea5a0c29f13bd299e225873d0d56299a3b0c7b90f6621cc4528a38927727244c08b21103e2c6449d8b070fea1d843958a4913ad2d4e5a9894e94cf2184533476193921c843fa493b92762c644e48985105e0a2c4c087f7103e1fd43b08b41169a2c7c3f189c913021fdc59084bb0fe61e4c47088a712d11f8e4ca8a55029a0f444e289d6963f27243fa8b1f139226043fb893b169a1d8458c8985105e0a2c0aa89948f271ce42028b1790c22c5a5a0c9c90e421fd23b0c81f0ec2272439087f48ec31d8452a814d07a227144eb4b1f94aa05341e88b1f13131cb458e4761939226043fb893b169a1bdc3828b19130a20bc14587630f721d843d98989168226542fd895b061e02fc47a8793098628cc18d87e3114e1d324c4c9810fee2d3437b8985105e0a2c3dc87b3168226244ca4b53839a05e43a34989945a26244ad4b4d8dee2d32434c71f163924ee49d89c9100e2bd446a87f50e4225ea58bc48314cd23f631888c2927724ec3b98b190f6e1ecc43781fd0a362b1451e86cd031e15043d18820956f15144d6493b96761adc49d8b19156e272447e87f50e2a1cac52448fd93922c6455b88fd162e1fd43bb8b21139226044c2882f051627141e8814d14aa21a44378ac509422d4c46a87fb0f561c9c4ac4b538e56292249dc93b163a272439687f4960f2c1c4a74881939a28f444089ba960f0a9c1a5874690d31fdc46481c1015a23844ca873d10d123f658c8ab711a627245908981129e21bc3fa88fd14921ddc28d8ac509421c5c3fd4757951e27f258bcaa314a2)) (q (ReplayFast.packedGroup 6 0xa2c4b3896d07a227144eb4a8795ae29544fa8a87106922ae41689f514aa239448f888112372bb44154b5b8eb62d9437d88eb08aa0a2c4b3896d07a22d6c56b89c514aa27d4543894315da1eec3de8775123622ac0fe890712f20b2c57f491b96b61154145896712da2d9437d88eb1292244c56b8a5513ea250c1e889c5123622e457f8b67059625e25b3c7af0f622d9a48dc71d127923b6476899e96cb2d9452a89f512361154145896712da0f444a188e7138a275a48dcb6514aa27d422a828b12ce25b41e88a87106a1d6c5768b5b12861eec3de88e7138a246c3ba81fd115625e448382cb15fd246e5b28a5513ea1154145896712da246c43c8b6514aa27d44a184550516259c4b683d1138a239c5ad8a87106a1ec43d78b6916b62d9452a89f512861154145896712da0f44543883511720b2c57f4b6996ce25e243cc71d1279248643a87ad1241241e2a28a2b07820cbc4c6895d148e1d945ae4b678eea2d9a45cc7750f5e224c3d887df11722a141998989120e221c43c84a9025e23ec56c89eb14f62a6452e8ab100aa280c230853311692d9e5af8b630ece290a55dc7ff157d20d64a1878f0f222c46576880096c722443d888750952004c56c89030dea15cc5574b6596ca26dc5ac4b6596b6239448f888115da20044db8b6516b626dc472891f11022bb44008ae116c61c6c49d4b6595fe2d943d682cb12752d964db8ae10ee62d944378773162220d443f8aba96230f6c5884b6596c22b8443786cd158a227401f82cb127621d449a483590de1dcc3b28809106a03e25b1c773113a21d43d68897157625a44c4803f12692d863ba882096bf224443a87af1382264448185fb157a296a5aec545124d2d6e5ad8a5513ea20b45ad8a5513ea1154145896712da0f444a188e7138a275c4fa84550516259c4b683d1150e1b6438f89fa96b726dc5ac88e5123e2204576882b0db21c7c4fd4793935e200c555802315292a3600586c5135e200c5558023151924463bb886f0c8e1e4c4884b59922624da3f1c5450ead22064db89b0969326dc4d84abd8e262af2402c86f0f5e25144254ab3911a2aca425c893125525163bb800b0942263456288dd87b620823a8c8c7089e273c4328b2892d321bc4fe8ac5131a03e45238ad38eca202248ac9150ed6202255dc77710de0f6c2fd89fd15a62aea490c777113a0a7c4908ad313f91fb632380cf157122e64498a85131212a40098a7b10622ac4559c4611011241624a8980929b22445554abb913a21bc3bb8aba93bb0bc43a649b390de26ca52bc173038a2be24ccc7490e96266452b873113ba260c4a64a3f8efe28d23abc7770a362ae25abc8ff12552ae64378b57157120b622a828b12ce250c3c7879110562bb4543896d07a12bb657686e112392a1e4748a870df627144a189510f1a263a543c9430f0e255c57a48bd8f0a1e0c5768800929b1f0c4a648e391c622f456e486990e62652479c8f311d1246e4a1891b11cd23be3ba833311de25f24b5c7f71301204e448895e90e71ddc4398647158926b64d68a42966b1dd40fe8820950b1dd44c489ad931a224c3b0c00b133d2626199882095af1bec4db8ad692431ddc14f87db15771ea455d4ac9908a2b22480c7770a3617b44804ae195c21bda4d8c8e915c22a8256bc91b11d524ee4898aa4967f1a7c526471590e205545104a33946207a451949d58fee06b44cb89cf10ca1fca426c73f0e8a213237bcaa110352bb6576891c967b22bc4198a42969726dc40e89fb11d2244c4a48aa093f72bb44fd47b990e21ee24b9c9f70f8e1f144b94b3b8f6e2cec40388e916962c9c58e8b3d16962c9c58e89f7161e201c47486f716962c9c58e89f7161e27545938b1d0f6e0bdc412881f106e1ddc28d8715112621bc56284a113761eac59f897893ab2cbc4a88823169e1cb44c946f7931e25444118b4f0e5a264a59ecb3d0f6e14844e5872d0fe92cf654f898f12a22cf44e584d3122e2d144a84b4b9696272439687f49203232c2a2886f12012d2e4e488d5163a294455187f50e4225ea372c9030d8a26ea46bc5390f671cec56147b98f721ecc0aa8a2111ae256a5aac1ed13fd1ede3db8823103e2b943fa872113ad1ede3db8b55151e1b9440f872113ad1b964fb8b0f16aa1b945a789928dcb27dc58786e516961dd437b88070f6e1e044a88af513aa24ec3d7881f164a20fc4498ad712f2207c38d89d68dcb1fdc4c94ad78f8e1d7456b46f793ee2c3c5aa86f7169e264a549ca9315a71c4c56946f793ee2c3c37b87f713251bde3db878d16aa201c3c0895115ea2d3458a86f716961fd44e586e502aa26c256bc99115ae20824eacb5513aa2a3c3db49d5903e275c39089d49627273455f49d596aa27dc587881f13aa2d2c3ba8b1293ab264c5a789d68f331cec5734b1393ee2c3c5aa8b13169e264a589cb130f6e1e044fb8b0f100e207c4a88af50bf6264c3fb8b25107e1e6438d89788f3324ec44987b716961ebc3d88875126a290c3cc879d101224844ea4b1396aa2c4c4c48b4f0f6e1e345aa88070f02254457a8b130fee2d3458a88711276224c3fa876113961b140aa8831144126264c487b6962727dc4c98b0e8f6f2d543db8b13165e254459e89ad13962d3c4fb8b0f07da264a4d6c9f7161e2c4c597895116aa2d3c3db88bf12762d2c3d7899309ca) (ReplayFast.packedGroup 6 0xc541928a9b0f9e243c34f47cf91aa1e443c78a6b100212c457687cf1101247643587350b2a03045614b51961e26144558aab1666264c4e283d112da26e44cc859f07be1f843ef88bf08ee07f419987f9153627bc5a8880d01822494025890711be219c46d486d961e26144558aab1666264c4e283d111ee26e44cc83df0fc21f7c3c8878f10da2474587886d130a22ac5558b33132623dc46389b91332090c2cf83df0fc21f7c3c8878f16a2252c06788f692972ca44a58a8b010e1f043ec83ed14ce251c46d85d30e0a237a48eca9b09760a0c59489ef123a063c540869f1336203248ec999130a0f7c3e087d9128e0454574499b894a2ba24a5cb0f130a22ac5558b331326266434f894b04a22ba24a5c985101a22aa436cb0f130a22ac5558b33132623dc4dc899907be1f843ef88bb00b6251c57480cf1651243e128883d064221ac4e74a2b912e2aa2596c83d001e21942dd8b2c91ef2614455880d161e26144558aab1666264c47b83df1456243c45f81fd08ee2a6c4368b0f0fbe1f844dc8b511332167c4a58a5501822494483886b10ce266c46d804b11bd21b64f783d1138a21b2487ca2b130a22ac4ec8a9d0eea243c473894b0f221e3c48e8b0f130a22ac5558b3313261cd447b899913162b9c5878a2b130a22ac5558b331326239c06089ef07a2271439089d695cf1b24573491d92da25841e889c512a2220436f891d100220ac1658979113215cc4c8486d91ce1c844eb4a2b961e23544c288ab13b22a745558b3313261cd448788f713321e443c783f71456261445589d9153a0ccc48783f710da0f043de8b0f121e261445589d9153a0fdc19981e114460b5449788b90a92023c49980d305f124ce47d869f15562ccc4c9886d03de12bc3ba88f707be1f843ef8a9b1266261445589d9153a2664473830714fa06b44b3898b12ee21ac095883d0c2e0c844e74a7d92da0f444e2872712f124ce41489330f5e25f40eb876714fa233c24e4a2b94d620042588aed110225444e283d112da262c43586c915860c543e7c9590f5a226455448b99132200a436c7910f1e261c43681e11445243e58787e10fbe26144558aab13722ca4599899311ee26643c8878f121e2c3c3f087df130a22ac55589b916522ccc4c9880d0d3e26641288ae8921f2004576888112a227141e8896d131620343648ae891ef2c3c4c288ab155626e459989990fc21f7c47b890f0d3e22e4594899304a22ba245cc89b117223d43df88a50f7621c451a48b981f222e24f9c9f30f9e28623dec7bd0f7607f4515490f961e261445588f7121e2aac4dc87e10fbe1efc3dd87910f1e20044368aed0b9a22044ad8951117627141e889ef10f22ca44528871146921e64cc88630a721eca45cc8711441241e08a87b29407218c46b48f7930a203445547c18f821eec3ba8540921f0ccc3df87bb0f221e3c48781b711ed243e43685cd036e256a555c73110192206474878d0f0e2caa4ccc9f7161e1f843ef89e3133226e2574c73510c62ba256ecb0f0e622ccc3f087df119a0fdc594899310c61cd456148f7915627644c288f703c22a7247bc7bf0f7623dc4ad49fb8f2a27ea56ac8e9149a25245504b67935626041ef4ad795ae26dc5704a8d91ca247c4008aed136e26c2445c821111612a453c88f8954f1eac44888750f022cec3b98821025e23fc495893513bd1b863d58891158a128449549838e6225cc4ed88aa961f27dc58788ab13062762577c78d11b21e1c57748d991aa236236fc6df0db61a7c3708aa69183239448f891a938307844e0810311812b6e37f870315b623ca526c91312da24f2407ca290be6288a50dc52f1435276e4ed8a9b14a71f0c4de46d9863628ca442c885101120763b9889d13121b34562803f14dd27c63478a6e93cf26bc2b589e6915722ac3f0894313e120b63ba8333148d27c645589f113ea2954472891f105a1c1c40e89f514aa26dc36c8b58903b20ac57689b70d3e207452986fd101e293236cc9f514aa26dc472891f16922bb440086d9105a2a344fd8b670e3a258a5b3c8ab0ada2d9c49d82cb150a2bfa4afc30310ea1eb444b877512be290c56a85730d9a221456c8adc951b27d452a89549277244c552482d93ea29544db8b59105a22ac4fa8a55136e2d2436c893b13f62b5c57088050e3a258a49dc8ab105a112457f89f514aa26dc0f5893b13ea2954472891f16922bb44008a8d0e52258a546c8970f562a3442548ab91561e344408a55128627d2409ca47106622ba471cb5d0bda15144714a998ffe2022440c9b716b222ac4db891311021e2c3c48b4915da200438e871b12c62a9454c87ad10ea1dd4181889110262d6c52185730fb2004c097883112062a2447f8aab13761fc422c88ae95330c0c3d68775066625f40978a9911fe004c481883110ea24d44878891138226ec3b58b5d140524d644f87db126920d643f888715a9222e1f4888a96b71dd43d88935148522064aa8b4a91c715ac07c898711c520b641689f514aa239448f882b11022bb2476c5fb01de29ba542c7af1509222e3d7888b11da2082543c87301f2244444189e6957b1ab430e8a7296c721d419987750f621ebc5b1897d0ed21d9c4e08241125e240c16a8abd14b61f6423386f516cb040c4d448ab91561154145896712da0f445b28a8716b62d9437d88eb08aa)))) (q (q (q (ReplayFast.packedGroup 6 0x208e52783df11c226024accb570dee27144bc4b578df627144bc88ea93b32764455c8ab13a327445ab89590fea208c4e48951139620945af8b2f10de201449089de91fb0b3447e49cb904625445ab87f5139627443ba89590f5a1f1c3e28985112e27dc4788b3514622adc2548013165e2a243f88013106223ec0f88a3302f22a7a4e5c9d116ae07f43fa88231392272c4a88985104a2d7c597886f07b622fa4e8cb5712b221d43e3882312a2274438c8897169e20943d887ab128603bc2fd8a831526002c575892b14c60d2c3fa89f69287208c4a88b4f128627d438c88251546294458e89d10f1a2d5c59987f513262b944e58b0716722a9a5a7cb570fea2722411c82316ae1fd44c989c9169d2d5e4ac8b571642208c4a889730e3220943d589d113062cec57289050e961d2454887b710462544403878115ea1c2c38489590f56225c572896b035a2c84178834b0f722bac58a89cd132e18c436c8afe9523236c46f884b054e002c36288ff139a26bc54888310bd21b64485497396ae208c4a88b2112e62d5c572896b035a208c4a88b210f6e201c3708aff16861e0457a87090e1607f45a0874b0e922b94482895910ea1eb448688db11be0c6c1c6815512a52d0658a8631132d25ce4b98985104a2d7c597886f117e20145a04b4396ae208c4a88a31165d1b8604c89590f5a1dd455b4b5796ae27243708b43165e25444a189f514aa05341e889c496872d5c5a189cb12b229e425489170f5a1dd40fe8820922f2d5c4e486e1122e2ccc5938b1d1686272c53c85490f6a2ce457f4acf8e262b3a53cc71714f22d5c5a189cb0eba2d5c4e48b270e5a2c723aec959112e1f1c3ae87c50eea07f455b8b351322004c4c688f91062240c54483c10abe28ac48589270c521fc254fc1cd1601245e40386fd0e021e3448b8a9f168e25425a1cb4316ae2724593872d16392d0e3708b5713922d0c4a88b2f130a20945afc7b112b2225c3d688750eea2d7c2fd876116b52d7e3d8895916be1eb43e3875d11151d86549879d0ec12d0e5ab89c916851b865ab89c90f022cec370829f13be201439588248dc32d5c4e486e110de22fa370c72b104922fe4ac8781167622fc370892113bd28c628d89590f022cec3d688bf10de2b143668b3494670cbc4ac8897146628c418d879b04d617ec5318abb145d242e4ac87c70f8a28ac48587f0917f1e043b98b3a96af2d5c390897a96af2d5c45f8aa314a21ce44c0894f12d620bc145881f0ec61f1c484875d0f8a1cb439089e513ae07f4199847716ce271458c83d1138e053458689bd128d2d5e5518a510e56256443a881f0ec624243ae87170e5a1c844f289d70eea29244488821095204bc49a8b5714fd2a9e40389b114aa26740a6893d12b21eac57589cd154e1b6459748f192b21c643d6877511e22aa2599c807166625445a289c90fea1c844bd4b458e061bfc5a28b4716612d0e4e28943168528c61978a31145a0c6c1788a628e332cec3c087b7100e2a8c57a8a5105462c72485c1f114661e6c49346d9865e224c2f6854512161b624e8cb3b0f021edc4038aa315ea29442698b1c8db31b645314b67928627d452a814d07a22712598ca9f122d2b7639d8adc92b3207c4ac8727103e1c8446a495993261fd457289c912b22d3c38d89d6930b1edc4c288068f7f1efc3988b3116cd25963df8b6693ef25944fb49ab8f7e26ac4e883df0e3226043fb87eb10a204545828867158603043fa4b158f7e2c524bac7bf12e92c3e3df88509327264c5874a9f91b22a7a530c7bf14c1298e3df8a6294ff1efc53f4a758f7e29d2536c7bf14d9293e3df89aa91ab2354527497b91aa25ea4dcc9b9161d250e3df8942905f1efc417478d900e1bf438088f29667201c37f870311e526160b981c511e520de58789930e8e1fca547c7490e961d7a4acc8d5103e25e44ac8a8f106e2cba3ccc6c90f311efe58787bf130a2b94599899311aa1e343df8787165e1c844bd47bf8f7e0f444e2895111022d444fd88e70e3e275a3dfc7bf130a20344f78735115627640818a9c8f7f1cd43df8b0f130a20344f787e10fbe22ac55589b913322ca4227873716a223dc49782d50f222bbc3c786db13da20044ec8a23130a078454e47bf8e2e28aa4ccc737101a2d4447b8985115626640d6896d0f7e262c49782d513de1e44577878f0db627b440089d907be2cb454d85451446078454e4a23901a27bc51482a514451efe25888f5101a27bc3df87bb0bc206dc4ad480d930a22ac4068b0f0fc21f7c4c288ab155626e45018b290e6a2d4439b88f7112e1e44577878f0db627b4400896d13b22a7430e8573155a12c447a8797131621ac5878985133222ac5558b33120e21b44c947978f7e1eec43888a5019e28d2501cb510e6e23dc37589991406261440688aa8ffb1ff43cb4737961e26144558aab16661cb44c9473591aa2c3c5a8898511562aac599873512b222044fd872d13252c5e39b8b1695bb218c0f1825115851cd6587898511562aac5998727132523de57787910f1e1a7c415c9e510552d562698b5496a32c3c4c288ab15562ccc4c9872116a2275c473486d818220325a8c985115620345878985138a0f444b68b5110da262c4558aab1666264c47b88c7137227644cc81ad07be1f843ef873510d62a7448e89ef0d922ba45618add1652) (ReplayFast.packedGroup 6 0x28ec3f48a290faa29d458d87e512e12466471869f122a226c5768a5512de25445518a510e62294c14587f511d22cac57a8aa1123228cc4a48241023621144158b25114a2284451899514c62c6c5aa839f1696260a592c73114a60a2c4b387f514321fa445f8a63149a05e41518b2491c72bb452a896f12a21cc4529828b11c62bd452587d71329238e48a889b0e62294c145896712de238c4a4899d0e62294c1458aed14aa210c3eb8994933b260c4ce8b5b14561eac526871d13ad2c9659289da94971cc43fa81ad0e861cfc00784ff1495267644d8ab70e961d243ff88a11146288446d8b1b042e237c54b839f16970734414492d922a2ab41ac85ed125a2c6a5adc4b1135e12bc50c87e902f229d248ac61d0d5a2c6a3ebc871114a226c510856b01f2085c4d78abd152e2ab451d87fd0fae2c6a421c7310fea06b43a1873f001e0c8452548d18e62294c14589670ad603e44d78abd15521eac38e8a4c91c71cc43fa86f715e2277c47189db164a134c4fd87ad11a1238e4ef833f15da1cc4529828b12ce249c2b580f9135e2af4471884512c211244fd4aed8e621fd4472891f136e26c44608aed10822004421891512c62174426885910a624ec49c80ff08c22d6c4db89b11182239448f8aed100224544b188410e621fd442e884d10a624e442c893b01fe244c4a48a53051606b43a1873f118e07c422780cf13b6205447d89d30dee26544d18b4b13392d6e493856b01f226bc55e8aac969711244fd4915917e26dc4d888c11082210c472891f15da20044898949122a23ac4988b4b0f5e0c0c4dd800b131a290c3d387a516b52d2e4f48b4a917f2adc3a58749085a0f845914915936e244c4a488e5123e26c457688010df61bdc56989b7136223044fd89150f5607ac49d4915936e26c448989490df61bdc43788e5123e2bb440089bb00161b144d788310fde2452569c86f0ee61ebc4dd800b0d8a26344188ad31485210e39887f5109e2254426885d12c5217e39889d916be1f0c4a3476d937a293a48cc78b0f1224623b8c7710eda29ba58ec7f114a6235c4d989bd149d1b5e36b8aa111d22a72415c69f0f161e24415473d86ae0d7449248618fee1c844c949dd8f462772386c9b7122525064a0870d142120d63d789ba8fd328643f48a3a947f29a447a8a3e8de70d6c3fb86f313721f1c41a88db10c21cf458e86ab0896217c42187f48f8f1fdc3e389929197232c57847c7963a1f1c45f8b1d098a1cec3fa48bf917e21243e384e507e61ce458e89a70fea1d4c08a8acd0c9624923e3c4e507e61ce43e38adb0fb62c743fb8825118e10ac17f801f15361fd44c08863022a2b34262864b0e4e249438b872b0ea6287c427888d10ea2a7c2b98ac1155e29943724a9f953e250c52a8a65115522363f8828b12ce2a94446834b14992b063f8828b12ce25b449e8b5895b71fdc3908992911b1fc4145896712da0f4442d8857154a244c49489b7111a295239dc73b15b5250e3f8828b12ce293456a8942901720f440548ab913e1fc414589951402229c2d988ab10e22afc56080f911121df45688039145d2236446828b132a28044558871007203e451748ab914e16cc5654adb90c6045456648bf87e622fa4e8c9d115b52b5e4e88ad6951b274454649db93b622aa56ac9d115a929364e88a4c957b274455e4b4993a22d225b1c9d116c51e4e4e88792969727445a54b0b93a22c2a581c9d1160524664e8891895372a6c455496d93a225b252ec9d114b91bd64e886f494e727445394a9593a22a523e4c9d10f9129664e88a58928f251c45549ef93a227ba535c9d114d526de4e889b692c727444b149439292277c4a14a658fee1bcc53289b894e32b2453848178c7e205a58ec5390fe923463ba8b3c917f22fc4684b5d867e2d724fac9df15e1248e43b892293c71fdc37989b9085a0f844f14a838fee18744c049238942248c3bcc7790efa29c252fc92f14bd2a064e88a8092872a8457888e911792d3e3c5871993ca200245fc8630fe92a7e4e888e5123e2d245884a818f0a1e0c5404a3393a21e2c3c48a8091f720e40b98b2496132c2445547f591561fdc3fa8825128d25be4e88731138a294c4b747f18fee25925abc979154223a45ab88bd0ded2a2637e870111e525be4b783d0956f125437989b8946327445264ae395c622aa58dcb1b115523c659589fa93ef26f4527498596be293a3e2c7890f06255e4ab8b2a8f8f1d2c3a789e313712d5e4bc8b5715421e2c3c488e9162123ce47988bd1036263c4efc78b0f122c42490c9d116be293c145896712d92be634f88f3123622f457c4b2f91d227ea54ec69f123622f457847f58fee1f0c4c0491b8f161e2448d46f391561cc4584c8251612260241ac7dd137e26e24d9cb0f0e621fcc4b24b0f8f862c3a3f7c9fb15da07ac0a987ee938315cc3d589c09197232c4d94ad990ee2b623cfc79f1069235e431811511ad2d563798b54908b225c3d68aa8967f204459f4ad1908a2b42563c713158d2b263be8ac893b327643fa8a9c930327644c08a9c96bf1fd41ef482593020f7a5adc7af16b523be3d688ee92d31dcc4b44b3d86062cf24d6c7af135926263ba898896ab20ec5aa49cb8f5e26ea575c7ab15d527863ca89e0917b1e5445e49c989a627fa595cb2b11d12bde437829f15ed294e5278a53161d)) (q (ReplayFast.packedGroup 6 0x2a744b18a55108e2a3c3fa82430e821cfc5058a0d118e238c3988a530516259c55b86f9149a2524550881b108e2a3c3a087f504861cfc5708a0b141a287c2b4898311a62402471c96105960bfc2248aa5132a225c4714a0b8df2258c3988a530516259c55b8a4d0e2e211c54787f504861d0439f8079044a19945528a0b12c2225c46387930ad62b7a37cc72b10bd2bb639788391099211e42386e915d9211e57688470df22784507873114a60a2c4b3896d07a21b5c4a489290e621fd422d87450e821bb437749e192de25445518a510e62294c145896713c1283e507870d107620fc507896f15da1bfc3988a530516259c4b683d1122a2d5c45f872315c120ee41d88c1111e286441488a31189278659f89d113c1245650788c1111e2bb448a8707113e246437f88bf15c21cac42f4707922a283c57686f912de25445518a510e62294c145896712da0f44422883f0dfe1c1c5078aed0df225bc4a88aa314a21cc4529828b0dfe23cc3818a8d14aa265441e8b3f0dae1c7c4eb470791e627ec3838b2b0f8a1e144f6c9ed100120fe41d88c1111e2bb441f88a50ffa28643f48a3b036a173453081db0efe1f9c51a4a0f95da1ba434f48e38e62294c1458967149a2b544a489fb0dee1dcc3238ab88e1b1cc4529828b12ce25b41e8896f122a217c3938b569077001c4ae88c1111e2bb441f8a208ffb2294460888f14761ff4462c5331635230657680cf0dfe1cc40f889db008a033c4638aed0df225bc4a88aa314a2294c14587f5082a1d043a188c11402265441e88c515f123065768a55136e26c437488c08dff1be44b78951154629443988a5305161bfc41c883b167e265436b8a550e1a252250ecaa111d227d645e89f495c31cc4529828b12ce25b449e8ad5117a2b82377c6ef143924664d7892f12312bb65768a5512de25445518a510e62294c14589670fea10540d687410e861cfc47188c7008a07c422780cf1402276c4b08995141e274c0f6823b0d3e2be454488c58e060bbc59f824d1189238e471886f1136288457688e311a222f434f889b14aa1cc4529828b12ce1fd40d680f9152e27744b0844906ea27ec3b98ab91192265c4344a97842e2a5c07c856b15da238c46888bd0d3e21bc44d8a550e62294c145875713b6210c4ca88a50c8e1ff451f8a3114752346471886f0f061e1444d88d10d3e29ac07c8a20923312bc48c48d191d22a844a488e310de226c4b788d111d22a8447188b310ba22fc576873114a60a2c4b382cb12c22bb452a873114a60a2c48089db10862654452891091a325e451088d113ad238e44d873114a60a2c4b3896d07a225bc4a887f511c625644748b2b15ea2a84397894912f2217438888bf109a2154494855f07d21dbc3628831124d25664ac873111c61e8c42e86f715da2954529828b11b6292c48d48db91b6265242ec96f0e62294c1458967129225e442e8a4c91b72564576889b11b6182407c88f514d225743d1891b1082277c19f88e30e62294c145896712da0f444b787f5114a21c43f2896108921b9c16589fb12f224ec55283030dee24f4397884d10a624a440b86e316361f3451b8a3914c61cc43fa88c90b6627fc0b989da94c71dfc531869d14811b8e3e987d10dc5205e4528217152e03e450c8a3b0fd2076c53a87e7147d1f964528217152e03e44ee8a1914761fa453a87e50fce205c51f8a31860e2c6a4eec48507ee2c6a46dc9df067e249a3d1c9df067e246c3d186c51062249a3d1c8bf067e226c5768a550e62294c1458ab70e961d243b789bb0ada1e8c46f88db124e03e43a689dd084a276c421899492b3238c44d873114a60a2c4b3896d07a22bc44ac894910ba28c445f89cd0eb21d6c53684a1106a1fba4e6c8e30e62294c145896712da0f444ac8af11292273440889fa90bb1c4439887f510ba216442648118fde054c0f58810939b22fc44d8aed0e62294c145896712da0f443d789bb0d8a27345028831127e1f2c38887950dbe25bc4a88aa314a21cc4529828b12ce1fd422d87450e822154426872f11e627e445b870f150a28744b0858705962cfa4fcc8550e621fd422d87450e8227e445689268f9724a448c87cb114221ec3068a628f971b1449f88bf0f6227cc58d87cb124521ee43d88a3098e2c6c3e989b49233286441488a10172298a44fc9af095e12c448a887511362294438889e91c7245443a889b15da29543988a530516238c48c8a9d1466238c48c8a9d13c2245444d8aed12de25443988a530516259c53888e312322a744a4891b122a226c4b789510e62294c14589670fea2d3449689af0ad612bc51087ff16b628644ed88bf14ae2932496c73114a60a2c4b38845145627ec3d582a3149929c657c8a71122a226c5768a550e62294c14589670fea06b43a1873f0642283c4cb83930c2e22ec4b08a01125a24bc4b882d5114628a41898b1a925b1c5c5154a71930629c448a874b0e922adc4b788a11146236c58d88df073e073441484af135e21144fd871f13ad29c65ad884513f629c44a4891511361cc4529828b12ce25b41e8896f0fea116c3a28a2b125a2ab43d58929116229344eb88530012286a538c3b112c128ce4ca88a510e228cc25889af095e227e50c8a3b0fd229d444f87e714e2076c51f4a33922a21144fd871f12de275a4b8c4b1135e24bc25782d51432) (ReplayFast.packedGroup 6 0x1efc565827d0e2e2a4a4c7c717137523c6478898f12821c5c4dd494190de1ddc25086c515ee2b1441888231192146c56f8975118e09844a0473d9546294436d84490e7a1e2c3c489ec962720d434f8b1315462a24528882b0e5a2612415c82b0e7b23c43c2878313d92c4e4c288a18e4225ea41ac9851356219c41a88951142260c4838a529143208c4508b13106a208c4508a4f129e225443389ab09ca1ebc4c1835d0e7a1d544de89bb09421b143a6893f13e52c4e4ba82f11626272a4f9c8c913e6231c50848359366235c529486792ca1d1c58e490790ce241a46ec77511b91d663ad8759112626cc3a3883515a612843cf8a6c94ff27244c249838182294a461c83d059a230a495c92b130629fa3d9c2510f65218608189f6928321844a047f18fe2202a47ec7f111f91cf641b873c94ab280452a47f7962e1fda47dc8fb0fed243e3f8890e965b1fc459647b38f661fda56ecadd0fed1e663cc87f691af235c3fb4ae995d21fda48ec91d0fed241e48387f693731fc44dc4a6794ce1fda389c71301a606c436e4995932a29524dbc961136d230e3f888c2943f299450f49cf8fe2273a50ac8611429284e4308a12942321845084925906e24923ffc56b095e28843ff89f293e32b1c4f84afd8fee26dc54d897513b62acc14588d715f923961fb84850f91295652a89b7936e239438e896291cb23945a4895513f61dd43d788930f3e2b5c437880512891e7e3d7877506061e7c4d68a430ada12a449a8b008e9707f443a87ad112e1d2c4c884a90d9a15cc53787d90de926de4db8b589533220c54c488590fa22124a7c94f10492ace3f988248ebf1fc446189cf10ca1d7a4e4c7f70eda2ba458746f18fee1bc43378839139129d62e98a5295e72bcc2508af714e92bce4498af310de28745598781133e2ac42a68af714e91efe3df8a5295e703e457b8a7495f72874449886f0eee1e0440287af128b25144cf88df16c2290c3b2c3db0eca2bea46fc4a9002629ec4188ab31561275641e89d4929f253c3a888de96c71e143c18a6a94cb090c3fb48378b3e1fda430c6390fed1fc60d687f78fee264c3f8828b12ce25b41e889c510c21c9c4d287f10516259c4b683d1138a218441b89d714c920de3f8828b12ce25b41e889c510c2275c50e4a658fee264c395872d0fe20a2c4b3896d10c2299449e8b5894cb2a8447489fb14ca1fc4145896710c22d645b1883694cb1fc4145896710c2299457987f713261c9c1ad86f90f8e268438b86f315062b02579ca4d126d2a0e5418af3135e002c5754ac190c21fc4145896712da0f444e289a48df31be44498a6510c22b0237cca650fe20a2c4b388610df21fdc4c987270fe20a2c4b3896d07a2271443089a5137e278c005898d0fee264c39687170fe20a2c4b3896d07a227144308b2f0f4e17ec4eb8ab6965f21d43d8800b0fee264c39687170fe20a2c4b3896d07a2271443089d715262a843ba8b2e8df3293449b4ab7954223a441089fa93c71c5c4954a658fee1cac4c946f38fee264c39587f105161fdc41286f3153629944b38a4d10c224da379c6f313c61fdc4c987f10516259c4b688610e5624f45ac46f38fee1bcc08a8b08930722541f089ba8de70d6c37989a0944b1da451249f5954223a44fa889315be249c19f8af0906b224c41a4b3792da0f423a8c7dd11c120de4b089b690bf217c41b49b98ea226e25a9c85f16a51d1e42f8746960f217c58348e190be23824e1c9c31371253e42f894e937f26fc4dc475f8ebe26e24d0c9a113711fce42f87f291fb0e4c47e49b3936626f4527482390be208a4dcc9b910bf217c59b8983156e1be44f387af0ff6002c4c68b348e9707f44104ab78df22adc3a58749054e2c8a4f3cb371306279c48f86f9156e211c547896f12a21cc4529828b12ce27ec38c88e913621a7c55089b712f2216c165884112c22bd444987e293cf1be43d58891166e260c55b874b0e92279c37c87ab0016263459a86c51062002c37c87ab1122247c55b8847151e1cc4529828b12ce1fd40d687430e7e27ec38c89b10d3e1e4c4db871514aa258440a899505fe20f44e949e795d624ac591c34b16451c6638c891f12de25443c2878b11e11c663988a530516259c4b683d1123e27ec3e2896f12a22a8c5288718966f2adc4238b3713ce2c444b7872113492c465888a2b0df21ebc4238ab7166e2a3c3988a530516259c3fa82430e82244c4db8b1b134e2334332884512c2240c009898896231c8449b4a2b923e25bc4fd88e915421c844eb4b1b8df21eac52a8893156e211c547873114a60a2c4b3842b0b76258458d899493cf2adc4238a8f0e621fd412187410e7e216c03c8a1e96372c6c4f38a2a923f1cb442f48e591ca247c5a48b10908321043988aed0fe91be63988a530516259c37c8a4d15aa252454e86e90e62294c1458967156e1be456a8a4d12922a744b18a5512da24f438b8847151e2134427885b10ae2a9449c881b0df623ac4ef833f01fe20644d7856b14962654438880890371cc4529828b12ce25b437c893d156e211c547884d149a2524550881b109e21bc42b893915c2118442d8aa501fe1c5c40c89af0ad6202258dc10300462c6a426c85f0e62294c14589670df22b545268949153a21043fa884d0e5e1cc4529828b12ce2adc37c8a4d12922a8440d8ae115aa))) (q (q (ReplayFast.packedGroup 6 0x20f443285bb0dd6273a578c9d5143a2bc44cf8a1d13aa1ebc449886f0ee6290c3b2882095e31e7c578499f943a27543d78893025e23fc425899f0e5a2bc443788de8e5b27543cf8a1c8f031bec3c0872d16be2a6a396ca1d13aa224c3968ad30f3e2bc23c0c6fb0f022614145478192ce2a8447489fb143a1a7c3c08449136d1e0655088e913f61e0457889d511261bec3f18b5f15351e0650e869f13aa224c3c089e90ded1cb637d89d515f72c1c4c946fb954223a437d89fb0e3e2bec55088e90df627ec50e869f13aa224c3ad87ef0e5a0a2c4b38449136e25b41e889c5134a1eac57987930016212a57dcaa111d21bec4fd8a1d0d3e275437b889313d11bee4ea86fb15f61bda37dc9d5143a1bec3cf88ea8e5b275450e89650e5a1d6453a869f0e46294a396caa111d21cb44fd49d593aa259c1458a4f0e521c845af47298e5227544b3828b113625d4527895f105a1c9c5af482d905a25a44f783d1138a26924afca1d12be268c5784729905a25a44f78aa111d227ec38f8729127a2d6244dc9d512ce0a2c5278aa111d2226c4fd872d16bd226e4ea89670516293c5af8a53143a1a7c527896513ee09445748ab3113607c45a987ff131a07f450e8a470606232a4b4c9d512ce0a2c55088e912d227ec5298a1d12ce0a2c5278b1d11362d7c48e898b019e1dd438b8b3d0fda2bc24b4ca1d08921a7a416c9d5154223a441689fb143a259c14589f703c2294c527896915660fdc22786f112ce0a2c5298a4f13ee25a4559896516a6281a378c6f10dee203c16a895d1441281e227889b07ee28740f0880f130e1ffa4b4ca1d0d3e09444b3828b149e2ba45af482d93aa259c1458a53105a28744b3828b149e1a7c128886f06662d7c5748ab31136113c4b4820d140d20b650e8af1060620b445780130a8a20c44934a2190de226c2278a20948f291c3d08a44924f28744b3828b12ea2bc4527869f067e249c2f0844f13162cb455946f192ea1bc434f472390c61eca4eac9d50e462a844748a1d126e1c8c50e8aa111d21a7c3d689fb166a2a8447487230f5a27ec44b87e3154a2bc259ac449136d24de54d895f15e2268c4fd871f126e1ca452649d58e462a844748a1d0d3e275444b87ad13f62cd43f189e90ded2cd650e869f154223a43d689fb089226da3d6ca1d112e07f43d68775166a264425480130ed62b3c41888850e9527564ea8aa111d21c94391895f15e2268c50e47258e4a27ea477c3330f5a21d447787690ece2abc2588241125e2b1c16a8a6f0fb2119c5b286f491df0ccc3d6897d11de04bc56c85730f91268e3d68777112e21bc4d1876b0ece25fa4afca1d0d3e2a8447487810dee1bc44af89fa93ab1c8c4ea88e1136e2bc43bb8a1d0d3e25d414586eb112e21bc3748a87132a2b8c25889af158a2bdc2b588c915be231c22789b895c7200c57149b993721d3c3af48e1954223a447089fb143a112434f48e195e2238450e49d5954223a450e895f154223a44fd8a1d0d3e1e0437b889713d12a9650e869f0f021bdc44b89e88e4b1cb45af48e1934615cc57147238e4623843928aa5143a1c8c39288e10d3e1bac16589b70bc2113c4638a1d0d3e275456e89b315660a2c54d890f132927562f0844f118e1e0437b8a1d0d3e276c3378a5316120a2c4ea4aa5954a293450e869f0dd6231c3c086f7107223ec4ba828b15fa265427f89cf10d6276a57ec5e1019e2bf2392ca1d0d3e2a844748725136e20cc3ba8a1d0e461c5c59e4833889227ea392ca1d0e461c94457c303115e20cc4164725954223a439289fa93ab27544ca48e18e461e0437b88e1143a1a7c41c8aa111d22d743c086f711c22a844748a1d0d3e1ea455088e9143a1a7c22489fb03e20c0c3ba88128f5326dc3d48325143a0c0c4168013106222ba3d4c9fb113627a25aec72513f60c0c3ba8b5d136e0dd419f8a47002620c449388c702aa1ea427f89950516293c4d989c916bd1ea61ba87a9132a27544e7886b16111ea614589b311ae294a5aeca1d060620b4009883116b9238655088e9143a1a7c2f681fd136e11244fd4a9393261fcc56e8a93128d1c8e55088e90e4627ec392c7290e4a238243bc8770fb21ea2391caf10e4621fc4c48a1d15e21c8c44d877310de1a7c58e828b16c22bdc3f88ac496c31c8c578887f10de1b3438b8b60931326dc4c4886f158e1c5c40e49898d9a1c5c4c44895928e2a4e3e189d896c31dcc44e8b6111ba17ec54989fc8e471c8c578889515e228744378a25143a1a7c39182cb154a1c745264a25936e0ccc2278969144208345124895912a26dc5338b1d0515299e44a8a1d14ce1dcc43787db053e2bdc4b48ab9147a03e41b5832303fa20245048689157e229c50b4a67943a1a7c3f8896903fa1c8453347f19192146c32389950fe220f455989c311fa2a6a44aca1d10de1a7c1998a8712d2232414f820d140e231c44a828b132a20f400788c3139e21944e14895949e26cc41187f716bd281e1998a21144b15ac4c68987144a20b2391c96d0e4523865268aa48e470f444e28b59134a1c8c49e4a6796be264c54d87f314ce2382504ca090fba281a589cb13112a2c72589cb1308922614450886709ca20d44fd88e911e226144508b13106a1cf443389ab12ca260c3d8833f131e002c25086c510622a64404888715961d444838a529597) (ReplayFast.packedGroup 5 0x1eac3ad869f11aa1c8c4d788cd12992bee57d8b5f1535244e4898902925f040c49749138e42244c39087c313b1244e5af89468eb71d6c489890295432a844b683d113f6255c3e28b4e922725b4489871d1279240e4b683d1138a275a497c77510ea0ccc3e984b1048224bc48189f114ee0b5400989a9115225f24b3c96715452b564b38ad49293259c5268948932b26144ca496d92ce25b250ec979143926de4b389b68f2b1e543808b3e93af275c50e48a98ba222a242fc967143a25b41e889c512f12a5654a800a95d7259c50e896d07a22baa4f8c46713e11d6e4b38a1d12da0f44575871b0eb52bae4e289d696131fcc584475b943a259c4b683d10eb62bac42f89c50e42275a575c8910f562bac00584a1135e253455e87f30fa6260246ac00b15d51d6e4b38a1d12da0f444e289788e03259c38047958f2a259e4b38985851628744c2875b0e42235439389848eb726143ad897b0e5629224bdca1d0e42275a3adc75b0f5622444bd89af001626ea4bdc97b13ee22443d58aa894a72c2c25089ba93ef18744fb497b943a25ec4c28a5310c227bc1e889c50e42275a529ca531366218c4c28a750f661a7c57488bb0f32208c3ed87dd13ee22443d5875b0f6221d44bd87f7096209044d7892f12062b1c3b88b0b14d627ac53d800b05aa296c3bd877d0ef22ad407788a71562262c1ac88b5136e1f544d447f793ee22443d587d29047261452989b315d2148c3fb88228eb71d6c3a389649227244c4a447018e0225b41e847018e0227144a847018e021b6c37e8af88f2b27443ca475b943a1d6c4b683d1138a2c4c4eb475b943a26144d98b130e561d6c50e897b124227bc4c28a4f12ca259c53a88d314fe2c1c3b685230d8225d458787f7124a218c4a788cf00961d5438b87270ea61fe45088a1f0ba211fc427885712ee23a441382b511aa0d644308a5f155d23a64eb8a1c8eb729244eb4921943a0f444e289d696271c844c2497b92f62c4c524872b130925ee50e89850e42275a3e9caa90fa62aba551c96d07a227144a88aa295432944550897b138a0f44390892095432544551497b94a225ec55149499292287650e8aa10eb623a44ea86fb15e227ec3f787810f562d7c527871f051626944b38b368f0327544498a1d0d3e1e0455088e915e227ec4f486f710de24c437d88ff13ea202446386890c262854177898514a92cde59b89c4942b27544498a1d0d3e1e0455088e915e227ec4f486f70eee21bc4988521142a284c46988c9163d23fe4ea8893143a1a7c3c08aa111d22bc44fd89e90dee1ddc43786fb01f2085c47f89bb1096217c57b8873158a1efc464828b132a)) (q (ReplayFast.packedGroup 4 0x1ebc46e47858f0a259c52847858f0a1e0c4a48801150227943ca81eb15011e560a9879492932a044a4869f136e2bac543899511261f8c34f89db15d61ddc2278a21157215ac10b83db041a261c4728a2693b7276c56e879915660c5454949db93b62cb458449b7859626da540caeb0f061e14540896d07a228744eb8949113a26dc4ec8721129a2d7c4c988d70fe5275e4e289d6943b25b41e889c514392a065b18a8114b212c442f8ad511221eac38987d310ed2b565758ad51179253644887ab0c3a253412089af001624aa44ecaeb113a22443d588750eee1f6440184b1158e27c453785fb13811f663ec88910f561a7c4de8a95128e09444c08ae90e462bec4dd49818f56260453985bf096225324ecc72113b126063f9898090ef2bac44e87770f5621dc52e47d995d622743bb88750f561f64011894d09622b1c53747838f062baa44ec89d15d51e163c28aeb95d61c6c4894b5f96be2252489c9130e3a240a489c9031226217c4a4875b0f621eac44888d7136e23543ba872111de27643e9892f161612c246ac8d50eb61c8457d87230e3e2a82391c8d7136e1eac3d888750d3e1c8c59688cd132a25340db84b1158e1ccc47689c08e671ccc53948d58eb6235c4db88910f561ec446a8a53153624bc39089d89537235438f8aa091ab) (ReplayFast.packedGroup 0 0xaeb0e3a240a575caeb12922c0c5b18ad50d9a21bc3bb89fd0f0a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002000040040050200010000000440040020040402000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002000040040050200010000000440040020040402000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b24 : plus l z d 24 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [9,34,49,58,66,77,90,102,106,136,153,160,162,174,186,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b24,b29,b33,b38,b45,b51,b53,b68,b76,b80,b81,b87,b93,b102,b117,b120,b121]) rfl
