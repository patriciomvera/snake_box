import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1158785629216065251710269030484)) (leaf 615)) (.fork (.fork (leaf 4440533) (leaf 53975463)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 673482905652448238364382052364)) (leaf 653)) (.fork (leaf 4588017) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 131403384938543)) (leaf 57730333810761)) (.fork (leaf 1183538385630951721292142985310) (leaf 4243789))) (.fork (.fork (.fork (leaf 4587983) (leaf 643)) (leaf 463241732871)) (.fork (leaf 55073325) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4473305)) (leaf 99509627953173)) (.fork (leaf 1119166711812874212685653246020) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4292893) (leaf 1148880900271092483464258256976)) (leaf 96218475782191)) (.fork (leaf 123709622509721) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 67626072694811)) (leaf 4588001)) (.fork (leaf 1079557465668652625655670014100) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 122) (leaf 110512261243017)) (leaf 56351433)) (.fork (leaf 141302345244833) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 127004935774343)) (leaf 58186665)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 140204577906811)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 457335431929)) (leaf 4456953)) (.fork (leaf 130303739076653) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 76424849481731)) (leaf 114912455172233)) (.fork (leaf 48051224604) (leaf 54483429))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4374849)) (leaf 24740957888517)) (.fork (leaf 4276533) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 58384753)) (leaf 98)) (.fork (leaf 1010214688548219814063071363096) (leaf 56711925))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 141304358904033)) (leaf 4440493)) (.fork (leaf 136901614297269) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 454113813233)) (leaf 4473241)) (.fork (leaf 113809185431687) (leaf 4424081))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 54499815)) (leaf 55827081)) (.fork (leaf 69826572574767) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53332555735117)) (leaf 39033266823171)) (.fork (.fork (leaf 53565813) (leaf 56924943)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 53332287348821)) (leaf 52231030431771)) (.fork (leaf 4374813) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 45099130993)) (leaf 4587989)) (.fork (leaf 575) (leaf 4571545))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4465183)) (leaf 4301323)) (.fork (leaf 4587985) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1109252612881106658073752371264)) (leaf 4391267)) (.fork (leaf 53205321) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4440501)) (leaf 871577492225609516479488393296)) (.fork (leaf 11545476112387) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1218209169838954549289179250796)) (leaf 629)) (.fork (leaf 35737416622125) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 49796268086) (leaf 51129505521691)) (leaf 96218744414255)) (.fork (leaf 123710025162959) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 55974555)) (leaf 457066963705)) (.fork (leaf 54663675) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 141303956119769)) (leaf 4571537)) (.fork (leaf 631) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 118209782145159)) (leaf 955748349207967563039883952259)) (.fork (leaf 44) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 58384705)) (leaf 57269049)) (.fork (leaf 70926889525345) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 134702859460661)) (leaf 965653078595662189055595044870)) (.fork (leaf 100617059377319) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4407727) (leaf 69823216607263)) (leaf 4260129)) (.fork (leaf 101716972740661) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 141303419347177)) (leaf 58383297)) (.fork (leaf 693292364427837485998026178580) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 85218258296859)) (leaf 38655893521)) (.fork (leaf 72019286728707) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4440541)) (leaf 35736342732817)) (.fork (.fork (leaf 135805190037703) (leaf 44535120011273)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 673) (leaf 1242968575382764907675556167798)) (leaf 473443525411)) (.fork (leaf 4522497) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 70926621089889)) (leaf 443509318355)) (.fork (leaf 106113677861009) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 476933612333) (leaf 57629541)) (leaf 792339655980340863884071403552)) (.fork (leaf 58384761) (leaf 4374793))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 51132727140421)) (leaf 132507192058031)) (.fork (leaf 42334217707533) (leaf 55777923))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 72018481422339)) (leaf 132506789159081)) (.fork (leaf 931005867408065628105368862776) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 107212249784323)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57105189) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 4292987) (leaf 1228113899115955198962762645616)) (leaf 62128917192781)) (.fork (leaf 52883652708) (leaf 1005271996146404661023355322390))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 70927023743041)) (leaf 127008023044231)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 58384767)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 42817151055) (leaf 123708011454617)) (leaf 95115071070253)) (.fork (leaf 48929945346057) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 48932092846089)) (leaf 53332555767885)) (.fork (leaf 4243795) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 132506252353737)) (leaf 435857973953)) (.fork (leaf 1223161534459014884902752075886) (leaf 48933703852041))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 50064736314)) (leaf 98416693764227)) (.fork (leaf 70927023349823) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 435992208065) (leaf 26940249612297)) (leaf 455590388467)) (.fork (leaf 1030033819615609698666218127392) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 92919001325703)) (leaf 931005867666333555936184696888)) (.fork (leaf 58022805) (leaf 4456873))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 7129)) (leaf 136905641074869)) (.fork (leaf 792339658304644129070137081888) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4374811)) (leaf 54303183)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 55531042086981)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4342041)) (leaf 30238650343447)) (.fork (leaf 120406926319643) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 62127843434573)) (leaf 43432789811215)) (.fork (leaf 4440475) (leaf 133))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 464584073995)) (leaf 4309293)) (.fork (leaf 4473315) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 451026428647)) (leaf 48934106603603)) (.fork (leaf 469013799703) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4260209)) (leaf 53331750412365)) (.fork (leaf 85214097530891) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 72019286745091)) (leaf 822024830477183337389646970892)) (.fork (leaf 56187573) (leaf 4456897))) (.fork (.fork (.fork (leaf 4227337) (leaf 4260113)) (leaf 891386950410734484999266435112)) (.fork (leaf 1228113899115955198964373258352) (leaf 57596769))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 62129856716879)) (leaf 827006209981051255601953816590)) (.fork (leaf 130303739125805) (leaf 4342113))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1109271653573455062323789299776)) (leaf 4358453)) (.fork (leaf 4227405) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 66524279136309)) (leaf 45631544647683)) (.fork (leaf 70926889607261) (leaf 55990941))) (.fork (.fork (.fork (leaf 4342099) (leaf 4473285)) (leaf 4243739)) (.fork (leaf 871577492225609516479488393248) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 109411541508227)) (leaf 57088803)) (.fork (leaf 132506789404841) (leaf 42414448713))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4268551)) (leaf 1267728283084220674327277207680)) (.fork (leaf 30238247673863) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4292891)) (leaf 85214231765019)) (.fork (leaf 25840603750407) (leaf 4276531))) (.fork (.fork (.fork (leaf 4489613) (leaf 871577492225609516479219892256)) (leaf 132507191861423)) (.fork (leaf 4424165) (leaf 58384687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 135805324288227)) (leaf 4571527)) (.fork (.fork (leaf 4587973) (leaf 1030033818471898054197563752480)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4538831)) (leaf 53942691)) (.fork (leaf 22541129293829) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4522495)) (leaf 4260193)) (.fork (leaf 55528894341157) (leaf 470356140827))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53762445)) (leaf 125909315919971)) (.fork (leaf 4497955) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 708149458509379421723259224078)) (leaf 52229017165851)) (.fork (leaf 47834058006599) (leaf 4506087))) (.fork (.fork (.fork (leaf 56679153) (leaf 1049843277800703140339202981928)) (leaf 70926889394241)) (.fork (leaf 18143888236565) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 4374835)) (leaf 4522491)) (.fork (leaf 53008689) (leaf 4440565))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 66528305913909)) (leaf 54335955)) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 7147429601283)) (leaf 141304358985975)) (.fork (.fork (leaf 4374801) (leaf 4555257)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 455724622579) (leaf 649)) (leaf 250)) (.fork (leaf 96210556149775) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 61027123585067)) (leaf 4342049)) (.fork (leaf 990414902064898750246514917392) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 54843921)) (leaf 767577834835439091427274276886)) (.fork (leaf 4342047) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 841863304062557166928214507588)) (leaf 70926889607285)) (.fork (leaf 106115691372719) (leaf 47245819920))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1208304440598833875863278780520)) (leaf 34637770743823)) (.fork (leaf 53959077) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 625)) (leaf 140200686117039)) (.fork (leaf 1143928535577249675705230868558) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 57056031) (leaf 931005867666333557036501762104)) (leaf 85221614641283)) (.fork (leaf 4309265) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 141303956250849)) (leaf 68726792233005)) (.fork (.fork (leaf 4424177) (leaf 4489665)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 475054334761) (leaf 96211495673871)) (leaf 4571547)) (.fork (leaf 4342091) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 123710025179345)) (leaf 127008023060679)) (.fork (leaf 1134023806189555049689116655690) (leaf 4227345))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 140203907735783)) (leaf 72018749874179)) (.fork (leaf 4555201) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 55531042054213)) (leaf 54876693)) (.fork (leaf 4358513) (leaf 4555265))) (.fork (.fork (.fork (leaf 4374829) (leaf 53025075)) (leaf 4505997)) (.fork (leaf 53332287348809) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4538849)) (leaf 436126442177)) (.fork (leaf 68727060930605) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 4506083) (leaf 132507057823917)) (leaf 70927023808625)) (.fork (leaf 68727329169461) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 43891023967)) (leaf 1183547452611514839355532492894)) (.fork (leaf 4276601) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4522395)) (leaf 4260105)) (.fork (leaf 437334549187) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1084509830141125496230477217846)) (leaf 4292939)) (.fork (leaf 140204578660475) (leaf 4227433))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1158785629363652716749034913876)) (leaf 35737416605713)) (.fork (leaf 136905372803273) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 40266702889)) (leaf 35736342749201)) (.fork (leaf 4334095) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 53331750412305)) (leaf 470758843163)) (.fork (leaf 4210975) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 62126769446957)) (leaf 105015105904687)) (.fork (leaf 53823291506) (leaf 470624609051))) (.fork (.fork (.fork (leaf 44964896879) (leaf 136904835899561)) (leaf 1168690358751333830316596461656)) (.fork (leaf 940910596906454227163330347068) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53385567)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 17043571204103) (leaf 138003542139035)) (leaf 172))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 58219437)) (leaf 99513654485013)) (.fork (leaf 136904298930329) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 56154801)) (leaf 136905775440087)) (.fork (leaf 40133852274697) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4588033)) (leaf 54680061)) (.fork (leaf 4555177) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 466060649233)) (leaf 464718308107)) (.fork (leaf 623) (leaf 53746059))) (.fork (.fork (.fork (leaf 4563499) (leaf 125908377215173)) (leaf 26939175854089)) (.fork (leaf 100617059360903) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 123709622460617)) (leaf 51944013910)) (.fork (leaf 66526426865689) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4571585) (leaf 141303419248833)) (leaf 96218610196615)) (.fork (leaf 635) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 16084238292916330507)) (leaf 136905372803303)) (.fork (leaf 792339658304644129070137147440) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 53598585) (leaf 577)) (leaf 4596271)) (.fork (leaf 52212482138) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 66528037642341)) (leaf 99509896388659)) (.fork (leaf 1049843277800734667185862017064) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 836910939368709853920291733522)) (leaf 4391281)) (.fork (leaf 105015105871919) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 85222151577731)) (leaf 53332690001951)) (.fork (leaf 4489679) (leaf 58384695))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4366867)) (leaf 31339772813337)) (.fork (leaf 99517816021045) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53328528744465)) (leaf 4407799)) (.fork (leaf 96214716899371) (leaf 437737251523))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 1262776220732490710621275799678)) (leaf 472369652513)) (.fork (leaf 54532587) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1188499817268455151218130681952)) (leaf 53331750395977)) (.fork (.fork (leaf 107211712913411) (leaf 4456849)) (leaf 5021748))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 15971647750865510403)) (leaf 42336097181701)) (.fork (leaf 29138736029701) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4489633)) (leaf 639)) (.fork (leaf 99515801968661) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4309347)) (leaf 1119161876109595754168954421316)) (.fork (leaf 101716973494325) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4473337)) (leaf 128104447402121)) (.fork (leaf 4210971) (leaf 4473289))) (.fork (.fork (.fork (leaf 4588005) (leaf 12644987756547)) (leaf 473980461859)) (.fork (leaf 16079734143533146123) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4358445)) (leaf 469282267927)) (.fork (leaf 45636067449) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 40132468775) (leaf 70922862534689)) (leaf 136904835915977)) (.fork (leaf 80823433846787) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 39058595863)) (leaf 68725718556749)) (.fork (leaf 134704738771141) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 990414902064898750246649167888)) (leaf 18144022437905)) (.fork (leaf 4506031) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 438945358537)) (leaf 46843117578)) (.fork (leaf 134706081079523) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 118207768879239)) (leaf 4506089)) (.fork (leaf 35738356211759) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 35736342749209)) (leaf 66526426865737)) (.fork (leaf 4522423) (leaf 53401953))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 66528037642313)) (leaf 4227357)) (.fork (leaf 4227429) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 53332287299657)) (leaf 55958169)) (.fork (leaf 128106594902153) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 4424097) (leaf 33538661785629)) (leaf 56859399)) (.fork (leaf 24740152582149) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4391293)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 69827243728991) (leaf 30239724199943)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 2163392811492445440261135065858036871672676356)) (leaf 111610833232003)) (.fork (leaf 57613155) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 66526963769429)) (leaf 56171187)) (.fork (leaf 53795217) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 66524279119897)) (leaf 14844816416771)) (.fork (leaf 935920755438411884356153589818) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 78624276406403)) (leaf 4497955)) (.fork (leaf 51407077454) (leaf 4235779))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 1247920940039705221737177874552)) (leaf 53332287332425)) (.fork (leaf 76425118900227) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1267728283084220674327277469824)) (leaf 58384685)) (.fork (leaf 53332689936415) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4571561) (leaf 437468783299)) (leaf 141302345441489)) (.fork (leaf 473846227747) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 478275953455)) (leaf 4301323)) (.fork (.fork (leaf 56548065) (leaf 841863304062557166928214392852)) (leaf 4227441))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4571575)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4588027) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4489645)) (leaf 439079592649)) (.fork (leaf 127008828317795) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 53926305) (leaf 125909316690019)) (leaf 41877512257)) (.fork (leaf 138003407855771) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 26)) (leaf 4440531)) (.fork (leaf 461496689413) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 42145980485) (leaf 62125695688749)) (leaf 846815668756404478836625424406)) (.fork (leaf 655) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 42334217674757)) (leaf 461765157637)) (.fork (leaf 443643552467) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4407791) (leaf 123709085573321)) (leaf 43488321625)) (.fork (leaf 56531679) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 141303419314385)) (leaf 141304358772929)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 47832447000599)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 4522401) (leaf 140204578889967)) (leaf 131407143362735)) (.fork (leaf 4456905) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 35738356146207)) (leaf 69827243532351)) (.fork (leaf 4530727) (leaf 56498907))) (.fork (.fork (.fork (leaf 4374809) (leaf 4506057)) (leaf 58384669)) (.fork (leaf 4243835) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 881482221023039860632889884708)) (leaf 114909770817677)) (.fork (leaf 53330676293661) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4489723) (leaf 5021876)) (leaf 671)) (.fork (leaf 96218744217647) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 46574649350)) (leaf 110512261111943)) (.fork (leaf 4407767) (leaf 4587979))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 1129071441495734758279226654792)) (leaf 141304358985919)) (.fork (leaf 437603017411) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 101717107974297)) (leaf 645)) (.fork (leaf 123709085573265) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4506097) (leaf 4563499)) (leaf 452368769771)) (.fork (leaf 110511187435657) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 55630449)) (leaf 4325661)) (.fork (leaf 4276565) (leaf 4407751))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 130304812884013)) (leaf 1064700371882249584611865968782)) (.fork (leaf 85214231748619) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 53332690001999)) (leaf 52822711)) (.fork (leaf 58203051) (leaf 4440517))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 443777786579)) (leaf 4456945)) (.fork (leaf 4522457) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 469148033815)) (leaf 4399639)) (.fork (leaf 127007083520135) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 48933166964745)) (leaf 99513654550581)) (.fork (leaf 4227373) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 92919001391241)) (leaf 4309361)) (.fork (.fork (leaf 55614063) (leaf 585)) (leaf 58384727))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 127005338443943)) (leaf 653673446877058986333161201670)) (.fork (leaf 99509359501333) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 136904835670185)) (leaf 1143928535060736335292688089166)) (.fork (leaf 57662313) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 53332555702301)) (leaf 4522465)) (.fork (leaf 130) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 140203773255855)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4571573) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4227393) (leaf 4342101)) (leaf 56138415)) (.fork (leaf 62127843385361) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4243741)) (leaf 4358525)) (.fork (leaf 131403384741935) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4571567)) (leaf 1242968575382764907674482425974)) (.fork (leaf 455456154355) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 85214097530899)) (leaf 54494462076)) (.fork (leaf 7194383321030331514884) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4571571)) (leaf 4325755)) (.fork (leaf 4424133) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 127007486189767)) (leaf 4456961)) (.fork (leaf 1247920940039705221736103870584) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4538779) (leaf 137997098901595)) (leaf 35736342700049)) (.fork (leaf 57039645) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4588003)) (leaf 134702322458677)) (.fork (leaf 113811198697607) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 106115557138605)) (leaf 25839664226311)) (.fork (leaf 473577759523) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53221707)) (leaf 62128917192777)) (.fork (leaf 4235779) (leaf 58384765))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 53332287348761)) (leaf 123705863905425)) (.fork (leaf 4424161) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4522393)) (leaf 4407759)) (.fork (.fork (leaf 123709622493337) (leaf 4407779)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4538837) (leaf 1124114240803434059977488121926)) (leaf 1109271653573455062324326301760)) (.fork (leaf 464449839883) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 140204444672215)) (leaf 1084509830362490931464203714614)) (.fork (leaf 464852542219) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 29139004465157)) (leaf 4268551)) (.fork (leaf 4506001) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1148880900271092483464258715728)) (leaf 1247920940039705215139034103928)) (.fork (leaf 1064685864255900868649226977326) (leaf 4440451))) (.fork (.fork (.fork (leaf 51809779796) (leaf 57219891)) (leaf 140204444672231)) (.fork (leaf 70926621089897) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4440571)) (leaf 141303419347153)) (.fork (leaf 4325729) (leaf 4243813))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 1105924)) (leaf 15976151900248694787)) (.fork (leaf 123709622493385) (leaf 13745036271621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 1238016210762704572061983604852)) (leaf 57645927)) (.fork (leaf 1252872095844639916863203786938) (leaf 681))) (.fork (.fork (.fork (leaf 4424193) (leaf 46734412161093)) (leaf 91819355463811)) (.fork (leaf 1228113899115946189564484649072) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 140202833862863)) (leaf 4407743)) (.fork (leaf 50601672770) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4424185) (leaf 135805726941411)) (leaf 812149115899509319876720771140)) (.fork (leaf 665) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 52642485)) (leaf 105015105675311)) (.fork (leaf 457201197817) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 56367819) (leaf 135804250415303)) (leaf 136903762026697)) (.fork (leaf 4424129) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 16084304263614980227)) (leaf 136905372803301)) (.fork (leaf 641) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 657)) (leaf 4489627)) (.fork (leaf 55401045) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 42280214599)) (leaf 434515632827)) (.fork (.fork (leaf 53017886822) (leaf 473711993635)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4227425) (leaf 53331750395921)) (leaf 134705544077493)) (.fork (leaf 53332555767837) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1163730740281207899548793618518)) (leaf 45501833335)) (.fork (leaf 136905641205941) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 69827109511223)) (leaf 46440415236)) (.fork (leaf 4424105) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4506059)) (leaf 4587977)) (.fork (leaf 453979579121) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 58384737)) (leaf 85218258313243)) (.fork (leaf 1188499817268455153417153937504) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 119311307448473)) (leaf 96210556149799)) (.fork (leaf 53330676293663) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4292941)) (leaf 4506063)) (.fork (leaf 4424149) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 48934106603545)) (leaf 4227353)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4473257)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 85221748859011)) (leaf 841863303177095435342177665044)) (.fork (leaf 1158785629363652716749034520660) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4522453)) (leaf 4530727)) (.fork (leaf 137997233119323) (leaf 4522487))) (.fork (.fork (.fork (leaf 4571523) (leaf 737863646672391243276268879882)) (leaf 110510650499207)) (.fork (leaf 51132727140365) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 124807791796355)) (leaf 124808194449539)) (.fork (leaf 42686259806) (leaf 4358465))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1010224360840251973481320742936)) (leaf 4473301)) (.fork (leaf 4211023) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 767577834835439091427274276902)) (leaf 1188499817268446144018875940960)) (.fork (leaf 136905775308983) (leaf 4522489))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 127005338427527)) (leaf 440690401997)) (.fork (leaf 80814775779332) (leaf 4489709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 136904298930391)) (leaf 5014110)) (.fork (.fork (leaf 67626206978075) (leaf 4276581)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4506029) (leaf 70927023808609)) (leaf 56892171)) (.fork (leaf 4506093) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 443375084243)) (leaf 4407783)) (.fork (leaf 140203907735727) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4571543) (leaf 120406926254107)) (leaf 4407803)) (.fork (leaf 55530505150469) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 990405230067978467210733617168)) (leaf 132505178546321)) (.fork (leaf 822053845287203943693542834188) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4325757) (leaf 35736342732825)) (leaf 1143928535577245169356555534414)) (.fork (leaf 70927023611969) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 58384671)) (leaf 53330676293649)) (.fork (leaf 57729796874249) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4538769) (leaf 56515293)) (leaf 1124119076506712518494186946630)) (.fork (leaf 4342093) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 441898509007)) (leaf 53778831)) (.fork (leaf 58384665) (leaf 460288582399))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 56875785)) (leaf 599)) (.fork (leaf 68727597867061) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 5218508)) (leaf 4440557)) (.fork (leaf 95115071037453) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4374827) (leaf 70927023824991)) (leaf 4260225)) (.fork (leaf 101716973658265) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4374837)) (leaf 911196408632676376074215096368)) (.fork (leaf 4276505) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4325659) (leaf 58039191)) (leaf 40133315338247)) (.fork (leaf 56908557) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 136903762043093)) (leaf 70927023743073)) (.fork (leaf 1005271995260933923337441165334) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 106115288703129)) (leaf 4538755)) (.fork (leaf 1119166712108040132263515553860) (leaf 141303956283609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(endC h 11 true (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 713101823203226734181090525200)) (leaf 132507192074449)) (.fork (.fork (leaf 140202833862871) (leaf 109410601984131)) (leaf 4325717))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4366867)) (leaf 4596271)) (.fork (leaf 4432411) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 44531361898505)) (leaf 58006419)) (.fork (leaf 68725718556701) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 99509896421429)) (leaf 132505178595473)) (.fork (leaf 841863304062539150880236142612) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 47830836387863)) (leaf 46732801122309)) (.fork (leaf 92918464454791) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 54696447) (leaf 134705544192197)) (leaf 136901614280857)) (.fork (leaf 58399683) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4211019)) (leaf 454248047345)) (.fork (leaf 141304358969569) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4391269) (leaf 99517815234611)) (leaf 476799378221)) (.fork (leaf 35737953558581) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 132506789388489)) (leaf 4407703)) (.fork (leaf 4489697) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4276597) (leaf 99509359386645)) (leaf 4555235)) (.fork (leaf 95117218521101) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53286355050)) (leaf 136904298930377)) (.fork (leaf 58384725) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 48453926946) (leaf 141303956054201)) (leaf 822053845287149898848545570828)) (.fork (leaf 4432411) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4276489)) (leaf 40669405231)) (.fork (leaf 44535388905489) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 57285435) (leaf 46173003905)) (leaf 53582199)) (.fork (leaf 583) (leaf 114909770817673)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 822053844696854088489839919116)) (leaf 127005875314855)) (.fork (leaf 4211071) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 70926889590881)) (leaf 68725718491165)) (.fork (leaf 114912858284177) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 108, 92] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 931005867666333557035696324664)) (leaf 99517413531813)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 95115071037483)) (leaf 53002939))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 136904835915945)) (leaf 55056939)) (.fork (leaf 4325697) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 57990033)) (leaf 35737953542169)) (.fork (leaf 64328477483107) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 4407775) (leaf 47380054034)) (leaf 55433817)) (.fork (leaf 593) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1049828770395719859609753681960)) (leaf 58384717)) (.fork (leaf 128107132035269) (leaf 4588013))) (.fork (.fork (.fork (leaf 55450203) (leaf 53332287234073)) (leaf 74225826193411)) (.fork (leaf 119307280507029) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4292989)) (leaf 123709622509769)) (.fork (leaf 69823216672815) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1188490447982663666200514658400)) (leaf 4522391)) (.fork (leaf 1129071441495703231432567619656) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 762606125262424593148619816980)) (leaf 569)) (.fork (leaf 4243837) (leaf 475322802985))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 55040553)) (leaf 911196409186092209084383756336)) (.fork (leaf 141303956250817) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4489713)) (leaf 4260161)) (.fork (leaf 14844279480323) (leaf 44025258081))) (.fork (.fork (.fork (leaf 58384741) (leaf 633)) (leaf 123709622067353)) (.fork (leaf 4440461) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 57072417)) (leaf 70926620958785)) (.fork (leaf 647) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 54352341) (leaf 119311441272983)) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709085196433) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 461630923525)) (leaf 101717107974313)) (.fork (leaf 439213826761) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 980510172086854270676569718796)) (leaf 1109271653573446052925511303232)) (.fork (leaf 4522421) (leaf 96211495690287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d2616c53703b930ae1cf80169853282c3664c2786de20f2612c92d0be1308e1488760984310fc0604c1f8a0e2d6a60ec5e916b5306e1438b5a98331a642ce4c178d32090260ac69907ed2c3e5878b5a9827153c5ad4c1183e22d6a607c3b716b530360188b5a981727dc5ad4c098d762d6a603c36116b530164198b5a980713fc5ad4c0183322d6a5ffc2c116b52ff65ad878b16b12fee5ad846b16b12fe65ad887116b12fde5ad81db16b12fd65ad839d16b12fce5ad86cb16b12fc65ad836d16b12fbe5ad87450c192fb65ad841f0c192fae34c807897d318545ad4be78d3227fa5f2c69909620e2a5f1c6f116b12f861ea8b5897bf01445ac4bdd938a2d625edc67f16b12f6619b8b5897af2d6401b82b0953f2a7c5ac4bd596b21b041584bd393062d625e8c7d316b12f3e24f8b58979b22e45ac4bcb8ada2d625e4c3cf16b12f1e5ad86cf16b12f165ad837116b12f0e41f8b5897832d642868b5a977f2d644978b5a977b2d642f98b5a97772d643b18b5a97732d6c2208b58976f2d640618b5a976b2d644c78b5a97672d6432b8b5a97632d641858b5a975f2d642568b5a975b2d644e78b5a97572d6414282b097532d643ab82b0974f2d6414e8b5a974b113c5ac4ba381a22d625d0c99b16b12e7e3318b58973b0c745ac4b9b8fd62d625cccb5b16b218ec220850d05ba1d643514b978c9213f42a5873904c622340ad8831118e10c403a4b958f960aea5c9cb5b10160edc42b8635002a2e461c284e096a32d442ae82f496bb1e845ac8a9f15362d725c6cb7316da141441b80b716a92e3e45786610a2e2e142ba843b171e2d445928b83065a113417a83770aba11e4145813517192e3e17483c305e92e3626e8206970b21fc5928b84971709fc3a98b13162e221a5c4c259040d2e1e43f8b8591e6081a5c1cb4d157a06242154b81930a2dfe2b789c296fb1e5c3e34b7b8b6215d421d83c305e92de649685f105492dde4aa8b77145628b446984bd010611ca5bbcb4b10f603cc3c9808311a628c425e4b7596da141405b8b7514c20a825bac64d106e180a5b9c64d16db08445b8c80d04a225545b78b71145a28c45b64b7196e20b14393880d066a09444cf808315ae12f25b8c0f308e621ec5a58a2b11a62b4456984bd133e187c19a872696df28bc5198b6d93b62d2c4698b6b8f2621ea5b4c2e9078610ea5b2cb65086d2d9e45786610a2e2d7c2ba843b07860bd25afc87f0b6223cc3cc8b5e96cb280401c85e716c7180c53082a096c3101c25e4b5f87922c841034b5d84a601925adc95316ad2d6630e8b578e76105a5aac60314c20a825a9c42b15761d2a5a8c977169f24345a6c9e9069d2d2e34c8586969306342924b47922614925a2c5d30a492d0e2128524968308ec2924b3f8a4a0ad40e04b3d93aa183259dc2090ef52ce6022877a966f26ec3bd4b358cea1dea599c8050ef52cc64a7877a965f184c3bd4b2d857a1dea595c7830ef52ca6074877a964f1b7c3bd4b258ef60a8c2304b238ef6268c2304b218ef61fc42304b1f8a4a077c0714b1d8a4a0e8c0714b1b8a4a006c0714b198a4a28340714b178ef61dfc1c54b158ef6119c1c54b138ef6039c1c54b118ef6219c1c54b0f92d61832586c3c50c192c2e306803f05612c2630689b305612c1e306866f05612c16306832105612c0e306823905612c06306870f05612bfe22580e295fb038c4cb886295f7038c18c886295f3038c3c2838a95ef038c234838a95eb038c075838a95e7038c436838a95e30e2c28180e295df0e2c0d080e295db0e2c49380e295d70e2c2f280e295d321e41c54ae78a760e2a572c1e107152b8e00e838a95c3283c1c54adf8da20e2a56ec84307152b6e1c588c900012b661c5821d00012b5e1c583dd00012b561c5805d00012b4e1c5868d00012b461c5834300012b3e24981c0959b080c0e04acb936e0702564c07303812b1e15c81c0958b11940e04ac3838228842924ac18706070255fc1c1054e149255ec1c11356149255dc1c10fea149255cc41505612ade04982b0956b18c41584ab385aa0ac2558c7a705612abe3008460955b0a7c2304aab8ed61182554c4610b0a1dea553c22908c12a960e0813910c52a8e0e088c110c52a860e0821710c52a7e4fe82b0953b05cc1584a9b91ea0ac254cc5b505612a5e4b182b0952b18b41584a9385a20ac2548c2b100e21832547c61105612a3615882b70c192a2e15885290c192a2615881c50c192a1e1588a1f0c192a1615886e50c192a0e15880db0c192a06288886294ff11144314a7d8192218a53dc9d110c529e6347886294ef0d144314a7590c61cd40714a738c5e218a538c8630f46038a537c8630202038a536c8630a8e038a535c8630766038a534c8630052038a533c86313e2038a532c86306b2038a531c8631056038a530c86309f2038a52fc8630972000252ec863028e000252dc8630b06000252cc2b1065e183252bc1610561295647182b094a716841584a5184920ac2527c71b056129361fe82b09497000430c88629493000415f8862948f10440004a4581160002521c95d000129063138000947f1ab40004a3d86a2000251dc825000128e600088a1071528de000855f071528d600087fb071528ce00088d9071528c60008595071528be00083f1071528b6000806f071528ae00089490715) (ReplayFast.packedGroup 6 0x2fa460f8097064e26f457ccc4315f135160578831111a1ce44eb87e9126e2ea451d8a3d0a9a07bc6918d3b1a8a2c8c17a8d41156e22bc1e480f90e5e1bd44c48a07091e34e4656859309e2173c2154d39975228ec51e854d03de348c69d8d45111e194461088b716ae1e3c3e68d39189634146718b84995f0e1432e4d05962e2c4c58880af1062223439c89d70fd2145c426866100860f8c2e088ff09061eac0ad86b9048633ac13d820100ea26444f18d049a83153444788b71a8234ca69dca9f157217bc547821f0b321cac2594d459a462a7c0f7854d14762ea46a28cad0afa12cc17582750fda16645478ab7154d35166918a6703de223c2a68651184630846a287cd1a662a4455b8ab51a72312c69d80af1062223439c89d70fd224dc58e8ce308560bd44578b4d05d20f0c65780af10621eac2e08b6707c532be1218caf015e20c4446873913ae1fa45af884c995f010c657875b0dea1cbc43f80f90a2e0f2433083e30b8223fc241815b0d7209ec03a894d13c633ac68b8200995f1f1c2fc87c7163e2c7458d80af10622234385810d08361cfc1878991078e08540098caf16ce0f8c2e088ff0906056c35c8ceb04f62cac03a874d164d34ee1968d3b1a8e10ac5a682e907860bd26a3c43b0aea22ba6a2c78f116e2d5a6a1c8b71a7235065ab87cd0f1d34fe2478d3d8b9e10aa69dc0af1062223439c89d713322d7c28b4d17805a345a69cca9f14ce28f451f8a3b145a087c2be84b305d609d4467805311de34de61e8700998b25346624d3595d62f9a699ca9f147e28ec5d48a8f1a66237461e890f07ae16ba699ca9f14ce28fc51d8ba9145a2a3c1f988dd05d6243c46783d70e0216ba633cc6705e934c63ad87c69a5f03dc3e34d2d89c6056a5adc6c300d22d6a695c17b05b200bc13d89210d720494241859f09c61e1c0ad851f043611543b6814f16e201a44c285c51a530b8c3614d2782b601d4271827b09061ae2671cce305e9349627184829a471ef43c788b716ad33165f78c1f105e3312690c7bb0e11347e35c8cf29a3b0a4c4c94d1b8dea1cba68cc43b0ae9327e64f893e96c32fb45b04cd396a217b46694d1793220c4c4e94d15875e0b4a689c8690c2e2bf457d85cd04e22ddc0e882510dc62e0422a8d1185c6053c03485c496b330c45ac4d0f9332275a5adc5c505c52d66201872116b204f45ad4d0d9422342e1648d0982de335e66b8b510515341e5e485889a0b0c4c1104d0398a21762680c5c1024a120c67fc6b90e9d33f621b836505c633a667485c499f71ae41f18cf98b82120a67bc8310a2e2234330873907c6275c2e088ff0fd2120c0ad884d0d72010c13d83db00e933d65c3884d008533ce13d807499e30f0c5a780a899df24cc3eb4ced8a1e1a42675c9b517fa19c2674c06910d2053c3c3851f08a9339e22a814f00d133961d7817099c710ac5b4c8af169a2da42ba4af995f22c5c58e81c699c303e449b4cdf94c2180c4348c5f01da122466ec93f19b71cf406c858d13c133663cc851699af04d44574cd594c2180c6648868998b01dc4e98cc50e29334e2ba88ae99a333342998868999f315423b4ccd8c0e2dce4d282310d4210645b94ccb93b6234a664cc5f09121cf44f0858d01b224fc0768719041615a42cf87870a3e11540a780690b8a0b8c36189850ade2d544758b6f133e270c1288c8f0575331e28781c2998b1eec1894c87916e2d5c3c78c35161e07e44518a1517ce321a661cc7f0db133061f48780997f0e1445f4cbd894e04ca65dc055161606ca65ccbed037932de5928206996b0994659c86903a21e1c42c4cb18cc2145c43f872f0dea2624503848f19621d2c63085cf085532c659f842b065a2d3422682e906ee0f0c23c843b0aea16c2657c0550f8d2b7e2918adf055932b654f8ba11316087a655cb7509121cf44f0858d01b224fc0768868995331bc4cf4ca7930a14142448ca58e7a21a44f080ed0b1a24fc06c4ca395a212f2650c56f0eaa0a8264fc0ed10d131ee63d8a26993b2fb460481950559326e64688be99330ebc1c34c97872a053446a4b61981e217a5b7ca3516c22dba64acbd5058e1e841f44b5586ca19f42b789850eaa1b0c5aa4c938b9a217a648c8b716ad323e56a8ad916ed32361c28a26991704cc253858a99130ebc20d4c8790a213d45864c8592660e52641c50f0a6132061898c7f8f76080263ec65d18f70e1400a4c79855a31de2ff8c75944e0e1450a4b8d808e1c640d78b8d09121cf44f0858d01b224fc0768868970329845318603133e1b0c5c04c73930a15ba638cb6d0a0a12240d74c6f938609425b9c1af112e068c5b94c6d88560bd45a68c6b85d20f0a634cc610e95319e13982e9078610ec2ba88ae98cb123c2e7842a98c7082c0578831111a1ce44eb89990a2e16c45c2847906ee11341f185c109061ae43a78125057531864f486aa969b2d340c44b4f969e029262fc83716e52db605b8b6c96e322f45b84c5d8d32240a5abc26716ad316e04f896e98b318ec16e4c578f5a121a62ac1091121314e2a981f498a30eec01a4c4f93f61afa626c3631069312e280819c989324942f14c4784fe1d4a622c4330169310e4c0864a98830bec3e84c3f893a04a261ec3cd009130ee4df867898730cc44034c3789a2058a61ac8e50b4530ce126871e9863100403f4c2f81e2)) (q (ReplayFast.packedGroup 6 0x28ec3ed83051842309452981250b3e1e1c28f8455029e01a42e282e3170209445bb8c2d152a36fc5be8abb1a8a32725beca671b4e02bc418888d0e72275c28b8999065a2bf457d81af10d21e1c28f8455029e01a42e282e3170209445bb86510cc20f8c2e084830d7209ec03a87df1252313c58d8b190fd224dc51d87db060a30846128a531b7e13c46998c9c985b1e3c45b8b569b6b0aec5928da1171236d455d8dc09b6b299c6d380af1062223439c89d70a2e266419688af0dea0bd45f6866107c6170424186b90e9e22cc0af865104f601d459f81af14761f6c1828c21085634cc5a684f118c20ba431f85930ff221843a583c31b6a1d6c42f82ad185a31442a4888b0f8e02a454e85d51b460f845be8a871a260b7c0f34dbb8a2e299c6d380af1062223439c89d713320cb43f4884d126e294c5d08a9f008636ec28b866107c6170424186b90e9e04942cf8c99152a1e3c45b8b569b770aec5928b891b762aec05f8d8f1a8937066a285930bde087a64ecc9d144e36d422188cb045e25e46b689d91b81327664e8b889b8331044804dbf97da369c3ed83050ca230842c98db50b9a217a6ddcd331b7613c264cca671b4e02bc418888d0e72275c28b8999065a2bf457d81af10d21e1c28f8455029e01a42e282e3170209445bb83050fd2213402186510cc20f8c2e084830d7209ec03a87ab14761f6c6108c2514a636cc465897913b224046208975048609ac64c4dbd875e02ca671cb3f19c536ee2c98a53195936e65f488c70c69338e6718abb0e960bd46308db7878609cc1744db58a2e19841f185c109061ae413d8075015e20c444688ff00060a4c40d8a5317422a7c10f8db30fbe18d45f4875f02b536ce52980af1062223439c89d70fd221346568042968b2d145a04d3b90fe1cbc45782f51a761bd26d8ca23169e36be5ee80a89b5b2f845114dab984a294c4838cad1202232c2cd89d897cf1384513896715ce217a664cb250c9213f42a580990d260c6c49b8b89115e1bd45f68c09142a110c51382ad18a2217c32e86d9132215841df8b0f16262c4456c85d11992117c5878c0917da2b6436c8a151322110c1df8561144e217c2e88be69993358c21d875b0aea2e1428b884d17ce2664021868113ae25e439c8959111a0414418843100ea15243ef87c70442278c1218ab50dfe11da5f3cbe7081a36a65488b0c9b4f06bc6d38da9199221a25c4cb8903c933265308cc90c05369e56c8da69b532b6c6d3cd5b1955369624784210b9e208c5a94da1915e2c946d081e49b471e3c45b8b569b430bd450382071312367e37a82589b3b1ce40824d079a0e1e026cdcb5f0a2d366617580091581365e43f85169b2b074433b8d949a0f0ef46834d958f9e07426c9c119151d364661a892910a1363e2c9821e9b1b2c4458986fc9abf01ac6af4d8b9ac610ec2ba88ae9b1319842268517065a21fc6a2872e9b0f31141c74d85988a288a6c1c4f10fd224dc0f2808908560bd445785cf00ae123c6c04d2390fe348c3974d81940e02e26bfc50f039935f626787809abf2fb42fc85491abe01526bdcb850a2d35e62d884790dae21343308b851a03340415d4d7798ae1d0a6a4c5c10f56090a5a7cb4f1a920bd268ccd19115d35d64e6892909cd35ce64b85fe9ae321a43c3851e9adf02a42158b4d0c7d35b603383c113bd35ae5a682e8993321a45308603163e2c6c57e8afb0f0e147c22a814f00d217141718b810d8609444c28b7716e204742e6876d0f662d8464c841a9ad30bcc02f4d45967e1d2c17a88af10461bd42108d449acf123c3a58d65904610826b1c4f104e60ba41e182f4972f11e45cb85b09ac3198428b887f1a661cba666c53319992dce0da8b729a17342c0104b5196a217b2686cd0d05353426684862499af335c26e4d5f99360ab269ec4f11a792cae595889e9abb262450382f499a333444e94d5b857635662b487189aaf0e142b34d55981e24a431a885f1aa7206c6a8c4a7000533ce35c84af19e52d6e62786bd159607ca67bccf7015e20c44468a6119c6180c43485b1170a11e40d782bb06ee033c1118d4d00861b5c33083e30b8223fc241815b0d721d3c13d812500ea167c4638b5a9a9f1e040c883e89a9b34b4695812500ea167c3ef8b5b8f0e1db428f8b7108aa26140a78b5a9a5b05ec16c802f0e9e248435c807509060f6c6964d4b9156017a653c41b075e0faa5cbc2f51a9322bc1e18d1899fb31446674cd1888e331c4a24d4398b615e2699c42b05ea22bc2e786f51a8b123c69dca07131134061f18d009a471bd44574a3b83de153451e8a3b1752348c69d8d451a66350c3af8cd10a2e338c5c281af057615a438c8caa99ab20c42184cd194ce1f6c32881af19a233541fd832d1a1e082c2cf8cfd145e35242b483cb0e322e5c6534d4985762b6c6478cab133e094438c89c3008e128c5cb876c994f329c5b8876c99ab2bec57e8cd49a67350c3af88b716ae1e3c3e68d45175228ec51e854d03de348c69d888f0ca2350c699898b156e33dc6718b5e9a8f138c3d54cf799ee02ba595c74b1a2f208c3a34d45975228ec51e854d03de348c54f8d450ebe087c2be84b305d609d43f68599151e2adc5534b67819634e60a6838c9a8707bc4478d429a8b351469c82bb15b22b6c66a81ae9a0b2fa40ad4d398ad21c6465581ae9a83) (ReplayFast.packedGroup 6 0x28fc5298ba1153e262c10f84b304ea014c6d589071516103265bc42b169a0ba41e182f49a03342c36b844d1a0211e466b8cb69aeb24a461a8b0f139a35cc6ba4d058eb60f0c17a4d6b997a0032695c48918be180a689cb91142936ce6dd887f0e5e06bc6d38a3b0fb60c143288c2114a62e8454f8bed1b662bec57e8ce310d216c45c2847905760ddc067822302f60b640178d450e1a164c656821f1a26299c057887f0e5e35141c48ce30b6211e41bb80cf044605ec16c802f14c2180c62f84890e7a27842c680d9115e21a457e8afb17da3124699807504f6248435c81250906167c2e0878707c6160428f866108aa1b5c0a7804300d20c341a08d2b0b8a133414782e308562e045a68d3b05ea094431f8cb116ee02a42e68bdd0c9e217c63a8d6a9a27344c03a827b12421ae409284830b3e1704271878707c6147c33084550dae053c02180690b8a0b8c5c0825116ee17346aa875f1a0936ce6dd81af1b4e28ec3ed83050ca230845298ba1153e299c1968d0d044605ec16c802f1b66370466988691b161c342c9838919a236ec5d08a531842194418287db1476369c533832d1b6637046698bed015e20c46128a9f0e1a164c10f8c4b16fa20c44468a67065a1f7c46380431a1611341f188ff0ebe056a5bec8b716ae1e3c54a890118822df43d585c107c6060c22687c71a16152402182ad1b7e35d25bec8b716ae1e3c6258831111a1ce44eb8a67065a26645be80430dae2dec23c4cd1843e01d4625827b12421ae424186370b82138c1f18581089a2e3c1bb8d0b057611e4021812519ae167c3c38cd117da299c5308c49061a0d0410d84cd02b60a3c5a780a91b062f74327860318be122439e89e10b1a036442c8d6b142a110c5138b61055a09c462881d1179a0d22668ccd1184a1e3c54a89011b6a2d84485820699a322dc5ab4d13970a2fb46128d07055a0e1c1c6830f12661f840658be51a2631044808a950f1e22dc5ab4d139ad22e1a699c831111a338c2d88479118e1f7c02186d70cc20f8c47f875f02b535162788d45157634ca656ca530b2632b26b5c929186a2c3c6c885ff196a316c5e686a296f717bc457842b1ad62dea6a5c1951a952df66208bed161e24a46da8b61055a0eb42e682710a9236443e3837b142a0e54051830f088624cc121842f09c223544b38d6d15ea309c1e881229b6b31045138443045e35d43e38db50146090a6e0c0af1062223439c89d714ce0cb44cc8bed186a2c3c2d8847906ee1b5c226804307c624a42e088ff09061ae413d80751b8224a443f88f317da2a7c2c9821f0ebe056c6dc881b040e0a4c0ca8003055937062788d3b091e10842e788231a0e0ab45138443142a17fc2098b529a0f06545c34c9996c2242c5c34db5925230d45878387144e000c1878443052610bc3b38a15045e206c4288d6d12ce09941e88af5184e2bfc56881229b6736cc54a878f116e2d5a6d9ca3b1b55360e17a8cb1115d36ee0d78da7015e20c4446873913ae1fa449b8a670a2e19844cc83e3065a170459f8cdf09061ae43a78dbb1b06313c6d9857d1196164c175897909e2002425f8db515761d2c4118421091e368415d81250b3e23843c08a99193136ce6278db29b07369c28b866107c6170424186b90e9e02bc5338831111a1ce44eb8999065a1fa449b8a5317422a7c6c18abb1a0e049415d8b251b822e22683ca671b4e02bc418888d0e72275c28b8999065a360c55d86510cc20f8c2e084830d7209ec03a87e9109a010c3ef8305035e36ec530860318be122439e89e10b1a036449b886919be2c6c58c8afd15f628ec3ed8a3f1842294c2cf88e10f0e1e0428f8859153211546d1814f00d217141718b8104a22ddc6ca8d451a0e1f7c5be4d07984a310448089d9157217bc4bc86810819360e3288da70a2e19841f185c109061ae413d8075015e20c4446873913ae1fa442680430fbe0c140d78a6713320cb43a78dbb17da22cc0af8869167e2bec49b8a3b184230945298a9f08562d346c1812505762c445928c8f1b422e24128863f1a662e042788c6105c61c344d8874b0b8a01a40a784550a3e1e1c26787811532368c4808d07021631046a780a91a26222c6684d8394ce369c0578831111a1ce44eb851713320cb421586510cc20f8c2e084830d7209ec03a87e9109a010c3ef8305035e36ec530860318be122439e89e10b1a036449b81e5011222bc02b830310d2337c59f8b1b16322bf457d8a3b0fb630845298a9f0b3e23843c387810a3e216422a8da3029e01a42e282e3170209445bb8d9509e2360c69982f506d6227c3a388230e96042c6168b7d97da173442f838d1266032c6b48b889b7f32341174c2d8f022a646128c41135224043e383e5105209d418f8cc09ad306546b44d958f022a645f68c25153e1c344d889011a0e31040e881870cee217c1c38a2700060c3c2218293016608bc40d8067012e316c5f88cc1186636526dacda7015e20c4446873913ae1fa449b8a9f14ce10ac56085cf091e368415d812511c21e0454c83571b46042c6604ce3915e15d4671843a9b77369c28b8dbb125202bc5338831111a1ce44eb8999065a1fa449b8a5317422a7c6da86511b4e145c33083e30b82120c35c827b00ea1f7c4948c4f0e9e299c0578831111a1ce44eb8999065a21a458d8b1915fa2bec0d787e9126e))) (q (q (ReplayFast.packedGroup 6 0xaec092859f11c21e1c3c0851f161e11540a780690b8a0b8c5c086c304a226145bb8b710eda2f9c2218a1504da17fc62d89cd0f8e34bc62980610486081c053826b0aad34be3e38d2f15622d7a6a7ca67065a353c4578c630aea32dc21d4be797da2f9a5a7c9a90f8e2ad42064dab90d2337c58d8b1915fa2bec564cbed14c2180c2cf88e10f0e1e0428f8b0f08aa053c03485c505c62e043618251130a2ddc5b8876d0b9a217c3748a2700060e344c88443052624cc25b8a15045e321c40d80cb0bfe277c54884db12ce2344574802d165e0f7a6bccce30b6211e44348a610c06337c57e8afb015e20c4446873913ae1fa442686d71af221fc5c286610b3e23843978d3b07c61e1c3c08d450c7e170447f851f055e120c5f684550d72053c13d806900ea171468382e3055a2e0436186e9144e000c1c68251130a2644221829312662ddc5b886731036032c3b68db902b62b244b38ae907be30545978c869593312432c8daf9b5e288a6d1cb11162608826a7cdb3081206bc6a7859f0fb606bc4348da31b661ca4533832d1b4e1944564807504f61ae424185c107c6113468580431ac231841bb8b8f035e308451f83050fb625a404d8dab14f61024615847919ae2d3c15d8a67065a362c43082af098621a46698d0d044606bc5d08a610c063644624830d043636c46a64d919b2236a42218a2716c2242c1034d9188de364450a8443144e2d8448582069b232c3c5298a9f175228b42ff8c5b0d0e27340548d910f8d368e6d1876c9a9f1e044708caa959306bc6d984091592299c6d380af1062223439c89d7065a26646a786d7172e0ba45a6842a9a9f1f6c0d788690b3e353c6d98729008622dc5ab8da7184228fc32883050fb606bc4b4809b1b56362c43084c319a629ec2048c2b184a2e346308c669a9f368c3b64ac98f0223846554cc9861e286c5934d91956a2a3c29f8a83134e22b40db8aa709e611425c6c7df161e2fb4533832d171a294c54f8ba90f1e36a422180c709c2289c4b382ad10be2bd46288549075a17342e887c71b221b64664899117ca15845758b0d15222a3c17684769b531e3c5878bed0bf6228c50a8cd10bfe0eb427284f518b627346aa874b0f8e2bcc1f08aff1a5e2bac6d44dab815e20c4446873913ae299c19689990a2e16c423c83770dae11341f185c109061ae413d80751a0e2d144708caa968b2fb43948043081230ac3c08b0f055a0e1c513830f0886165c50a8cd1168a17fa6d9cdb3152a1e3c45b8b569b6736cc51d8a3f184a294c5d08a9f14ce28b42f78ab9043e15f446584b305d625e413a88cf13b2014c480872d021e34da6d9c7db1b661db45b88985035e28ec1828651184230945298a61145e36ac57d8afd163e338c301899f10d210ac2d886c3169a11e417182e906ee171406780690446053c0bd845505b2147c01787870b3e2fb45b2874f12421ae403a84830c6e17041f186611ac2145c2788d23170a341c3868d0512020ab41c3830f0fc2106c5f28c410306043c3e382430bf209ac08e848a995b309c3e44b65916604940af82bb0c2e323c1c082510ee2270c3f984a307da2d946ddc17f12e536ae6d58dba998330d45878a15117e146c3cd89c89b472dc44c28a610f0e147c22a814f00d2171417186c30c0536ee3ed8db30eda2dc40d78a67065a318c2cf898514c221a43c3851f08aa053c03485c505c61b0c3014cd1986a2c3c42883c10a3536ce0d78da70ca2294c5d08a9f14ce2ea46d98cd100ea09ec35c84830b820f8c6dd8ce31b160cb45c785931a1a0aec10f822302f60b640178921024a368c6d3865119a201d413d86b9090617041f18dbb19c62e3c15d8a67065a3434111817b05b200bc49081251b6633040d74da39b4632b456488e1195532b65b48dbb9b4e1944668807504f61ae424185c107c619846d98dbb10fe1cbc0d78a3b0fb60c146108a5317422a7c5338a61175216c45c28479057634ec17a83770dae033c2268223065a05ec57d8afd16322c6c66f8d4505b2180c43488af0b2626c40178c5f043e248424481250e7a167c47089e10f0e1e042c6851f1532036422a8da310b2053c03485c515920b8c656842b19622e040218b4d0216094431f8d4f16ee02a41868d9499a3369c0578dbb19a2338c43f872f116e2d5c3c78a951a7a28ec6128d450e1a294c4808c4117422a7c2c9821f170a2bf457d83050ca230846998c99070e0e3418789330fc2032c5f28d69170d34f66dd887f0e5e32b46a24dab915e15d465b843a99f70e1442e4cd199a2362c5298ba1153e164c10f85ef115e15d465b843a972b0cb4686822302f60b6401785e111662e543a78b8f19f52da62158b6905e933466d380af1062299c1968dbb14760c1451f8c21184a294c5d08a9f0b62348c23c8377089a0f8c2e087ab19a236ec69d848f1b4e02bc533832d0b6211e41bb844d07c6170441887ab111a36ac39c89d713321b5c02188b716ae17bc3c78d3d152a36ec3ef8a3b060a19446108c2514a61c344808c41021e090c64c838d1266032c6c94cd1843e15f446584b30b260bac4bc82751ac6233c4ec80530eb622dc5ab878f152a24040c1810f0f8e090c6e0872d1522357a6e0ca2d1a6d35ce1f2872b063d32fe65f885c9b27352c5c34cc195321e044708caa959326c42618ac71592364c6604dab9476) (ReplayFast.packedGroup 6 0x324a6e3c3850ea135e64498a931af1328e266888d0e061ce2665cbe5075e1f82518cc3f02192b2630f82c508e62b245188a2d19952b266518ac89b771dc43f983ed1b75327601782d9169b05ec5cbc2231a1b34340678377172e0ba45a68479193a16c26e2cb850c2e21a2666cccd10d1370e1bb844c99bb21a466e8c70947328e434288ae9473256c51c4d8f8d260264543c54b172b13f43248b6a970b057c616cc2d170a36c45ca4c9d9b620cb2616cce3170928e61d585fd028a1a4c04c854b09fa19245b5c0470e322e02655ccab0e3215a456d82ba96eb2dd40d74cab995606ba6accc8f057531be6378d5916d531be56c82ba96eb12245ba4b6b995606ba5a5cb6b169536d66da8c6f147228b46c14db5946a2dec4cf4d8393b62dda5bdcb7b1b06038c47d838a9b07360c431882d01c5360e000891d07152dee5bd8d830002176c1c54d8390c60d740714b7b81c605e41c54b7d80721d526c9cc5905552dbe647825115b62b6433e89c311d62dbc4cf4b8797ba0b342744c9998a22592699cc350bfd34f658a8b131b2b30fc2ab4c67988a2c5c588813f183a20025c6c7b10b9a36266178bed184a362442b4b57984a005445f8605059601526d4c617070136c655e8b689b2330c44734cd398b61cca5b6cb6d054132de5768aef0b65317e614826096c72f540858a93045931c60d7848918e2317c5b14b5f87c211da5b9c0ed16e534be67781d697cf1cdc5fa89669a8b2acc35888ad0a7d2e26615804e969f2a945508ab50a3a1362683c9c30b51362e0c18ab504ad318e4bc8711151d340661885a499ef1fa44eb4d2d8e722232678ccf105e92d9661f8b13162a0b9266fcc2f19bd2e162d8847906ee033c111817b05b200bc2f088b30f961d3c15d86b9170a120c28b85c10cc20f8a564c0f308e621ec4698a2b1695353662c8815091a36aa5a2c72b07c931de2b4824699cf339c2e24ae19876274c570857e9a770d943aa82a096a72acc1d880f698d72c3c61a885097072e0c63582f496ff082c2cf4b81995606ba5aacafd15f60d945aa8b8111d60a845b7875516fe267a630c06d1776207a5a6cb3f04e62d346308b5299bb03b466e4da1894e0e6a6c4cc7b10bd337e4058b609b57116c5fb89429af330d45ea887d179e1622682cbed10be31ec5bc4d4f9b4631f45bc4a439852290c1784d21988a2c5c5888ceb13be34841004c918f1e32426d9cdb301361ca453d8969081230ac0d78da7015e20c4446873913ae1fa449b87db060a194451f8c21184a294c5d08a67145e353c55d8d0515f62cfc671899f0e9616c4630847904e60ddc6bc80cf0086088c6d582f5015e20c4446873913ae1fa449b81e5011222bc02b830306d6338c2d8847906ee2aec59f874b19be2a7c533877d05660abc4bc84231b12208c4ac88df07c610842e0848f0f72120c6d08a070d720aec05c874f04f6049403a88e117da34ec3c082ad161e2d1463b4dab9b5631240bd82d9005e21a457d8d4d05c61714034814f08aa147c3c3859f159231243ef83db0eda36b46968b64959301d413d89210d722d94241876d09c6086c5644d4d989229843018b810d8609444c28c8f16e20aec3b68d4d043636b26d5cdab08be33da6d5cd8910460f8c21085c1091e120c6d086b905761d3c13d81251b5601d2682cd4f1b66026c53d8da70ca228fc5298a67065a34146d98a3f14f6026c6a78a67065a294c6808c631b16117c67b4d019b66308451f8651060a369c0d78c2b081229ec04d8d4f1a0202bc6838d8b08be294c67b4d079062223439c89d714ce0cb44cc85171a0e23846554d0580ea09ec35c84830b820f8c226837708f216c46c5845f19ed348e4708780959336b40ad4daf84e618fa69dcc510a92222c3e380a915661ac429f4b4598b61a1c4e680a90f8e2f6455983f49a0f341c5a24d01815e20c4446873913ae299c19689991a161b5c680844d07c6170424186b904f601d423c8cd717da34ec50a8153168232c46d74c79832a20844a24daf8f0223846554d3b8886289c1568195040d33de55c840c99632c3c2ff814910a1353e6d9809b0e5229ec4b48409185606bc6d380af0fb60c143288a3f184230945298ba114ce29845178d4f15f62bf458d8b1f19be338c301899f10d210ac45785b1169a11e41748377019e088c0bd82d9005e35e40218cb119c616c423c8377019e088c0bd82d9005e10ac5a68869145e2bec4cf8a610c06337c5d08c4919ee312467185b108f20ddc067822308562d343ef84af07b61db45b889850d860b8c2e28069029e115428f87870b3e2d943a78d2d0d72120c2e083e30cc2358428b8d3b09e218fc1578dae99ef01d413d89210d72120c2e08bed07c619846b085171a7633dc2788b850f3218fc62282af0576288c0928be317ba23841e480a90f0224c44fa8b0f18f132c66588ce308562d341748b1b16322b2424185c107c619846b0851709e2348c22f8d05169e277c1178443144e2fb468382ac959310ac5a682e9115e21a466f8b1b16322bf457d8831111a1ce44eb87e9126e1ae43a788b315922d94092876d05762c946478b8904a2351437a8b8108be341417185c500d2053c22a851f0f0e133c3c0840d156a1f1c4d48d74996301d413d89210d72120c31b85c107c619846b0851705ea13c443f8d23170a32c443088f31a0a)) (q (ReplayFast.packedGroup 6 0x36a64348b851b5134a60d78d290c0534ae69581ae9b7736ec0d74f49835e0b8c1b24f47835e12242824f4585421db42f384a296e30a843b6875516e128e615085e70259345e17a842b01521d2c68b8a39022a142251cc7d91471360617a8d810f8d36de6db82f49e870bd41b583029b870f240218799109934261e4832d1a12370a7a0c3c90086342436b4cd999b20f22670cce10791342e19680431a161132666c32d08f2370a687cd0f0659363e6c7831b0659351e0ad8243172e351a5cac15b04862e5447f8104950f2a1c131815a9a4b056c5cb8d24969b2d3431b82429b3b090c6ce8b94993b0aec03a8c9d1242049263bc2bb0f0231dc6664cff857633fc0924f3f8072180a79ec42b0152173c3dc4b2b965610aa6b2c0a90e9635943dc4daf9b5e02a2686cd0d0b0213325b5c7030999335603a8cd516d5367e4578d9f040d2d4645787c716a215d268dcd1b115d3cee457805701113ce6479820699af335c1034f37808611e436b4c2d808621fc4264d7d985a35f2553c72b133a2a9a547c72b0b322a3a79ac72b08153cce3958052978716441d08bc29e63164411a4f2f8b2209da796c59110dd2d060a687fd16812c9e0a6852f164d3cae0a686549e5305345124f27894e19140904f25894e07545934b0d894e045c5864be5894e1d945f24f23894e16f2790c4a7108d3c7e253833c9e3b0e141cc8b2697ff0e1403d8bfe9e370e140638be49e330e144204f17870a26e278ac0d510ee2f0a789c0d502aa2a3a539c0d5103229ca6edc0d50622376a788c0d513413c3e06a81929e1b03541124f0b81aa1e22784c96d01a62a9a783c96d0a722f0a782c96d11ba2a3a6ecc96d09963762781c96d04a93c064b686669dff14b41258bfe95ff14b428a8afe946f14b42028a369dfb14b40d38be49df714b43db4ef98a5a065a77bc52d12453bd629689ca9bbb0ebc0118ddc9de70ebc24b81209de30ebc3b38afe9ddf0ebc3c88a369ddb0ebc2764eeb875e078a774c3af033d3b9e1d786b29dcb0ebc25d4ee3875e10ba6f4c64305de37a2770c6430fda2a9a76fc64306ea211276ec64304ba29ca76dc64306cd3b6632188ce9daf190c3ba4ac18b360e4c5604ed58b3600645e14ed38b3616e45394ed18b3608fc6ec4ecf8b36232c6ed4ecd8b361df2765c59b05513b262cd86809d8f1db414182fe9d8b1db421b84a29d871db44c28b709593267c33283d302d1341e4cf86651a0e2b22760c7bb11b62d0275fc7bb00262c9a75ec7bb12a22ffa75dc7bb0ac22c3275cc7bb05322bfa75bc7bb0cb62f9275ac7bb10113ace3dd84629d631eec3394eaf945237a2756c8031bb13aae46f8dd89d53055c6ec4ea78e263762752c6eb1bb13a8e0728ac09d4307245604e9f8a562b0274ec4c3151d3a6e1d288449d33235c4224e978282376a74ac4b31bb53a4e3f18dda9d2315f46ed4e8f8b26376a746c8f914e53a2e0bb8a729d1322146ee4e8782a62d02742c32316813a0e2628b409d0302ac0904e7f90d62c9a73ec3ff17fd39ee0d58afe9cf317ec57f4e77926a2bfa73ac081146d39ce2fb8be49ce3079449b4e6f906202ba736c43702592d2e26a8b4a9cd723ac5a5c40716952d5e62a8b569a9f30ec6a74d5f985e357a660cc55198134866278d209977163c6128c550bf2028465d4d4b9876352a6e5cbdd1b952e1e62c8b8696a731545a94d4598aa35126b6cc4f1ad936e66148db89b5b31146d64c47988e158a734cc450009399e62480c49ccb31544e44e6398aa1bca730cc550d05397e62a83d89cbb316c10c4e5b989e019a72ccc4f068d30fe61f82e49caf30fc2454e55987e1eca729cc2b0d8d3946612893c9c9f30943024e4d984a215a725ca9111a1392662089409c8f30ac4074e45985600f2721cc470049390661888b49c7f31642744e3d988a132271dcc590eed38e662288009c6f31141934e35989e1a72719cc4f103938c661480969c5f313c2734e2d989e277a715cc47110d38a662380fc9c4f311c0f44e2598760f7a711cc3b13a5388661d82209c3f30ec02f4e1d985218d270dcc3b0afd28de51b84709c3331644f24e179862059270acc590c11384e62c80de9c2330ac5024e0f98560da2706cc490be9382e62789f89c1330a41784e07989e07ca702cc4f0aa1380e62783b89c0331643514dff978e20ea6fecc3f087137ee62a80f69bf3315429f4df798b6230a6facc4f0d7937ce62780329be330ec2dd4def98aa1e5a6f6caa910a537ae61289009bd32b0c3e04de79882216a5f7cbef00ed379661d86fc9bc7315402a4de19842142a6efcc250365377656189ec9b932f546e44d33961e34ca5b1cc3516c5376e54f821e9b1b30ec6c64da39876368a658cc3519612d866178b6096bb30d45ae4ceb988a33aa6d5cc591b552f9e6148be697d72bcc5f54dd997ae0fd2630cc5918c1375e62288651782149a5bdcb7b07cd37565878c0b1a65374e62a833a9ba3056c47f888c9b9f129c2e34dcd956a24ec3a0840c9b97311449d847d1445372661a806504d21622633cbe918cd34ee5b7856f1a760b8c0d74d1198621f3a5aacc3109352df6612840f059618126e2cdc507021dc43f983ed02fe06bc4b98b6f0ade299453582a116fa180a6acccdd0e3221a410585690b3e35643c382510a3e2d5422a8d11035d324e5f68c2f049e) (ReplayFast.packedGroup 6 0x3d245b8830d1d12342c6198697083a10345248b6d1ffa3d1c6948f5319b632cc0058e169d1333342d88d191b6e24ec6368abb18d22a4421e8d6317c23a9480e901b19ae156c6848fdb023e2d444ca8c5b1d1231346738b290dce36ac13e881b0bbe3bfc5fe8bf718b2251c22f830d00b6342c20e8e07081a30ac5288ffd1a0e202c4858c5f1f0230c43da860917e6126a734c2d70819297e52f8a5b1cd1385e5018e169e3f3bfc5fb8ccd1276335c5948d5116092c262728f689dff33342d88d191b6e24ec6368abb18d22a4421e8d6317c23a9480e901b19ae156c6848fdb023e2d444ca8c5b16520abc5c78eff189236b45d289db18223854373800703763c7c5844eff999a16c468c893b18da2a4421e8d6317c23a9480e8c11199a16c45488d191ac624ec80d8d091fb6047c5a88c6d087a2f84752901d18b636dc55d8c6916520abc22f8b8f1c261b9c00381bb197a3c7c66489951cc231042068a5513b62c243198dac960b242c7ab4b0996122c145d38bb11dfe2bdc7cb8ccb0d2e1aa465b501b9642335a80ecccd0b623464636901d19e22cf480d501d9522333468485b117c634646b18cf10f8a3e2280dc6b116a12ca666685b11a32358c5488c5116523f6c6844e0d823e3f6a7d8c8bf199a16c468c8d6315222f1c5968e871f0e34240d88f8918a21f14730879f19e12e4e5338a6d1a522db27b5ca931e330ef47b850199afa35c2682cb0b181e202c5bc801517223eec607880b16162de400a8c8d1eb22ca464184c1143a3ad45c68d0504e21b8464888811216150480c8ad91e323e144788f6b184a3d545f4804117253dae72c8b1b1de13c6656c8f19167e3bc278ccb1519122c4c58b8b11181e32347ac8b291e3232bc5c88eed1dd234547738ee31ed63ec462f8f8503da3db458b8b1503da15247064f6b9912395c7768ee91a2a3b9c7718be71c422ca47af8f811ed63db40f68f90a033303c6468f59165233227b5ca311ed638a2706cbe906be383480c87bf1cae3d7a80cca311ed6390a80bce13197e374a80ac5f91bc5404e2fc8e64a02307ac5b4500f99aa34b43308d0f07c6356467c8d1ea01b34a45b64d279e8e2db25cbcb9703a61b746934f7b966605444bd8f7aa017173460788e91eba354c62f50099e922dc2803cd5d1a3540166248e309f9f2f847e74e0388da380a801cdd119a9400660a8de49fff354c70e4ffd9e9232827fdc47508123fda7fcce6f002237427fbcf3f19413fc67a48ff09feb304456f4ff39a563d1c5308b6c9fe32dc47f38ec29fdf30446494fed9cda280479f8a6114713fae5178a331fd3276c7a94fe794c234a27f2cd311a35363e67b8d8f1a5a3f8e7378d589fc322b47c44fdf93622ae432984d71d4a2eec7ba4fdd8bde37627edcbe31f113f663af8a5708193f5e0508e509fab0ec47524da589e236927e9cf3919c13f4666b8f369f9f39a46d6845918853f3664f8cda9f9739bc7e04fc9936213c47888c651b5e009c5ec8eac9f8f1f0c7154fc59e060f5a7d4cfa91ab93f0e5338f4716d93f061058d5b0b3e33a47d54fbf96de3afa7deca6716da3edc5368f3f19422dbc67f8d290b3e33a27dacce719fe3ed27ddcaf315ea317a56bcabd1add29be7db8a6f14da299c56b82891e7e32846834ad79f6e29b45338fb89a0f341c56b86650cfa05a256bcad315ae2dda7dccf3f16e13ede6d48dba9f6b167c6b84fb398123d727d8c97f1f012a360b68a8d11dd3ebe604827104ca3eb67ae8c7518d53eae5338d3a98bb3d246504a7194e229bc5bd822b18b93ea655e84f11a7d3e9e7d38a6d1a513e9e5338b6c9f4b32a46c14d41988a30a46a04b4b80c612f4469899f0cca0a0c3ea86ed169535566178bed1aa931764ed806318b92e4e6148b929a0b30bc6824fa398aa357a6bacc4f1ae933165548b3d198939ae03184bd11a6267c1e98e6a9f43018c25e88d30cca01345a54f9f97aa30d41de85889ad3134c61d8d689bdb2eac395800f1bd93e765d58591142e37b27cdcbad0b221be43444e4b894e0c5c7254f99975a035446286889f2f14b449580bc9f2b2eb432180590d113e4e5d5859b0db637b26ffc7bb0d8a37fa7c8c7bb096e392a7c7c7bb0eba02f27c6cbab039e37b27c5cbab06fa37b27c4cbab037e37b27c3c7e71c953e1632f8e4a970f2f4c5c34d4d885a205c6a64b4f8e8229545a74c7997da30bc2698c789f072bd461382f6995b2bd46564f8195ea309c0914f7f95ea309c3234f7d98ae172a7bdcc5703093de65898c391235325654d8c35192934de5528d369eef2f5461a87069eeb2f5461a80649ee72f5461a83e89ee32f5461a822c9edf2f5461a85889edb315c4844f6b962630e42eb4f69986a2c3c28d4f67986a2c3c49c4f659866089a7b1cc5307513d866268b1b05013d7e6268b1b08693d765f68c2f10bd32e66178cb89eb72fb4617894495bf30bc5f68ade9eb330bc5f682ac9eaf30bc5f685229eab2c646258722987b2c5461e8b1f0529310e6218a5f135934d652c84a70aaa34d27a9c063097a234c33e8e6a97d72e9c3dd871717d53d4652c87bb077e34d260ccc371622306260acc371622305260bcc371622305a6e0caa51b813d3e5e38591025e084a5f7caa90f761c545f74f4d95520fe45f74f4b955205745f74b8590d207445c286170dc52dce4348b7303a1)))) (q (q (q (ReplayFast.packedGroup 6 0x34b46878b3f1b4940ee5278a6514c62b6c56a8deb147640ea836d06d16d241b468c8db719c636c455d8c6920ee412c673905ea09736a46dd8b8f07c631245b78adb15b235c480c859f051206941058e7b20aa39bc7948d2d1a1e40d407d89eb011a37445b58cf1183a226c606862b1b2541a66d48dbb171e0f8c67c8c4916de2b6c56c8d712032167c14481a5041639dc82a8e6f1a3a34b4687903512be023468f906919e141de83b8a93192141de68c8d63136241dc625904b1eea2eec55c8ea4a0ef34646718db120ee0dfc83c8b8f07c62b6c56c8e6f1a5a343c81a8d571cf141e6105859f1ae2339c82f50779a3236dc55d8c691b5236ec6b189b119c62e3c1f18c4916de2b6c58b8ad9162241dc83c8b8f07c62b6c56c905f19ce35c42cf820b1aae39e283cd0350bd6417c778905519ce0f1c1f58bcf1ae233ac7ba859f18b6082c72d8e6f041e34b46e8882716d541de6718db11a1e34b4737820b0b3e35c4673905ea0eb17bc835504b9a3236a46dd8d6319c636c45b78545209636a46dd89b116de41ac6508f3f1af23242825d05f19ce35c42cf820b1cde34b4687903520c717ac82a506d9892407c52d8b6f162e2c446bd86611aba0f8c67c906d1af619841f18cf920c62c647de905f1a1e339c6968e6f0416167c6b8506da0420dfc2f581a51f7a417c673906d1b5240646dd90551ae22f3c2cf820b1cde34b46878b1b167e36944d8907118d231948378f7518b6009c72d8daf0b161c2468e8c7f19d637443ce900f20960ed45c55073887a2f847525071979e3724837ca9319212e2e80f8a5b17163572836d05f19ce19841f18cf91f7a2c646878d2d1cde082c2cf8d70a0d72e6c52b8e8e97173dd46e48c691b6e31940f58d309df32ae4752505197723a3a834c3b52095418e831820b1cde34b46bd866107c633e480f8a5b1aba3ef46878b3f1b4a418c1058e6f1a5a35ec33083e319f23ef46878da91b762cfc58d905d203e296c6ae8c4916de2c5c5888ad520d2328479f905120c6082c7378d2d1af619841f18cf91f7a343c6d48dbb16de41a46508f3f13622cfc82f8ce7203e296c6ae8abb1f020a2480c904f20a63242828cc6918ca41446be828920aa03ec4f5808d1ba22dac77c8daea0a32cfc32990509f0334b46bd866107c633e47de8d0f1b5236ec58d901f14b635746248b6f162e2c4456a905501f627ac0468dd116d635bc77ccceb09220f1c77c8d151f022e2c1738f7ea0d3418c1058e6f1a5a35ec33083e319f23ef46878da91b76417480f8a5b1aba2dbc6f98d7d051241545cd8f769be726c459f904f1be5419e59f9065a0c236da831c59f20be35c46735061a0ae31b282fcb6f20b631ca82ecb6f18e635c4673905b9a5229847fe50599ade36bc82bcabb18d141565008f451d8a2b3e5308f3e9eef295c4c58e8e9be737cc7b98f7715122ee44c58e8e9be7413c4a389b114ae262c7478df317822ee45678f7518d22a2c7bc8c64a0a72a4c4498f72a0a3413c4a389b11be6186c5408c691ee63ddc6328a8b17763a92827c54506ae41366348c64a0932ad46fc4d579cde33e46248b17162232bc6ab8ceb1ba2150c4418d1f209233c2825cb13162238942508e1aa0932c4c588867b11163892823cab50dfe333a640cc811c4141165b38f58a08713c42a28d3ea08335ec2a28b68a07f339c7a4503d94d629a456d8ad514a237ac3ed903b948239aa81ccadb191e2b547d0cac9145e28cc51a8fa0a06f335c66c5035964a3f42819ca51205940c616186ff1bf940be68e8c211b4540b668c8d630e1a408c648502b99ce39bc5bf8d70a0532e3c1f18b81150e37447e5cfcb1a1d409e5358a6915b62b548118a4d204b1bdc7355023952a049c6f55021a03e2c9479c8c2ca03f2e0467b8d8f1a5a3f2a7cbc0bb0455296e7388b251b3d30c61388f569f032c5c5898e2894932c8466c4fb19f6e29b45338f3f16e13a265b485b0a03b36c42d84f798ca615147524b299c2a2c2460e8d231a4a33fa773c9db18763b9c1808cc716513b9e730870b1822242c5828387198e3b9c77980071ef139a66088f569a9b33342d8901b1a122a4468c8d6303623bfc5ef8f8908be29546a685ef1cd1353666685b1203634245488d191ac606c477f8bdf1f12047c5a88db7157631a466b89950f8a33c42ad8c511a9a194c68582cf145e36a46dd8a011842194405d901c9a9b33342d88d1918da2954666901b1a1206c42d88d191ac6117c5488bdf1f120b5c2064f799a9a3de2594cc11160940766088f59198e0c040038e611b561dcc1868f451a0d3bfe6368d189e3f333480d8d090b6234646b182af08be2a4449d8c6d087a2f847ed8f1f087a24ec5d18fd9090236b278fca5f1e3e29547344f1f999a16c468c893b18da10f46b182af1e3e3bfc5fb8ccd0b6234646db893b18da2aec6348a91087a358c5f08ea5203a335c2ad8c5b165231246d586e71aa22c1278fcdad173e276c77f8bf7199a16c468c8db7127631b455d8c69152210f46b18be11d4a407480d8cd70ab634247ed811f16a2265462d8b2918763c7c00686e716123a246be85451a1635344858b05070e32347738ef31f621c2c7bc4e8992762a4466685b11a3231b421e8d6317c23a9480e8b291b6e2aec6348cd70ab6316c78f86e71b562ee45d889db1922117c3368d7119ce) (ReplayFast.packedGroup 6 0x2b647228a6314c2299479f8d291cee3bc4736908119ce34740fe903d207235c47078c410b3e16fc10590871a3e30846d14e45986a35ec6718adb15b2391477881fd1c1d37167308c9b186140b63298b689c8b30d46bd8ce3171e0f8c67c908914022dbc56d8ad91ffa328451c8e771de2339c81c8d1d03fa35c4722859f0b7e082c8168c41184228246e2502d9af64224816507797a23dd40138b68a0ff29a45359086a0d341a483f9077205d41a680f8a5b1aba417c673904b20d241b483f90772122299c8448b6f1cde34b482e8d0f20f235f458c902105123e0483a9054a0d3082c2cf8d70a0db41fc83b909114ce41b46bd8ce31a3240bc81a905f19ce41a42e48b50a05f069480c8ce720bd41fe848906d20fe40bc82f8ce714c2298c8448adb191e3cfc7368ac92126082c2cf8d70950f343c6b890979a5a425c2cf50939cde34b483c8907204140be83f901f14b6357483b909114c2298c533906d188231248448b8116de2b6c58b8b11191e417c79f8ce71cda412c5648a4f205e424c6be905ca05f082c6ac8d231a1e24a482a8b9b1d1e312c3d4900f205e229c675875f150d425e737820aa0ff35ec671909114c241b4844905f19ce35c42cf820b1e7e41fc7369038a0ef41dc105859f20be35c46735077a122299c83b906d212e40ac810819b203e296c6ae8e6f1a5a343c59f8da513623ddc5dc906f1ee940ae83b90791a5a40ac82f5097a0ee425c80f8a5b1aba4244533906320be339c8258d711362167c1058e6f1a5a343c59f907118d241d46325077a12e35ec83b8b68a0c742248318b6ea12f424484b906d2136082c2cf905f1ae2339a81fce6d1ae240fa84dc66107c629845318a671892422456d8c8f1cde34b46878b1b20ce3cfc7368ac90f52403c5c5ce6f1882407c52d8183021e34c46a48b13162217e45b2826d195e308471050999a3e082a828c9b11532293c8288f74a12f425c6bd8ce3171e0f8c67c909114ca2984531906d188231248448b1315b62b645888c8f1e7e39dc7368d1d1592421c68f8c211c41425e105859f1ae2339c82f50819a32358c4d88a6316de2b6c6478e6d1d8a2b245cd8bcf1532293c7478f75158e2da2848d06d2112280451c90912102425c6bd866107c633e47de906d2112280451c909116de3ff46739081212e42648448a011472424484081a51afa2e2a84cd021213223f484b8d7b201e19841f1901f14b62dbc6ae8c492112280458b8b1120ba343c6be8b19167e356483382891cde3d147c080fb011a2aec6e88c6919d617246d7811b1a62303419f8c1d1e520ed470950999a5a39bc105859f1ae1425e5b78ffd19ce36c46718d191ae241a480c859f16a206941058e6f1a5a343c2e49034a12b02846ef4b8b96de3ff46b88ce6a10342045b78ffd19ce407c52d8d5d209626c48448ca120da3cfc5c5908916de328479f8ffd19ce407c52d8d5d209626c45008a39212217ac7a28d7919212e2e810819b20a63242840d089140228e4848907716d142465b7906d212240e47fe8ce721022e2c6bd8c4920ba35f484989072041424e7378d2d0cc20f8c67c8c4107823ef46878b191636396c2c5902f04de403a5c5cb6f1ffa339c6718d710b3e082c83fcb8f07c633e46208c4915b62b6473b902f04de347a848d089140228e45b78ffd212241fc6bd866107c633e480f8a5b1aba2dbc7fe8ce7209626c481c8a99186a41b46208c491cde34b47de8d0f18421ea459f8d1f1b46111c77d8e45181e2e2a848c20b0b3e35c4673508f9a624236414908b83d6413283fcb6f1ffa339c8368c4118922b6c56c8ce31ae22e3c2cf83e3041633e473b8d1d18421ea46e2cda31a3d41b68368dc520fe40f483f8a6121123cfc736503da03e296c6ae9039153240ec386904b19ce417a83fcb6f1ffa339c83f8dc520da42245008a39207239bc6968c49207a41b48448b6f140228e481c8ca1205a35ea83fc20b0b3e35c283dcbfd1c25409e3ed86f7045540f633083e319f2308454c9089140228e480f8a5b1aba2dbc7fe8ce7209626c43868ca11f7a3cfc6878a6914d640f459f90871e8a403c6078b8ba03e296c6ae8e790a92222c5c58bd120b141e66d88ce31a1d40b679f8a51205942266d48dba9b8b417c6738dc52101421e2bb865104554206105859f1ae137166e2901f14b641b46ae905f19ce412c3868c4915b62b546bd8ce3171e40641f18cf9210240e4610908714c6299481d8a9d16a230246d98e6b0aee422468f5087a0da40e46bd8b6f210e32826e2c6611b8a0f8c67c8fbc9b8b39bc696901f14b641b46ae905f19ce412c430870d18922dbc82e8d0f1afa338c6e290671b5236ec50090791b5236ec80f8a5b20da3574673904b0e1a298479f8e6d207240ec54a8c90a0f3328451c8f3f207229a483c90390e1a2dbc4949055204e324283cd02120f24154605907b04563084328907f201d42262a48e78a10f36a46dd90331e7d42165b78adb15aa24a479f905514d229ac812c7db2049420e2fc8e56a10336a46dd8a011cda28e45308f3ea0ff39e44458c510a9234c454e8ab51bf241f61d888891add41ee673904b203e296c1068c210aee403c73c85491a622a743868a511bd539e65898b11208a38926abc6ff1bf541e68369039204e3242825d01f14b6358c7d48d191ae235ec2cf820b1cde)) (q (ReplayFast.packedGroup 6 0x3a7284dca9518821c2c6f587cd1a912d765b78ce71ff942a66ab8d48a143302469950719afe34ca857c5490fbe39e2722d01f14b63914857907120be339c6ae902b2096428482e81a5215240845cd8f76a0c735c42cf820b1cde34b46878b3f209941a66b8859f041639bc6968d0f167e42b2850d0a1203e296c8578a6720e2417c6738a871a62357482589b1046e40ac5328a631c8a41a454d906317362f3c5218b5d1eea3084115902101fe07ac05d837f1ade426c8075063a0e2417c673902b1c8a418c6c69020a137304484d4d8da15e41c482f8ce7203e296c6ae903d209626c48508f7717822ee45ae8f751a622a2c7bc8c6ca05f0ec45b450719af634646b190af20e241d45b45071a0be339c6bd8d191ac626c48508b51215e391483190a9206a40647bb8bb916b9428683490af21422e6c5318a6520e2407c52d8d5d209608dc817902b0cc20f8c5338e45162e2c447bb906b0ebe4084625837f034a41745e78a43184208ac05d900f0a9241146c68bf517ee0c4c63f8e3d205237447f1507199ce417a850d0af205e391482f8ce72152417480f8a5b1aba418c8159021207a412c4d88f7717723dd45498c909b3b36746a48fe2a07b299c84ecd710b3e082c7378d2d213a343a817d0af1af634646b1902f207a2e6c7bb503da05e35ec68c8d63215e391482f8ce72152406482089b11eee2f045dc8f7515163de45b450a9a1122dbc1449054a05f35ec68c8d63046e42bc5328a631c8a41a481a9063205e2e6c5e78a430456294c74785ef16d142be5b78ffd19ce42bc73790a9203e296c5b78ffd19ce40f433083e319f23914850905d1f7a34b468790671a622cfc8348d5d209642246508f3f14020a247a28c09205641c48108861128e1724853900f0cf642ac1f78c911a922a5c83750aba08a222c83e90aaa15f082c2cf8d70a15b13dc1d8904ca157382c6fa861b0ca64132837c2c30dfe382c5a9906ea1532dbc8448ca11c8a40f4850905d1e7e28041448f450cc20f8c67c8fbd14d629a4851900f026e02ec11550a5811e0cfc82c50a388ae302485150a794d629a409b80bb0455428681e8b6f1ffa339c81590712042328483490a1203e296c6ae904b128e26c433083e319f242247de8f3f214e407c52d8d5d167e419c82790a4a14f343c6968e6f0416167c6b850a59a62325454085c91c1542865b790891942428479f50a38cf641b2850cb6f1ffa339c80f8a5b1aba412c4d89089140242848518a931921428e722812b207a2dbc7fe8ce7205641c48108c9119ce407c52d8d5d209626c456d8ad91126414c7b7847f0a8a2f146b781ed1eb21ba484e8eb8a1433d146bc8c90a13f0b0c2ac8e0aa13b2cfc82750719c8a2dbc7fe8ce7203e296c6ae904b20c6069482e908919423cfc4d88d7919212a1e8338a86a04b0bb45474fcb9e923b126cec66107c62e046ce8d491f952e2e0a58f010c72382c6fa861b0ca6366281ed08914022dbc81e8b8b1ffa32847a28d7b19ce35c42cf820b1cde31046718b8f07c6391481285c90ab22d446a48adb15b239dc6e79082a04b35ec68c8d63136239148449035205e3cfc6bc8c90a1072c4c58a80a1210540b65498bcf1ee92e2e6bd8d191ac6251c6718e4520d22b6c56c8b8b034a39dc81a8d51205a2da461083b113de2d446788c0920492e2e81e8d7b1a32358c4d8908914022dbc7fe8ca11e8a339c79f90191af23242812c1ed1eb140f66bd8d191ac626c4722908916de17ac144905f206a32846738f3f203241048298c90a05b40b46fa509b91164112708ccd11c213e065d1875f1d1d39167228a6514c2298c7c0908916de31cc79f8d291cda339c81c902b213639145308b6f18e634a48448f3f1cda40e45328a631f0240f4812826f19ce40ac48390210b7e2e2c105859f1ae140968129054a137417484d8907204224a48129054a13729845b78c731a52339c80f8a5b1aba412c38690891e7e39b45328a6320762a7484d8ce7203e296c6ae904b128e40ac53390691252302c8108f7713162e8c6fa8b5b20e239bc105859f1ae1426e8129054a0e3316c80f8a5b1aba19841f18d2d1ba2343c59f906718d234c463289ef1b5e07b4633813f183a046c7948e129717299c807866107c639bc6968d0f1636419c5c54d3b89523612722cf81210a40e4722826f021e241c620866107c633e48448a0116de2c4c56d8ad9162234ec815902119423ef479f900f14d229ac61090251e8a16fc71084470fca32248388e6f1ab22bfa69dcce71a7541c633083e316262c546968d491a1e2c6c72a869f187d3916842903914a2422480f8a5b16de39146738d5d20961c346508f3f20463242837c4f7209939167fe8b6ea0bb35f482e502ba0f2425c6b85085a112280451c4f819f0242146bd8d191ac642245b7902b2072241c81a8e451252415483a8c6c9c8b391480c8ce720bd40ae53090891e7e39b2849cb9b1eed3e068428f81210a298484490391e7e39b27c0ca611af634646b1870d21123cfc736903b152a3242848c33f03da40ce7b48c75186142168429035211228045b78ca1147240e44838d7b211240cc79f506d8a9241168228d8c96cf2d9c6f2502595b62b5481250859c8a42245008b6f20be328451c8ce72072421480c508183da30c2722cc351af6338c5c783e319f242245b78c7315b6) (ReplayFast.packedGroup 6 0x1ef46c650418cc20f8c67c8b811a3e3f0480750af938242ba868c54518d92d766db808f20c142d61328c6aa07735ec68c903b216a2d7480f8a5b1aba43446b19041214943465a8902f19212d966db862b20c141068588c6ca16b42d48208c90a16b4064673905ea07740ec6484cc38f1a31a285ecdd31cc22c2c85e4b4b9ece1e6c7324ba79a923352866c9ef16d140ee5ae8d7b1a32358c81d90cd16ba35ec68c8d631eee2e6c5d38f8120822d2c6718e4515b62b646618c0d1a663ae436c503b99e242c46364cc39af6338c5c783e317022dbc69190190416339c7378f491ba23b146338c13027e1244676880b1c3943366bd8b5d1a32358c8668d7b19c62b6456d8e4520822dbc7fe8ce7203230346998eb90db1433667890b118d938e65ed8f88a0832d746bd8d191ac6410471c8bbb16d2194c77c4b4b9af62d746718b8f07c634646b18e45211228045a58f771f022ee45cd8e39219a40fc763859f1afa302c1058e6f1ba2330c81d50cd96ba35ec68c8d630e1a433483b4b4b9af62d7468c8d630e1a42245008b6f194228e481c8a51120e408c79f4cc3998634ca81dcb5d1af634646b18c6719e242c463650cd920e40e271ccb5d1af634646b189b1152641047ba502f9af634646b18861164a2c8c2e4902f152e2ad46fc8cd719b22da455686531d4943263e68dea97833cfc73650b18ca62ae44f790b0a197432c6db50b197b23a92861cbd92185431e6738fcaa0df35ec83790c6972b320c26050bba07209bc83b4b5da06a35ec68c8db719222d7462d90bf16a2431c67890cb859e418285fd0bf1b6d2d766488b5d206a35ec68c8d6319c62e3c1f18f8121962d4485d8b951af6346437d8cf118da1ac48634b959ba239bc105859f1ae2339c82f50bb9af634646b18b5d21962d4455a8f8114ae40d46718b8f07c6391485d8d7b21962d446488a97172a40d4620823301ba42c4105859f1ae2339c82f50bba17612442608e2f18963a3c5e08ba72192312c6bd8d191ac62c5c5888e3918da307475286b119e143266e88e6f0416167c6b88ce720bd432e81a8b950ee635ec6488ce31c8a432c5ae8d7b1a32358c5df8c6ca197432c85d90c906022c2c73282971d092dfe5bf8d70a1974064673905e972b32445ae8a611af634646b1870d21122e548658c9116ba40d46bd90cd207643346248d7b1a32358c5ae8f8114ca298c81a8ce3171e0f8c67c82372112280456d8ad51cda40fc2cf820b1cde374437d821b07b633c47638d1f17362f4c85a8b4aa07740e454a903b21762d925cacb51172a3cfc7364b95a072060c83b503b9a32358c7c0870d19c62e3c1f190392076043c1378d49172a0f6c66a4b65830235ec67185f916ca22ec74250cda19a35ec68c8d6316ba432c81a8e4521122dbc86890bb0982433c7178c4b20d64152868d01919ce417a867cd7b19c6391456d8ad91baa3ae436c50cb96ba31046bd8d191ac61c3464890772112298479f8e6ca18b2a0c74e4b4b948602ec5a54f8194ae3e0283bd039152a40ea866cd7b1a32358c5ae8c6d177f295c6488a93153e26c42f78ab91d1e2efc5dc8e9d02323dba81dd03b20712d7681a8d7b1a322dbc5ae8ffd19ce433485b901920ee324285fc96120c141de62d8d7b1a32358c4d88db7152641dc7b98cf102160b3c63450cd9af643345a88b6f1ffa339c6b8859f041639bc6718b8f07c633e468c8d631c7a347c06e90bb088e42fc25783db19e237448628b68a17f30846d150cd8ee62dbc7fe8ce71c8a32448668b6f1ffa32846bd8c910ee6339c6718e4521122b6c56c8c211cee3cfc6d08cbd219642fa866d01921760c048648b0b1cca374c3cd8f67001a36846108b7ca19335ec6718adb15b239dc73d8da1190a394423d8f66a197432c5be90c8a19731545bc8b0b067543265858e64a18f2ad46bd8d191ac621845928b23152e335c66c88ad17b63e246fc88491d4a2da2855c741215543165ee8ab5087a430e3588ea4a18324ec6d650bf9af634646b189b11c8a2a4c44990771ede33c45e28bc9170a07b46188cc7191a0c0400a8e61217b0b2c7284e33969238ca71ecd7b16a2324454b8ab51a32358c5928b230e8242ac66b8cd9023e06c47c48ac516d142c66488d7b19c62e3c1f18cf91a32358c4308b25164639bc68f8d490dfe335c85c8cd8a13702840c08c831ca12d768448a0116de2d746508a39216a40e25aecd7b206a2d746b8859f0416338c5c783e319f234646b18861211228045b78b13164a2c445918ca114723d1481c909b18b642c45a88ab5153a060c6fc90ab18a2308468f8cd70fbe389466c8313115a33c41678ec0a13729446bd909b16a2060c71e50b7a16e36da85dcd7b19c62b6c56c8afea1732ac408f8ccea16f104c83050b5a1123cfc813ca6914d6409a859cc0920d942c66bd8d191ac626c44e68815203233c454c9076a0df1ac45b450ab9af634646b18861164a2c8c6fc8fe3823e40da71ecd7b1a32358c38690891922408c79f507ba0f6387284dca511af635c42cf820b1cde338c5c783e319f234646b1870d15b62b646488a95213638f46f5826f1842347c3ef8da315fe111a71eca951af635c42cf820b1cde34646b189b119c62e3c1f18e4516262c5461189150f7a1f346a485f91cae06044828d7f19de3754732901915222f546c6cf6f176e))) (q (q (ReplayFast.packedGroup 6 0x41a47b650af9a62163c22b8d9d208242bc00686d91aa244048818f3f1942262c52b8b5b20c62ae420681b11e723382857d03b21d2115c82090f9128e439c80f8a5b1aba39148448b6f215e29844a390e721d2407c52d8d5d207639148448a0116de163c22b8d9d20820b0c8538f451baa316c84290a4a15f3cfc650898b20d641548578dd4a20740ec673894721ce43a480f8a5b1aba42245008b6f14c20b0c8538f451816381c3299063204e202c7ac81ed1add440663f866107c62c5c5888c490a86440458c8d5919d643fa880cadb15b23ae287fcdd11cdd2e665eb8e9ca16b300485a4e4391163d627b6ca97203e2c945918dfb1bf21bfc79c8d9d19c20fbc08f90409f2f04dc7cb50f9a076417c673902b2042437c43090e721d2407c52d8d5d1c8a2b6c56c8c9121ea34c455a90f721f643e436c8d7f098241fc75c4f7f8d4e162c04885df16de422482a8bd320be339c1c4823721ce40ec3308b1315b62c9458b8ad915aa099473b8b851efe3db458c8b1b1ab2390c6b68e6f189234b45b58a131732382287ecb13162a314c37f8d9d0142395a87dca97203e2c945918c5b0d0e104c6fc9059115a3f4a87cd0e71c8a302469950f799222a5c80f8b251646037411990411b3a1bfc85c8fd2a1eb43a48738e45139a43cc36c8d7f09822b6456d8e450ee6439c4e6907f1d7143ce6048d32978302c438e81431bf943a656790e91782241c81c4e2189ee0ec46cc50af98b642943148df49b3b19841f18d9ca17715246e950858c52382a5e0cacf2072294480f8a5b1aba3244567903921122dbc82f8ce720961c345e090231fed2a1e27b83e11bf5409e31489171c1543a681d8acf207243a46208b6f18e6060c1379041204e2b3c81c818321ce407c52d9085150d409e810902b16a2339c6948ce71e92439c8138b6ea10b42dc4e68d309dc3104c6d250e9a03e296c6ae90e92096339c82f506d981241c2813d0271d8a3084605906c950f2b3c81c901f14b63574543903b159e40e413790411dc23104386903b192219841f18e4521122dbc639908514c23e0479f8d291cda42ec82090af16322c6c6ac8d211cdd42be6738a672076343c6968e6f0416167c6b85085a076421481c826f2082439c8448a0116de328479f9027215d3b868258ee0950f3104873903b1c8a407c52d8b6f18e62c4c588818304de34c48208b83150e339c7a48d29204e3b146108dd50fbe43c47104acfa11239b45679084a1e334740064d219a423742857cf45181642ba770d0e716de31cc6738f491a52409c7628c0b215d43a63868c9121122dbc5e09085207229448118f3f194134be5508aa504ad41de5db8bb51d392f068448a61178241da6c4c80b1b1141fe58c8b1b1cb1439e80f8a5b1aba439c83f8c90a1cf412c673905ea103336c5e28bd1179236bc8408cb29bb7295c5498f751ee62eec5dc810b1bb63a446cc903d95723ab284ecc4919d541fe4d8907f203e296c6ae903b20ba2a4c84e8f7717723dd481e8ce720bd42764d8907f203e296c6ae8b6f1ffa339c650903b20ba19841f18cf921123ef479f909d20a541fe80f8a5b1aba41fc8258ce720bd43be7808e92a0ff324481d907f20ba2a6c55a89b1203e296c6ae905f19ce43bc53390e71eea3dcc7ee810b20c543be67389b116de328481d905d0cc20f8c67c90891f7a3cfc8739052a0ff324483f8c41203e296c6ae903b20be339c81590df204234c48778d2f2076339c533905d152626c4722908916de2efc831810b1b923dcc5e28bcf18b6436482a4d2fa03e296c6ae903b21de298482e8a930e1a422479f8e6d2176410481d8a6719ce26c482e908916de2efc8318dc9178a2f3c8579054a1df31045b78ca12112280451c90ef2072417454989b11c8a42245b78f3f112635e48298f6f20aa316c5e290d99016341486c8d2f1eb943be81d826f208242245b78ca120ba2a4c4d88f3f112635e47b79055178a42ba83fd01f14b6357482e8b6f20fe43bc8748c90a1df412c6738ffd1922295c80f8a5b1aba34fc7d48a9b156a43b4877814b063e12fc79a8dfb1bf20f847708d99155a17bc76850ef94ae13c486b8bb91d2617bc6324fdd8bde295c5dd8bb91fba3a4a876cd3f15362f547808f0321ae3dcc6fd8bb7114a3c12875cbcf1edd43a683f901f14b6357443089b12076417454d8ab517aa19841f18cf921122dbc7de905f19ce439c8298f731eea37ec79f8bb7114a328452b8e9ca1cf07ac4149062a0ff407c52d8d5d20fe412c673905e9917322c6e950e58ebe2e8c76750e392c23692870c9612099434e5898b1121a5437e5c18a86a1bb33b4248507fa03e296c6ae903b0cc20f8c67c8fbd20be339c8158a87204234c483f8c90a1b7303c857507fa0764174549905f19ce19841f18cf91f7a2dbc84489b10e1a391483f8f3f1cda328483b8bbf0ee6418c0858dc91ee62f245e78c5b20aa308468290d919be09c45c2507fa076417454989b11c8a42245008b6f14c2224c6bc905314723dbc7a28c5b178a42bc820907f20721dcc6108d0521b2337c697c8810a8239946978e4ea1b3331c6468301002a2d5c5be8e649a7f13c40f58d3e9ef32ae47bc4d2187b6348286bc4f115363dd40f58d3e9a9f19ec6a750d583d620a46cc50d38fbe3882867c7ef1e5e38226c6cc9117aa1c344d88deb122a) (ReplayFast.packedGroup 6 0x3f0e6528fc29f6f3edc5008a671e892c5e5f48b16a03f1b643748c0b19ce407c52d8d5d2096218481590e91856375462d8df918a23db482089c11eb1441e88390e90d92422450090391cda3cfc5308a38a21b278c6a45107a1122dbc82a8c91220e2b3c81c8a51221a422480f8a5b210e41047229107210e41045679039221a43a48448b6f1c7a40ac8598f3f222642cc8448f3f21d230ac885905d18162734699800d1a3a30848695113a0421ca46504e3d959e40e45b78c7319ce34a4874847520ba302c71e4e459c8a437c6ae902b1a62412c55a818308be21846979113192243a4615879508ea408482e8c2121f6434c8788dd4a2273cfc8898183203e296c6ae904b156a21848158c9121d230ac885905d21f637540068d1d1842434a722cce720bd442e8748b6f08123282859d0e908ea42cc82e5087959e40e48449086a20f42245b790551922441c54a8a511af6338c5c783e319f234646b1910d21d230ac5b78c732216441c844826f1c8a3cfc5928b2321ba335c66c510ba21643a48448b6f1c8635ec6718d1921d230ac56d8ad9217e2e046058d331d721b625c0cd7b19c62e3c1f190e921122dbc5c0901908ea3cfc2048ca0970333e48748b6f18e62e046738d2908ea348c10590db1a3d390e81a87950e523cfc650510b96a241bc55a902f030633c481a90cb1826442c6948ce71ae2167c1058d1f22124064699800d1a3a308486950b3984242ca884c861136232448088dfb05da063c83b8f70a20f422450090391cda3cfc5308a389c7b15244e09044a21b42245b7910d192243a4615908914022dbc6bd8ce31a322e3c1f18cf91c7a35ec6718b8f07c633e4874908914022dbc8839109220e35ec6718d1921d230ac56d8ad91c86440c5ae8dd51d721b62721d089140240e47368f3f14c228e2884cec71d8a40e47a48f3f19ce1e546b890352212167a71ecb5120de40bc6789035219638f47218c411c7a35ec68c8c9116a240bc81a906f19e2432c54b8ab519c62e3c1f18cf91ac621848748c2b16de31cc5898b11061a304c88a910b1a52339c6b8859f041639bc68f89e31a921bfc6678dfb184231448088e25203241c42235115a112280481c8e6d1e7e298451c4e439d8e3b1481c8f491e7e339c23a8d71203230842cf8c0d1a66082c0068d1f1aa2390a886cacf207241546488a511882422480f8a5b16de31cc8869041222a44348208c91152a31048748c2b203e296c3ca847520ba302c8879079204235744f18d9d20be339c86f904b1a62218455a90fb0dfe34cc6678c21001a314488851159e7e34a467390df1aba40ac825845f222a339c81590e916de26a48108729194144566988ab51a5e444c673901f14b63574825886119222a5462088cd13c6367437f8ccf184231446078e78a22741ac81051119aa23d6283cd0791a5a39bc105859f1ae2339c82f510fa1d21e544d4902120f234b4737820b0b3e35c4673905ea21b4224843ce451e7e2dbc6508a6314ca421a885cc1321d230ac56d8ad9221634cc75c86d8a21743a423a901919ce417a881cd7b19c62e3c1f18cf921d22dbc63991031af6338c5c783e319f243a45c0879508ea40d48848d22a20734a46738d712032167c26b820b206a26a468f510993524262883d08914022dbc8838d7b1a32338c8748c2b15b62b648848b5d1baa3ae436c5109a11244247a48f3f19ce440c80c51099cda40e46208b251646437466b8cd8a20f3b1c76290391c8a3cfa882ca471be142163e290a7956e3e22881d089140229848748475147240e2841c93b1eff2ae421e840c9c8b29ac72250dd94a235ec68c8d6308be43a45b78ab70362103453d8ca0962f43a46158b171622086c70e90dd19d539165349086a1eb130472c50f7988243da87cc80b1eb140ee55b8fdaa1cf407c52d8d191a621dcc81050e9a1d2407c52d90e7207643e482f8ce72056437c87a90210b92107469890a3208143d681d90f920be339c86f901f14b643d469888991b3a1d048208c4121d2391433d8f7f001a36848414f7fa07643e482f8ce721be407c52d90f51a621d0482090e721d23024620867b208a222c72288991b3a368c6ae904b1a6631ac6588c5b20b23dfc0508da11c9d368e19987df1b46111c64190838142393a87cd01f14b6357487c904b19ce417a834c427123238847818dfa9edb407c5928b231fa7047c7e950af9c66364a87cd01f14b6357481d866107c633e487c8fbd20be339c81590df215e34c4648906b956a218480f8b2516462a5c54390630ca63f5479c8bdf19c142be857903b0cc20f8c67c8fbd20be2dbc84490f9128e43a480f8a5b1aba439c7228c9120d640ec87490e71eda40ec87490af21f219841f18cf91f7a417c834800d1b9e420c6ce8d510db244048814f6da1464102835cf3f1942298c532898b1eee41ac5d88bb9174241541158c0b1eda1b6485390e71816324481d8e45220237d462d90d8a14f428c8204f6d99ce19b48798c6b214a30cc13290b1170a418c4c38a031b2141a65308c9119ce40ec4a390e721d2407c52d8d5d1c8a42245008b6f21e6316c85290b120c6186c7059027189202348208f4518160ccc6358da308f6111c6418e4ea15f40ec82f8ce721be40ac33083e319f23ef45b7908921f221844a3845f21d2407c52d8d5d164a2c8c64890af156a)) (q (ReplayFast.packedGroup 6 0x29545d4866107c6389c5b589111ba233146708cc9156e38f454787bd1b8d28de10a83c7027628dc5b589111ba22fa471b8bf7183a401472e90131a91455e62484570bd60a2439287b11a5a0f8c248873122ae312461d8d2d07c61b8400a81d71c4e2dac4888dd117d2331471b8b2717ee2fec5fc8bf30e9a0bcc78b51579bbe2c2c8ab898d0602124461d8be9198a38dc73f8c1d0892397473251579ba224448ab4e03971615644088d491c0604745b58e55030228de4de87c3146d36b600a8c83191a32e40ca8dac9b3f35740ca8d9ea2cb34b41f1811d0f8635245b580b122c9427622b80bb201d427e84f8d48a2df309c427916e965b31244f5914f0f862daa581c4570ede17347d986e918fe35446468c0917da114c5878ad318562c0c7c38b2d16b62cbc1328cb5175a146473e8e09213a2faa8b7cb6b0f863bba8b6cc4909be38244278b6aa227444c6a4516ba00e30b25ffc0151ae92cc61ab854516553c5e78b8caf1c3e3794598810317fd2cc611e8b31182945a655a85c91bf540160a5855922c62e2c6139004a2cf356c7e64f1d98123c728b2c07d1dbd2b966638c8d229e00545728ddea2c702c41618ede96b72fb4334845707de324c2e686e9070e323475d8ce51dd63e1c2d98b211ec535d63d88e4ea21b061c6019110a2a7454c886915314ca19841f18cf919fe167c88e8d071aea167c6b8911d19ce299468387db1fe144368788e6f224234b2854cc5b1be935d66078db2a227047472a515d823a365289dc1670fbe2f9a8b0cc0920f232347085153a2a639bc696912122c219841f18cf91f79458651691531cde19841f18cf919fe167c88e8d0716da35c46738d2922c230843288a3f147a347c6488c0f1a5a343c67b8e711e7619841f18cf919fe167c6b88ce715fa447457d8feb16ee36945168d0714aa329454a913b181e34b46878cf71ce23cec33083e319f233fc2cf8d7119ce2bf488e8afb1fd62ddc6d28b1b163228b46838ca50d2a1c14780915d0e0a3c0c34a8a2d1a5a19841f18cf919fe167c88e8d07024e2a546078cf71ce23cec57e8afb1fd62ddc6d28b1b163229548898d7518f2374400680910b1642a461587951a662d2462d89cd0fbe36046b68ab51bf61bfc88650a993b23b243828f03181e2fb46968cf71ce23cec7a18da5163a2c6c58c8afd0cc20f8c88c8f7f191a2cac4b890a91e1a027434a84a91b8e186c5ad8e071f8e24445b550a996921f7c4948d6d1c6a321c4d489e318b62a448548d80a2bb348c898905318b643546c08c790b16456c5a487df1352396a89dd13b181e2fb457e866107c633e467f859f223a2bec7f58b77145a341c52a8d7518f2408c40d800d18561e546998b49139a1f7c5f38ae715d243746638c8d088e321c7c3802d165e389289dcd232262408c89d8c41120e060c6a48b491b0204743ef854922b945862cf8d7119ce44745168d070fb63fc28afc11d04d639528aed14f198e2b7a8adc3570a8a36628acc7df125238b28abcb6b137a3f1a8aac46d1222381a6bacc0b19ee39c479d8b191882241c0c18b490fbe35d46c0511391d2303c5f48c7119b619844638c79103636e47188c2b125219dc5a491131965454e6ad8fcca2a3331c8a7c4471c3e35a46d6c02d1cfd345e4838dea98f3354463c8adf005a3c925adcf0d013a27647668c490cb236145ad8dad1a2d3c76635800d142a354463c8adf005a3c728a6cbd514aa2ea455a87a118c612fc7b9514b952a224c8a4c4751edd451e6ad91029d0f323474351459ab6440a6d8cdb119c6343c6968e6f21e2356c7e6514395723a7289dc10f093237aa602cc05227545066058cb0a27f064489ec027209944ee33b8c5ea27311d4811513798122b7a645c8151916396a89ac7950e523fda870cabf157a4382899cae91c493c2612982c7201942e678190b91e1144c623a8409201944be2fc8a30a25b11246f1511397d2049c3d78dc71c6205d45b581cb08da3b7a6e3cc27137a3b7c2368b6a9a272fa4614821b1aa942d66388cdb196632d485a8d13142a2fc46e39112a2571e54394900c9f073b8c6de8f829933326483f512981ea02147fb512794623522892cf3f12ae32825a4cb3f1b4a3d7e67b8c2d1aba346a843c3bd210e3e7a713cee91a2a26f43e18e2b20e2389c5a48f5ea247312469683e306aa150c5b58dd1137a2fa47184d1797ba345a890c66107c633e488f8d0f15f62bf46c18feb223a33fc2cf4feb9fd628d4654511f9f4e339c6b88cff0b3d4476639911d14c235c46738d28a23b35c46738c5ca23733a47fe51198b9a41e2652cca518e1384644e8a151c2140c631e90309c2338446355079981241e271ec9e71c79445e6b18d189c2f2f2c1bc8e16a0f341e47d951119eba41e617e8f569f072d5468880ad1f05443e63280271b5d2e066ad8b811d853e3e0ff8e9ca1e329846ad90f0a22719dc8894d139816099433b8c6b1a26317a5d6cbad1f1d41c608e826b1ddd3f367e68e44a22b3294722510398e62e067e68f469c8723a42e68b60a1bb23a45b050f1994a34aa735c9db1cd5434e5f4821b1c39442e5e48f9ea2270d346884c99939a1a1c64c50b3985a16c479c8b211b8538f61798eee9bff37fc75e4e459e8e2db26c4cc0f1b11421e3778f70971b1c946078b8ca1132f146494feb9fd632a2683cfeb1a0d) (ReplayFast.packedGroup 6 0x39bc696866107c633e467f859f223a380c8a98b6d1ae2339c694914d1a5a343c67b8e711e763d0c2cf8b1b16321c946528a550cc20f8c3d890891a5a343c58d8b190e4a19841f18c0b216a310c39287df01ba3e8a621d00f188614743d78c0b186a313c6968cf71ce23cec7a18da50e4a30a452a8c25188208cc3b98d491b0202c437f8ab5152e17346498d13191a35446e88a151036375462d85c31f8a42e46fd8be7087a12943118c271656391c38e8ede988735d400a8c8d192542266918a9311262e5480790891a5a33dc7388f3b1e8636943928c4104661dcc6a48d81181e324c6a8881b21a63744621882922d9310e5d28ab50dfe14744498a9314aa3f1485c8dfb087a00ec0dc894b0b5a2cac7888bc11ee227cc1228bbb1886361a844cd750dc200540eb8c831912323479584c1211238b483f830d0682086c62d8d4316d637447b8912f02960c7c6a48edb1e6607ec122908317822caa8a6d1671cde34b46878b6d0cc20f8c67c8cff0b3e35c46738d2919ee39c479d8f431b4a454c88e8e031e5e45946528b49229a459c7378d2d16da19841f18cf919fe167c6b88ce71a52454c88e8e031e5e45945f68c0b161e39bc6968d0f169233dc7388f3b1e8636943928ad30cc20f8c67c8cff0b3e447452a87b1171a17347d790b519262c2c3d786e9070e331c6468d51175a32247768391131a005450a881b1aea37546358c4118b61e6c8b1900f0a3a448c6f3833f0b1e204c6a482c320d237445f4900b1cfa26f45748c1f1efa3a0473f514d9a463c245989053063e3cd40a588931a5a343c67b8e711e7619841f1914d1b022ffc62084570b1e2e2c8078d490a8602c46e88dc71bd12ffe3d8814b0e4a34b41f18d750dc200546448b91225e35242ac80b11716371c6248be6a2db07ac5954b958e4a1f7c5ca4de997d2402a897cb1f163644ba834c4f1095241a47028b2b1e7a041c0a189871bd1379e7588b1f1636379c6fb8d9515d2029c8058be71f7e2ff45f4866b18322fba8b1cc411cde29546dc845707de37447fc8d811a9212a484eca971f8941a655c8f7f17c23ccc7544fc5956a1bfc2068fc51bf53cbe8b291671cde34b433083e319f233fc2cf911d1c0632948a98f2f0cc20f8c67c8fbc9e5f343c58c8b1b16da36946b88ce71a523fc45ce824f1e5e39bc6968d0f049e41a433083e319f233fc2cf80f50cc20f8c67c8e6f1a5a31c41278cf71ce23cec66d85cd18123ebc7d98cb3191a1ebc28c8015142a35d46998c41213a316c6c08ab5152e02ec68f83ef1a921bfc8b186231bf541a65a48c0920d232346494f2f9a462f3c43e8d790fde02ec7978d1f22da34b467b8e711b4a35e418f8f351b3e21f44498f3b1e862cc42e6914d19723604646845717fd45b65a4916d172b03747168b951ae941a600a8d7501ba02ec8074fa39aea2e546b65165a2ce39bc696866107c633e467f859f223a380c8b28c90a123303c6494e038cc20f8c67c8fbd1a1e2bec57e8d539fd62dda8b2cc2b22ce39bc6968ca519ee39c433083e319f233fc2cf915322ca1c941448fbd0bd6348c5b68d0f169236946b88ce71e7634a47a18b3120a6354c696866107c633e467b8e711e7630ac67f8ca50512348c4499053063e3cd48a68d811aba346c2e68e029aa7403c20e8b8b0b9a303c6a98cdea2cb19841f18cf91f7a454c3d88c2b22ce39bc6968ca519ee39c433083e319f233fc2cf8b6d1b4a35c46738d291fe22e748b28e6f1a5a343c67b8e711e7619841f18cf91b4a1ec461581a51692424454b87ff1b02093c2e68c091f660e1c6638c8d002a42746ef8b0b198202ec62d8d1f165a45bc7d18d490ab20b0c8b181071c1542467378d2d1a1e06945a48b9d19ee39c479d8f430cc20f8c67c8cff0b3e31c466d8da5163e2c6c3d88c2b09e242447378d2d161e33dc7388f3b18e2336c6d2866107c61dbc2e68c091f66323450a9069176a2f2c65a8f6918b63c0c2298c4114aa2ea422b83ef16b636046a48a83156a1bfc63189591bf53c0e05d900ea0d31dbc7378d2d1a1e31c43308c2b163a33dc6d28cdb1ce23cec0d28b490b9a3ecc6468a150dd230245f6845318822c3c5ce8f43163229545d483e319f202ec68f845707de36046a48ab505861bfc8348b031d762a0c27a8f6918b637ec31189591e06318c31c8bd71c162cac194897122c5424612785cd18123ecc1c38cc7191a339400a8a151bbe2c045858a3f0176347c596916f21223ecc1c38c89084e3c3c619879b22c6449a787cf0f013a3ecc6468a15070e33946048f690b66316c6298d5f156a17248344d5f9b02357c84f50919c122ed45e58bd3196632d47b485b318b6314c8488a5517522ad42e48dfb0c4625647818ed91db63b2463186390b5e1ef47058dc1026240c2848cd8121223cf455d8d64a2cb348c12785cd0176347c6cf8cb9191a2274729837f1af21fbc797814b11262f3c6968cf71ce219848b68d9f19720e1c663916f22ca453a6a9cd53224545365498ab50b9245341768dfaa2af3a8c329903c9c07115c33083e319f233fc6968ca50512348c61590531e0218e47de8d0f163e2c6c39287b11c06115c33083e319f233fc6968ca50512348c6159053063e052c4498fbd1a1e2c7458d8b1915262f542f587250f6231248ab8c8319da377c5858a37189230ec6158d2d19ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec68f85a7173a26c47cf8d81172a19841f18cf919fe167c88e8e031ae22d246528d5b19822c6458e8ce71fe202ec68f85cd0f62169c5ce8e6f10c236c488c8c091f5e1ba41c38cc7191a31fc7718007131a005450a8d751a6628fc62080dd08ae0fbc62d8df71a92222c6ab8cad1fc93e7e6918bcf152635e47cf8dc91a5232cc6348b6d221a2efc7bb8c8d18ca005484e8f5e9b9b3ef46874e7d97da169c5698b0f223230247d786e9070e331c6468d51175a31fc7718447000e263400a8a151aea34cc06e84571bee222c6568eb117d639f43fb8c1b182a33241798e24a13b03746ba4cad9a2615ec60e8cad19d638ec4a6848d1991355e55a8a971aad36065ca866107c633e467f859f223a380c6b88c71169232946ad8cc116322c7466d8ce71fe202ec68f85cd0f62169c5ce8b1f163639bc67b8db1185636045498a97064a1ffc6919119034a30243748387198e32346448015142a28fc7f28d1315d242746a48dcd22321ba41c38c8d002a344c6138c2b046e3a646b4807d17962dac4588cb29b9b34a45b68f7720ea30b468d8dcd18da34c26c0cc2b0cc20f8c67c8cff0b3e35c46388b4914aa2e546528d5b223a380c6608cdb19ce3fc405d8d1f173a33dc7388ba913623604615866107c633e467f859f1ae22d245ca8ca51ab644747018cc116322c746738ff10176347c5ce8e6f19ee08dc6d885b1161e44640d286e9070e331c64680151b8619845a483e319f233fc2cf8b95194a356c88e8e031ae2339c7f880bb1a3e33042d387b10b9a30ac6049119070e28fc6468a151a2a32240d28b9d1cde36c48b78e290cc22e541f18cf919fe167c88e8e03169233043d88d7118e232946ad8b19163a336c6738ff10176347c2e685a722320e1c8b78c2b18121ba463f8c8d142a0054663898d000e0c040d28b9d1cde251c11b8d6917962f4c4548cb3196a3da484f888b0af6307471d8ceb0f6a253475f509f98b619841f190591bee3d7c2a48cbb213d38a68338c7119b62c7c58e8b1b19ee218415782370cc20f8c6e88e291c122eec5e58bd31b0a32d4254843d1ebe3da46168c6518b6429468d8c691a620f8455a8dfb188222648894dc39a522db454f8f771f0245ac6e88d13184e2ba46e18c490af638245e990589b8731fc5f685a714aa2ea4675914f129a114c22b8dc31f0a2adc8624d819a462f545e78d7921d640b47cf8dc91a52046462d8cb318d23cec5b68e9d221a2efc7bb8a91156a331c63283011ebe36041bf90ba9b9b111c2d384570a92453c0ac8de4a13b0fbc72a4fe59a2a35c46738ff107c637447c08b6d1a5245bc6388cdb163a2c6c67b82af046e419c7148e0917762f2c5e98d85196a12a47b4916b185a42947f250c5a18a3aea689cc7f0b9a1ec42d38eef1c7a3afc60f802d129a2fbc6758b0b0f4a377a581c57b183a38da6b4d119191a2854663898d088e0e1c77186e918fe30240d28b0f185617345f687b10b4e38246248ceb129a332471e8d69032a0bcc2298b0308ae3aec35784f51d023da46fb87b5091a32b2714ccf7189203ec41382cd22d62dac82c87c31c52123467a50919a46255c6bc900c998319841f18cf919fe167c88e8a2d1a0e35c467387db1fe12e566968e6f1ab643c47e6507182ce41c41c390dca1932a5408790c89e5f309c7044b49969219841f18cf919fe167c7978b95198232425cad0f11cde34b488e8e02969344846968e6f18de32ac8a391539fd6360a660ccc11e5e19841f18cf919fe454c8788a671cde34b46878d8f1ce23cec6d28b1b163229846958cdb193e1c9433083e3169217ac5ca900f212214742f5872514aa302c2e68c931a2632346e88015142a1d7c6ba8dd5188208cc3b98c5b1a9242746c050919a464244549851d0bd6299c6c78e711e761c9452a8c4104661dcc6a48d81181e324c6a8881b21a637443af8dcd1f8a435419c50919aea005464690909693299c7378d2d1a1e363c7388f3b1e86167c88e8d7119ce29846958cdb193e2e8452a8b491316456c5988e6f1a5a343c5a487b11b1e39c479d8f431b4a1c9452a866107c6302c5c68c931f5a2c2c3748387198e32346a8879b19120e444c68015142a206c6ba8dd51882316c8b1900f1bce1474891858f067e35245958f33081a2adc5534b319a463c245988ecf097e376a595c2db1c0a1e345958d6515722f64754515b9316299c61582891d9e3a4469184bf22b6376a660cf2f0cc20f8c67c8cff0b3e454c66090f11ae2339c7f88c910cc20f8c67c8a671b1e343c1278e711b4a2cb433083e319f2299c6c78d0f19fe167c1278e711e763d0c6d28e6f163a2c64652911d174229545d48a2f185638845a481a506fe348c7cd84bf0b9a02ec8728d1f1ba2367c1ed8cb90dd2331c63f844719d635a44a68fbe965b2cb40428e20965b2d242e680bb1a3e03746cf8b2c99833cbc6968e6f21e12cb66ba8c7b197138863d8866107c633e45338d8f1a1e33fc1278e711e763d0c6d28e6f194a2e8454f8a55175228bc4c58e951d9e3a4405d8e21097e121468f8d811f36115c6918c0922320e1c6638c8d19122cb400a912f1bbe35245858559215233027d6c24f0b9a30247d64f9b95262f3c54f8dc9205a442c59585ef158a3a5c7cd8bc29c433cd455a8a970b9238848128dfa9e5f324433083e319f23ef4797916522ce) (ReplayFast.packedGroup 6 0x3cd46fc4fd3992221846988ab50e823f4c54b8b5f1bf231a479c8c6519c22b140d88f889a27304482c4cc3a162382c6618c64a1172a6c6e4908b1ee939265e789b1152635e479f8ca112ae41d46e4904ca24b21f48924dc59806371278ccbc91e31362e5288d8a9b9b1e7c6d25147935234c2658c00d19612e565ca8b3f228e343c33083e319f2447a843cbc9210d451e6968e6f21e2356c7e65121887a3f3a877d0ef1edd2e565ca91211a5a39bc6378cab1b06451c7f54b4995722b1c2064ca5848a37f2701cab71d394476549910a972b2e5464851618b9a09948b04b958cc20f8c67c8cff0b3e2e5488e8e0315a632946ad8e6f169203844d88dcd1c921c945f68c0f1a26330458c8b1b18e2336c3d885cd19262e343748387198e32346a88d3916022c2c5838eb119ca36f47728eeb1dda130400a881b1aea39c486980dd04661dcc6e88ff91832347c6a48e7519662eb47b28725181e1ec42e68c930dd234e45c68b0b070e36f47768d51103639d464680151aea310450a8c291f5a37543cd85c30d0e35545f38bfd137a2ba45b58f7d031609146f88c5117de3ad27b2cd231eca2a4c1de8bc90b663dc47b18c5b16422ce471a8eef061a37fa738ce49172a19841f18cf919fe167c88e8e031b9a303c6528d131926354440d83871dda36f43748eb1171a2c2c69c85cd0f6233046b88ce718e2336c3928b49136239c46918a931b623d7c784910b1966301473a8be918313d7e33083e319f22e546528d5b169237347248d1319fe167c88e8e03198239c46918db11a3e147452a8a93181e324c6a8881b191a00541c38eed1dca36f46728b8d16162c0469c86e90b9a31c466d87251cde33dc22f89b11ebe30b48338d1b227e1c946ba8c411d621ec46228f7f183231946348e7519663d945e485b316c620a40c88d3120b22df42248bf11d7d44fe6e88be9180a3874659813f077a2f2482c913f1ee137fe1af8dfe97e3306c5f74e758cee30145f38e7517fa2fc47208f7b16762fbc75f4db194aa2a4c33083e319f233fc2cf911d1c061c946078c93191a00546ba8c411aa2206c6b88ce714ea30bc6128c29194a356c7378cf71456218422f8c3b1b7236c422b83ef1ba23fe47848d491efe378461681d920ce346c6cc8d3102862ad44148dfa9ce31c946078c93191a00546ba8c411aa2206c50a8cc7131a0e441c38eed19122e345838b0b0dd217343d88bed15a632946ad8e6f19ee39c433083e319f233fc2cf911d14aa42d47d78fad1baa2eb4619879b18b6379c6078c93191a28546ea87251f5e00546ba8d511036331c4c68007088e0e1c77686e91d6236e422b8df7111619645f38e1d137a2ba45fe8e251c7630545908d769bcf347c6f3851d0b1e204c19f8d49211e448c60f851d14aa251c157845f174a3dfc2548dcb1c0a3cec7a1878d1e79307e6e88be918be3af44de8ae9183e3df475a508f98aa316c67b838908be19841f18f5f20ce42945e6908f17d237447bf847d17ba45ac6328acd1c01423e5e68c5f1c3a3af44de8c49178e423c5b54eb59de6332279ecc691e792b365668c68a11f1d647004cc18cc20f8c67c8fbd1a1d344e6e68c0f1c922e5433083e319f233fc2cf911d1c061c946528d5b1cde33dc7388b49136230ac14485eb1a462a4c8858c7119b63cec6598677030e337c6a8881b1a2619841f18cf9172a32946ad8b491b9a392461585eb1f7a33fc1448d230b3e44747018c0f1a1e26c4549910b18e2336c659818719be1ba46468387198e354440d8db11a3e147439286770f623bbc61c80150602295473782af174a3e04660889320a63dbc5dd8bd1211e448c69d508f98b633dc33083e31ebe30b483390591a36423c3bc845f18823dfc6328c69178220a46a4858f1a61423e6ef8b0b20e2374c8474d139ba22fa4718813f227a3d7c51e8f771982414c23f854506ae31a479e8f42a27b41645e88f751b9244f2838c9f5123e3afa6d8c66107c633e467f859f223a380c39289b11526442c6878c7119b632cc0c38cdf070e19dc3d88eef1872323400a86e914aa2c7458c8c2f184a30a46528d5b1cde33dc5158db1187641c46898e3d1a9237447fc8cc91f0237845548cc10a6a3ad42ac90b29d6b1de422f8f7f17822b02660cb6d19d234a2724c66107c633e467f859f223a28b46838ca51ab6392433083e319f233fc2cf8b95223a28b46838dcd1c062b4c5688ca51ab639bc67b8a551692218422f870d02ce33045f68c0f0b9a2d843748387198e32346a88eb51912111c1c884c1142a206c6dc8dd11ff236cc75c8f5516da2c6c58f8d7119ce34a48af84750f2a026c53f8a7d1a463dfc85a8f1d1a66321c23d879b18b645746a48d571f0e4564833916aa2bf43248118d491882457a724c6511a3d45ae62d916b185a319468d8c691a62050c8528eaf930e3aba7c3c4db1f0e39240168b2f02ce2334899913a9983167c88e8e0302ce2a545698ad11cde2954386866107c630ac8648d49023a09ac2e68b610dd20e1c6448eb916362c7c72a8d711882339c51dd0231bd634a451d8b6c9b9b2e5433083e319f2373433083e319f22e546528d5b169233fc2cf8d7119ce3fc405d8d1f163a2c64660911d1c0626c46c08f9f1cfa42427cfcd810cc20f8c67c8cff0b3e35c46388b49172a32946ad911d1c06330466d8ce71fe2)) (q (ReplayFast.packedGroup 6 0x3bf46578b7ca27f296c6718b951b362cfc6ae8c2d1b2e3ce4662905917b62adc6d88b391ab22bf457d913f14b62adc6ae8b39167e2c6c58c8cff193a349449d8fdb18a21f1459b9058a27f167c6b88ce71bfe28cc6548b771b062e5c7c484490f6244fc6288cc7191a0c0400a824f1ec9331658d8b19085a2cde40a8e5b0b1608bc65e8cfb1cc22cdc6d54bf19a4a347a645cb3d16362c6427d8c8a9b7f303c7ac4d6d974a00446b64c3ba0b2383659c8b3f122e42c48264c978176347a6b6cbdd110634ea7bdc67b1eb12df62d382f31c3d30b652d8c2d19c62e548338d311b6235746cb85b119ba2df479c8f7b1e6e35b462d908d192e348c7068c3b0bba36fa6b6cda9172a338c2d88f7b1e6e365c5be8f39192230b46d88b39136235b46ba8c2b034a17ac5f88d712032167c816905319fe3cfc6928f8116e12fc62ee8aa918222fc26b6ca5b19c62e546cb8b7d1e7230b48338d311b6238342cf8d71123e296c5ca8ce30b623dec79b8d9716fa3ce48338d311562324454b8c2d1b622ce44308d591cde2c7c58d8afd15f6339c6ff8c11160a28cc65483871aa232345bb8d831912162c00a87b1172e35b408f8def1bf23f6c6298839188228c46a34d6d94b6324454b8db11aba2ce44308d59167e2c6c58c8d1f1a4a41cc6328c6907c237ec6208d6d1c5a331472d8c2b16d538365588b3919fe3274692893b1c193dee52d8ce3172a365c5be8f3920ce34c45588aa9185a36c459c845f1ab22bf457d8e410b3e35c46738dff146632a46c18c11123e2fc45cb8f7b023e347c2e48a551a4a12a42064f7b94b62cfc6ae90ad19222a5c59c88610b9237e2720ca5b167e35748568c91152e2ce44308cff1a4a17248398a8720992fc657e8afb19ce37fc582867b146632a43748cc716ee3ac422382f3182a38925becce31b362e5260bcb0b1bbd35d606e8b1b16322bf457d8e2d0b1636845f285a71ae936fe52d8c2d20ce34c46ae8cdd16362c6462d8c97211a348c64e80dd0cf6304472d8dbf1eb1423659f908c992f2c6c58c81a5146a325c71a4c2d94b6338c5ca8d5d167e41646cd8d4594b6419c6988c91152e357459c8861167e2ac45ed8fe1115a35146168b390d6221247524c2d98ca31a4729c5d507c237ba6a2c8ad15622a5c59c8861167e2d7c6a2904c96f331942ea8c689deb05ac77a4add9ca22b745bc4b339b262ccc7094db194b636c47298aa9185a1ba46ae8b3f15fa2bec60b88a717ca276c1cb913f1fde416260bca5b15fa2bec7298aa91b622c6458e8ceb182e081477e8c37185a1ba46ae8b3f227e3fbc82c513f96722f6c8538c511d6930b658e8b191d6231fc60b8cea980b06c48534f6397b64212729cce31b362e5271dccdd0b3e348c5facfad1ae2339c7844b0394b635748528b39167e32743148cc2a02b40540508215191244ba7afcf69075a3d5a794c4fb1826384a6f9cda9167226c47f88ce720323bd46f990531f713bd66d482531de93bee0b5902c9deb0b1c7dc4b6b94b6316c6ae9067167226c459f89db0f622ea41278adf191a00546ef8a591aaa2f545498f731f5a042c08c881518d23a746988ab318c9355666e8d23203232746738ae181763fc27d6cb3913622cfc7d64eb5849e32062e68cb8998b1c942f58d749f5b2a4c89e4db1972a2ce44d88ce30b622cfc58e8b1b163230ec6d88fad01ba169c6628a5b0b4e03746718d5d1b2e2ce479c82f3190230dc75a8e1f13ce111c6638cb8998b33644a68cc519d6229c08d8c7f1a3a3cac3848ae11ada355472d4db194b6338c5ca8d5d20ce2ce443085b1167e3cdc6d88c4108ae324469890ad152e2dac5588df9150e2ab46348c650ca63a925b5cce31b3536c65ca8ce30b62365c59c8b3f163a2c6457e8afb1b62296c2d38b9519c616c46cb8b3f16d630dc4a68cd90f62401c79c906705e6279c75a8e1f088e0c4c0658ef519063bec63f8cef1e5235d46ef8b0116163d7c58e8b19183a2c0c5fa8be91c2638ec72987691ec53d7e82c8fe1225a34c26d8ceb717ca39cc37483130ae6148425588a719d630dc4a68cd9164e401c75a8e5d20b230745818bf51c762cec6108e1e9cbb296c8338b39167e31647f08d310892398472e8c09160937fe82d8c729673296c59f8da51ab93d8e59b85b29fc32ac45ed8fe09d6b296c8338b3f18a217743a690591a622f6c5588f8896d72e546cb8ce319020bcc79c4d558d6e350a6abc8991aad3eb66d480dd16362c6457e8afb1d6e2ddc3848feb1c5a35b472d8c73185617ac62d9055192240b46be90192236339c7f34f659bbe2c2c6f14c81963a2c646408cea946b30343438d329f871b9c7094d079b6a341a81fd03f20713f066668d190b613f368788d5b1f99346e8158ce720bd338667b8d97172a2c8c6704a5b99ee296c5ca8d1b1b2d363e6d48fec9b7728046d4cda91b7533de67b8d2d1cde363c7e08fc2946728cc51789db146a3d4a8a9cc6f1956454a8b0cce722c22e125f7cbef0a412d9e17984d320f206545b34fb594ca3ed462e4e75993e33fc6914ff99156335a738cf411e6e3bae5908cd6a1eb320c87a4eaf82861e347574ff7858e094c7fb5073957241ca772cab9158a3e4a583c4f1221d2e366d78bdd18ca443c21e903c99833da43cd8e60998715644a38c5b1986429286bcab515361d0486b8d3f063e) (ReplayFast.packedGroup 6 0x2c6c58c8c4718b642b48468f37203206946538a5b172a338c2d8906721ea34c459f8d5d215a3cdc8469019034a316c6b8859f19fe2c6c58c8afd15f631043a088991cb232745a6858b014236845f285a71c9d329e6678c530dfe2d3411980a11cb2329c5184e419c823cda7d6cce3172a35146cd4ccb823e366a623ca5b19c62e548338d31156a324454b8d5d167221842d88b3f1bf21d042e48d9b193a3cdc6a284af20b13d365f18ab110aa047c7c44b798d622de287aca5b1b522bec57e90f516ee3fac6718eb70e7e35c42cf8cff19f230b46248b951aba2ce44a385b1167e3d346238b4d1996296c6d48f4d1ae2167c6488afb15fa43d45bb8feb1d6e15cc3848e7319fe30b46ae8b3913622cfc58d8b191f5a2e546cb881515ba374c7308b3d08922c9a7d6d0591f5a396462d89cd20322f447248b6320aa31a410d8c6520e63492665cf371996156470590590af619643458d2520aa3434254912910e6381a665ca5b1b5235c42cf8c9d19fe2bf457d90f51d6e1cfc7a68c47169a32445bb8feb0ae61b646658c2d172a35746cb8b39167e107488d841d19f2312459c8947167e38348588c6518d21e3489f8dbb1b5210746248b39128e1de40a1878d1c0a409c4c59129194944fe89f8e04a237416456e911b027e41548948e4920322c0c6068cc09c1736a42ac8c491672251c59f8e0d21623194634878d1c16381489484a920aa231c692513f89523492623c0a1225d3d3652d8dbb1b52338c6b8859f19222bec57e90f516ee3fac67f8cf9185a31245ca8d5d1672251c3bc85b1167e31043b984570b1e3cdc64e8b4d1e9a296c6d48ce31ae2167c67f858f169a115c64e8b950b621dcc79b8c4119222bec57e90f516ee3fac75b8521199633e46168c491aba365c59c89470c162cfc56e911b027e23dc60e90551a1a44a47248873048a382c80c8e0718b630344c58e151942315c79f884f188d3d3682c8e0d2162319463481430f1a381481384a9131644a46928ca599423d1479f817501623294686511b972a365c56e832b19c616c46928c192236336459e8c1b1e9943d652d8ce31ae2167c67f8c2d172a35742d889db21ea31043b984570b1e3cdc64e8b4d1c72366a87ad0f5192138e652a8b39017614746488cf918920abc22f8b3f156e2d2c2068d251316194c6328c6902861e3471c8da916721de409f88f716e2343479f80b1194938e682c87c51c7143d652d89db14aa2e5467185b121ea3cdc5d48d710b3e33fc6168d5d1b2e2ce41578b3f227e296c3d889db14aa2e5467185b121ea3cdc5d48d710b3e33fc6168c491aba365c59c82af1362316456e8b7d18b626bc85290191df6450c5dd8bb9202a2a4c5ea8a5517522ce44d88ab71d3a04646108f7318563bd460b8e4ea02b336459e9015169a15646f9813f1a4a004469d4b7d972a365c6718add1e7211247308b7d060144fe82c910f1ada4064692913f19c62e546cb8b211e7144fe66c8bdb072e429c79c87c513ce32740ac8b6696970e5c5d284a917c6361260bc015191a43e256ecce315b943d652d8d5d19221ec487a8815184207b47f78cc7191a0c0400a8c171ba543d64ed8a5517522c6c58c8fad221e40644e690f51cb22c2c2c584c1197a35fc5a5510f967e41645e89143032231a4887514395262f5459c89b1167e2d8c7b88c690232450c6324db18c9e380256ec42d1e7143d658d8b1921ea2b727d6cc2b034a3eb480c4c2d94b630b46d88ce3172a357459c877908be16c46ac8e6f167e2c7458d8afd15f644fc620877308ae163c79b8c9115ca3e945908cd9156e297c0d8911b1ba234946a38cff0b3e35c46738dff146632a45bb8d8314aa02ec2068ff11316194c75a8b6d18ca0e1c6948c691a2a186c0588bc10286329461c8d0d137a38aa7d2cb9519c63ce46cb511b94b636a40d88ab71aba2ce4157845f167e2bf457d8be30952150c7ed840d1b0a1f1452a8b9f20b2276c6c18eb71fd61ba482a8c1321f1297e55b8b39055e117c6ac8afd15f6347c64e8d250b3e2f8c2548a1914be10347ec8a5522363e92572cce3172a365c79c8a5b18a2338c6ae8b390b62356459f8b21085a336482c8ab715c944fe52d8c2d1b62338c5ca8d5d1b2e2ce46ac8b3f1b363ce455b913f18a21d342168ae520b144fe5ca8ce31b2e3ce46168449227e338c5ca8d971e72366c6168db11cba296c6d48b9519c616c489f8f371b362aa46cb8f39185a36c46ae8b3913622cfc57e8afb1dfa39846f18c5b1616324463e82f311563adc5bb8ccb06263fac1958dff182a339c7118d710666167c82a8cff22523bec6928b4d203203ec6614c7d9b622bf457d8c7d1d6e332c189832b182a386a72ece5d1bea2c2c3d8824f1aea3ad26facc2d1bc60c046638eb49cbb296c6d48b9519c616c479b8d5d1672251c57e8afb1d6e2ddc374857309563fac7308dff18b6339c6b8859f19fe3274692893b083a150c2548e5d1bea42947fb901895cb2f6c7c48c0514322fc26bacc7b1bbd2df66638eb498fb169c3d88e1f18fa377a77ecafd15f63bf289fcce3172a365c79c8c2d15fa2bec89f874d16fa296c616913f1aea06946158ce3172a365c79c874d1aba331457e8afb161632447d6901919ce37fc5198ca916ee19ec5728eb496fb2df46718b951b2e3ce42248c2c96fb378c77ec301117e))) (q (q (ReplayFast.packedGroup 6 0x41648879019139a3eb27dcc5ab08ea10247dc506da0da130265aca5b19c62e548338cb51a6244b457e8dff14662bec6548d83149a2ddc67f8b390e1a16c464885cd22a22bf46ff8a3315f632a45bb85cd19c62e546c185b11be23fc44748b611aa2331c40d914f21ea297a8a7ca5b19c637c47f88c0f15fa37fc5198afb19522ddc4748c2b172a419c65a8d311b0616c45f38ae90ca236cc64e8b6d229e34a44d487951e6d454651d8651219231044838c9d169a3cdc269811d21ea454465c4cb594b62bf46ff8a3315f632a46c18a4d16ee338c67f8b951aba2ce4430845f0b622cfc58d8b19153a32442e68183156a28ec5438c2b1be23cdc7f890f511d2303c5b08d511036162c8698e351a4a316c0088f7f1bf631941f08c6894bf44ac79b4df18a7a188480650c39566430a71dca99227930b61328f6897df2fbc7094aab94b6338c67f8b951aba2ce443085b1167e31045558b951b2e338c5908f38955733645588df9199e42b479b89e3169a1bfc648501798362cf480b4ca7925238d2824cb3910c21a948244a318f6a17746d54e019b1e2bf457d89db1f42360a51dca95149a2ce43868a3aa1eb35546ff8d070ca232743ef87db1fe1355652d8ce3172a419c6aa8d3115fa43d46738dff14662bec6548b771b2e093c8968e0108ae28c43748cc7191a0c0400a8ca719c62c8479c4ca7994e3afa518ca5b19c62e548338d551a6244b457e90f519ce37fc5198afb19523ad45bb4e0199c62e546cb8e0116423ce2700ca5b15fa43d46738dff14662bec6548b7719c62e548338d551a6244b41278e011b7e0e1c64486e91d7e28c44108b3f1aba2aac82c85b119b22f6c6468015198e0c046a8800d181e360c6168c4916720e246388cdb1ab211246538c410ee63cdc71d82891baa31ac62d8df1193a347c2cf8cf914be42c465a817518ca2f346868db118d138ee52d8c9115562bf487a8ce71bfe28cc57d8ca91b0630b46ae8e3b17ea327471c8b4c97eb296c6ae8c7119b633fc73a859f17e937c61c480e10f8a1b746f88c6118722e5a896cd9704f23ce2700ca5b15fa43d46738dff14662bec6548d8319c63fc45ce8b3f172a3574555905917a62ddc12790671aaa34c46168c491b2e2ce411b8e0116161ec475a85cd1e720e1c6a88cc7191a0dcc18080151c9a44b461587731c12399c61384291ddd380652d8b3f19c62e546ae8aab20b243d46738ff117a62bf46ff8a3315f632a45bb824f20ce35546988c2d1892365c59c83890b6238046718b951b2e2c8479c4e0199b22f6c79c882119720e1c6a88cc7191a0dcc18080150892329c72f877318b6399c7008429172f315c7794aab99c62e546cd8a5b172a30b487a8ce320ce35546988aab172e2a2c6cb8f39085a2aa457e8ce71bfe28cc57d8ca91b062ddc1278c111042400465c83871aa2331c646800d0dce0c0400a8bb3085a2bf46ff8a3315f632a46c18b390dba3f6c56e813f15c12ece64e83970b3e2a2c2168b390cda31c466d8cdd1f122ecc5dd8bc719222a4c3ff84c71a460cfc7b48e15196a315c6c84aab94b62aac6718b951b2e3ce48338d551a622bf487a8ce71bfe28cc57d8ca916ee1ec4216824f1fde331c6468301002a44b2555ca5b15562abc6718b9518b2419c6aa8d3115fa43d46738dff14662bec6548d831b6a30b459c845f0b62356453a8c410ee6115c2c78f371922340c52d8aab155e2bf46738dff14662bec6548d83189235746a38afd19ce37fc5198afb1952360c59c82af1695351e6a3813f01763fc26a3cc9115fa37fc5198afb1952360c59c877908be35647378b3f1ba2351c52a80bb081a3fc44c5865300b62db46328d0d1a5231a41228bc09a07347c67c8b4d14aa297c617840d027e23dc681898b0ca62fc47f88d0d0d6a21cc76e8d9912e2213c0588e98972f338c6cb8f39085a2aa457e8ce71bfe28cc57d8ca91b062ddc59c8d59049e30444108f5d070e331c6468301002a40045cb8afd1bfe28cc57d8ca916ee338c6cb8f39191228c42168d8317522ce42d88d590df604fc47b8f371fe22e7464880bb1a3e33e452a8ab7072e429c6868bbb177a3a7465d8873169932ee57e8dff14662bec6548d8314aa2ddc6248b390ef2117c11b87b10f7a0bb465d8b4d0ab237f42068c3917e23cbc7774b97972e2b745f190a695bb2bf46ff8a3315f632a45bb8c891462360c6248b3901c235647378b971a4a37446a38d1f194e31046f88c39048a02ec3d88eef1a1a25fc7f84ca78f6244b66ef8b0b225928c658f8b1b0b1e0b840668a30a003093c4108c111eba331c22386e91d6210b422b857b05e64002720ca97167221846718df91562366a5f8cd590952262c5b68d2901ea3fc409f865917e1450e4568d9a9aab296c6718b9518aa2bf487a8ce71bfe28cc57d8ca91b062ea45bb8c2d1aba16c459f8c911f5a41646aa8a5b15fa43d46738dff14662bec6548d831aba2ad45434d559e6e12bc18689311fe229546088fef1aa200346238d55211a2f3c8a14c47834a34ca543cb3f215a324454b8ba91672218452a85c922d22a1c1768c691d3a2f5c63250f594b630b46718b951aba419c2d88b3f1ae2167c87a8d31156a311c6658c9d1f5a4164257857b1c81311e52d8ce3172a419c87a8d311ae2167c55a8c91152e33fc6168d5d167221842d88b3f163e) (ReplayFast.packedGroup 6 0x2b245bb8ce3172a365c79c88211ec632741798d9b156e320466383871a0e30bc7209055184229545d48dff167219b48b0847b0f362f2c71e8e81184e315c6808b59175e131c7c74c819aaa32d46178c2115fa363c57d8e01145e2b246408b76985f338c7b18c9d172a365c0ca8f389c8332d46aa8e01181e308457e8d8f15f628bc5648b771c82296c65a8c2f1ec635547008a2b185237840ec8ed71e16338c64e8a3f147a308457e8d8f15f628bc5648b7719fe33e45ca8d5d1672251c15785b114ea2cfc663844719963bb469291211d4635b482c86591a2a2ba44de8e1f228e34346208f37095203bc4888e049a2b296c6718f63193a2cfc5ca8d5d1ada416432c8cb5185e35547008a2b1852378453a8b3919fe3bb46928ccb198e111c6a8881b070e34547968c2115fa363c57d8a2f15922ddc5168cf91b2e251c2d88b1d16363f1c5f38d0d18563e047468e3119c60bcc79c4e319c3e451c6208f3709524552720c5cd1eb535b665a8f631aaa38046718b9516720abc67f8eed1a4a332c6638447193a2bf46c78afb145e2b245bb8d970b6235b479b87df228e0bcc79c514794b63d8c64e8c2120ce387c72091469ddb296c6a8881b070e3bb43748c7f1d66331c6078ce31ec632746108afd1b1e2bec6aa8cb51c0228bc5648b77172a35742d88b3f16322fa471b88c71c6241646a08ae915ce19dc4de8cd91d7e3df46a284491d01332e52d8cc7088e354440d86e918fe303c6718f63193a308457e8d8f15f6355465a8e01145e2b245bb8cff172a357483385b1167e332c52d8c5b1aa2162c65a8c2f1ec635547008a2b185237840ec8ed71e16338c64e8a3f147a341c6ff8ce7172a357459c82af0b6229d459f8b1b163231148908ea31c1a331c2238d510dce206c3748eb1181e3d8c64e8c2115fa363c57d8d55196a38045178ac916ee19647098bfd183638c45748e249c1b416470681911e6e40643ef8ca6999734945f48e37118e38c482c8ae91c1a2de470f91471e6d389660a8e249ec7338c5ca8d9b1b52296c59f8ce3172a35747b190591aaa32d46838e01017641546078c2115fa363c57d8a2f15922ddc67f8d971e72247c4108f5b0dd231fc71b8d2517c6296c6d48ce319fe355465a8d071672380405d9055167e2e546ae8f6320b2365c79c891f1842303c57e8d8f15f628bc5648b7710423d6c3748c7f1c6e349451f8a3d20ce0abc3bc85b1180a332c31982d7005634c45a58d851e6e1d7c21e830d198a3284632870b1e7e31a46488bc1169938de58e8b1917d2307409f8e369ec7355465a8e01147e2ce47b18ce31b362e527e1cd511f8532d665a8feb221e44b46738a5b19c62e542d88f37167e35748569049156a31447ef8afd15f630847ac86e91d6e2a1c4ed512d94b636a48878b9519c616c47f58f37196a339c67f8d5d20ce2ce41578afd15f634c48968a4b18b63f7c8458c2b226a135c47687290f2a28cc65490191e7e2ddc6c190a516e22b7c4748d51103635b46928db90ca23272845ca5b19c62e548338d31196a339c2d88feb1e6e443c5258c5b1fbe422c1368c91225a33fc59c870d163e2c6c57e8afb14a2241c8648e3b1bd62d3464e8c23184201ac72a8f59023a3adc3744fdf967226c45e28c092032135c7ba4a4b9922296c59c89b1172a338c2d88feb1e6e32d46738a4b2032135c8878d5d167e413c7b9810b18d23f7c6324a4b99c62e5488785b11fd63cdc67f8b390e1a30248458a1504da42846158c9114a2241c71d90c91bd632745a68c2300d644ba887ca9519213fae7f58a9519213fae52d8feb196a339c8338afd15f6443c6988a4b191a3c6c4ed8651193a060c55a89db149a2ce46c691192031292e52d8ce3149632741178b9520ce443c6988be51fd633fc6ae8b390e1a2cfc58d8b1903063d4c72d84af20b2450c52d8d5d167e2c6c58c8fad16f241642578aab1cb53d4e52889e3192243245a64a4b94b636a450a8ce3172a419c8878d3117ca3fac65a8ce71aba2ce43868ccb06963eb48469019214224a45288651051a37ac4ed9055149629047a94b79967e2de2887ca5b17ca3fac65a8ce71aba2ce44d88b3f221e338c5ca912d17ca30248458a15117e334471d8c9d135239843cd8c90a21f406489e8c11211608bc8878b1b163226a42578e5aa21f327471dcce3172a44b457e8afb0ca2276c6108eb71c75422e6718b95225a2bf457d8c8d15be3c6a71dc6e91eb12f9652d8feb196a339c6ae8b3913622cfc5f289cd102a38ec80c4be59922296c6718b9520ce34c454e8c5b1fd632d46738d5d167226c459f8be518a2450c82c8c110d0e40645ea908b22163dcc5db8b85021631a46328ab3221d2f9652d90671a622a7462d81831f59443e59c8afd15f604646188e9d0dd229344ed8eb69fd736a452d8cb519ce338c5ca8d5d20ce2cfc57e8afb18563fac6158cb519ce2bf457d910f0b1635445f285cd21ba3fec6d48fb89ff740646108fb2a21f296c5268ba9196a339c833910f1ff632d46738ba9149a443c58d8b191c82316c71a88cd0ca232727fdcd311352194464e4feb93b6360c75b8feb0db23fec80c8a352142416462d89cd1a622a748a181831f5b2ce44308ab51bf139066208ce3192233fc5ca8b3910c239046ab8ccb169a278c64e510f94b632446ae8b3f16362c647168e591262)) (q (ReplayFast.packedGroup 6 0x3ae26accd5519993d166dd8f449abb357452d4d0f9aaa343a880cd55171d2cfe5b78a6318b929d684c859ea1572ad485550a594b635748528d3116ca33c2588ca5b1aba41748258ce719c53f2e7e590e916de021462e4ce3a1d22dbc4ab8c5ca24b36a4874912516dd35566aa90e91856338c6bd910716262c4453a8b3f220231046ac8c5120ce31543a085c9201e408433d8de5208a032c68e8c1118123cac2c58d4320fd419e52d90671a624404620904f163d356652d91011882419c6ac8da91aaa2dbc59c905518aa3f4a6accd31209e2c7a59cca5b1b52355488391011882338c6bd866107c635748748c2b16de2ce41c48d591cde29d459f8b1b163244a48108e5920ba30248738741201e19ec822888b20b22de45c38d209cb336a46aa90e9224a2dba7e9ccf714b6355488391011882338c6bd8d5d20ce43a46158b2516462ce453a8b3f1a623f4c2e48899201e40846d18d9ca077286481d50e794b6313c6aa906721d230ac8838b1b163234c487389cd1cb213046bf90f2a203296c6718d551aba419c6bd9107164a2ce44308a75167e440458f8d31156a43dc52d8ce31aaa419c8808b1f1a62417c6738d5d1af62ce453a906b192143de81090f7211a35548748c2b164a2c8c60490fb001a32146a88f2311aa3d5c83c8c98a1f7296c6048d55220e338c6ae8b3910c2311c87d8c90a11b41748468a9b1bf231447b68f39201e338433d9045115a344a58fca5b19ee36a46aa910720be339c6718d5d21d230ac6bd8b6f16262c9459c8a75163e2c6c6488c891aaa441c8748c2b16362c643b9906d14b636a46aa91070ee632446718d7b0cc20f8c6ae90e918562dbc59c83891ab239bc53a8b3f1632392482a8cdf181e202c68290db162e4364646900f1ba2316c40a8b5720b231445e88bdd08fa38fa836d05d139a41b2644ccf522523fdc82a905d19be303c40583871aa23ebc644800d170a31ac6ea8c330f3611ec62d90a51b2a42c46ce8eaf20c54406880904f19ee296c8808d55220e338c6bd8d5d20ce43a46158b13164a2c445918b3910c229d459f8d31156a32447e98541152e403c33d8e4f0dc200546448caf21fa33f46f2504f99ee36a46aa905f19ce43a46158ce316de2c946488271075a2e148278c91110215046aa910721d230ac6d08cbd1ca2393c585845d1bc5413e006858b209e296c6aa8d5d21d230ac59c89b1167e2c6c58c8e2d20fe24c462d89cd20b241745e68f6aa09f33d48948ff720aa41746078c6aa0db41b472c510194b636a46aa910720be339c671906721d230ac6bd8b6f192209c41d68b852202296c67b8d5520be339c6718d5d1af6441c5928b3910c229d487b906b19e944068738d312252163c82a8d9d181e202c8808a5b1b5235545b790e92252415460791071aba30ac59f904f18c2296c6aa8d5d20ce441c59f8c5503da30ec8734c61a0ba31ac63a90f8a2033fdc82e8c6b001a1b646a88f5914b631446488d5520be339c6718d5d20ce35ec8838b390712218453a8b3f1aae439c698845703da403c82c9101216231844c390629aab355465a859f1ae2339c6ff8d0715fa28cc57d8ca91b06456452d8cb50b3e33745268d231aaa35c46738dff1a0e44c46488afd14662bec6548d831476419c8958a5b1aba32d42cf8d7119ce35546ff8d0719ba29346919131167e2ce44d88a99227a2bf45198afb19522ddc2e690dd0dd231fc71b8cc7088e3544089881b070e32248388eb118e2336c648910b196619dc4748d83147631046ac912f1f2219647118be7182a322c707512b830634c28acc7db1fe129366aa8cb50b3e35c46738dff1a0e2bf45198afb1952360c5268b7717da30248ac8c41192244ac2e68a3b1fe2437461586e91aa232340068c8715be136c85051599aaa32d42cf8d7119ce37fc6838afd14662bec6548d8322b21f6c7f8512b9aaa32d42cf8d7119ce37fc6838afd14662bec65487db1b0545668ac8afd196a167c6b88ce71bfe28cc57d8ca91b062ddc6aa8d07172a338c2d88d591922173486e86e9070e35446468c89001a2b7c8978f91147630ac89590a1139a3cda7c8c10f169a09bc68f4adf94b6355465a859f1ae2339c6ff8d0719222bf45198afb1952360c8338d3115be338c5ca8d55196a167c6b88ce71bfe341c6048afd14662bec6548d83149a2fb46cb8c2b190e3e445908f3895bf060c51d515995fa32d42cf8d7119ce37fc5198afb19522ddc6718b951b2e456456f85cd16ce3ce256fcd55196a167c6b88ce71bfe341c57e8a3315f632a46c18adf1882338c6048afd196a167c6b88ce71bfe28cc57d8ca916ee31e4006881b1aaa341c6c18a4d17da2e542d88c91223228ec6638c8d185644ac22383912142321c79b89e31f0d2b7e3ed8ff0a2b3456465a859f1ae2339c6aa8dff1a0e2bf45198afb1952360c52687db1fe230245bb8c791036134c5f68c4104be2b7c64886e9191a28ec7588c2b1b72321c5978c14a2b3338c65a859f1ae2339c6aa8dff1a0e2bf45198afb1952360c3ed8ff118122ddc63c858b172a16c458d8b1922b23cdc895890714763242897c26b225d32d66aa8cb51a0e37fc6738c2f1c8232046468e01203230247088d8f192138066d48a5b1aaa32d46838c2f1c8241546ae8b39167e39246484d8f9b5230cc57e8d8f15f6355465a8e01145e) (ReplayFast.packedGroup 6 0x2d865b086e9070e354440d8c5f19de2bb457a8ae31d6d317e62f8af31de1365e6cb8b95972a33be67790cb19ce417a677ccef220d2b6e2a490ae9733285467d8e12a1d32f440c88b6299df33bc6078c9121d230ac5cc8adb19ce417a5ccc77321b22e644b08b4095b72b6c56c8cf720423a248748da916dd3a2680c8e891cf5408667b90e916de36a48748c2b15b62b6480c90a11d721b62677d0e9185633bc8108b3f19ce33dc588901921464284880800d1aa232846108d7b1a3230246ae904b071243a46158faf1eb233d45c24ca199423edc6848f96967f33bc6848b6f1e922cfc7e58ec5206a407c8518f9720814086810905519ed40866738fcb2042407c5ae8d18962343a45b7825302d63d12677cadb15b233bc4b08b411cf533be3b98b9919de2c448328b6f20ba419486391252031431e673905ea0bb3b147a48ce720ba35ec68c8d5d218e2c945918c510a9207b48808cf11dfe335c66c4b119622320c85e505da0ca41746718ce7224a3ede5b78fb71a1e34b4737820b0b3e35c285ecc9121d230ac85e4c31980630c2588c3011cc20a5c74250c796de412c58890c6a0cb1dcc610906499eb31440f68cf1219a33d2880d10107c633e468f8b7ea03f33dc80f50c1887a430267bcb2519ee40d481550cba1962d446988d7b21bd33d63148b25164633d280fcce7203d432e8658d7b159e43a46158adb15b2323c56a90451882060c3a088991f4241046ce80a10cf6393c77886e0a08b432c6bd8ab519222a5c8229021159e35748748c2b16de2b6c5928c8f15aa3db417686ff07c2367479c8ce11756418c68490e9153e29e453d8f05062a0f5c7d550639ffa339c825906314b229447d08233213643f2831c45f1a5e380c5eb90629edb3db4673905e9edb432c6bd8ab519222a5c82290211aba412c4308ccf1bf631447b6835b2082425c60884af184239e2650cb6f14c629a479f8ca0a03f338c82e4fab9a6e095a822d10719224114673905ea08b35748258861152e432c6bd90e916de2ad42e49045219635ec2e48ab51aba412c4308fab152e313c59290551016407c63f8df72051411682e825302d61e847a28df91aae303c4058c511eda367482083ef208940a66fc907d18ce40a26fbcc09219635ec62a90e9185631447b68dbf2082354473c800d061219648a08df72141432e8658c90a0ab43a45b7912920a93f2e7e58b6ea05f2f447b850cba19640bc8158ce720bd432e88390cb1a6a346406e8d4f095e33c48378d1aa19734d468c8c5521d230ac8658b0f181242dc850800d0db242ac6288ebaa15742ac820874121d230ac68c90cb216e42840068dcf161e34d455a8a971b6e445c4308c5517da2c8c6678b5f18a61bfc63490991176392c69e8353161942ae8838c551a6a432c5878c091a3242dc8748c2b2142003436c8ebb18a2373c6d08ab5152e36dc88b886122020f8c855910107c643a46158c4111321d047eb8ba6a15742ac6678b5f19aa314c37f8c691a9208cc5894ebb9aa22fb45918f570ba2392c75d50cb952e432c8088ce720bd432e8158ce720bd34d655a8a971a32445c43090e91856296469a8c5b219642dc6ab8cf11eaa29d4837902b20ba3674673910919c61d046d190409a6b2b6c56c8e77156a2a5c88b88611a32354469a8f5101ba08cc62080d72132355c37f8ccf18a20d6c7ac8c1119e13d467a88d1920de33c468c8db71fc631a455d8c6c9ea340ac673905e94eb296455a8a97222e29d47a886e914b22ad454b8d19222e43a456d8c8f15aa417488490390306339c7d0902b147241bc4ab8cf11f123b1a53aca752212417253ad10107c633e40c1874114ea40fa7c4c88b215f27046df4f55956a2a5c88b8c412212417284cca9722020f8c6ce8d49215633527f1cc1121d230ac7f1804b0982001c84c8f550df63074857509998222dbc8748c2b15b62b64717830d20be3bc482a8ce706f644945849018a02344041f18cf91ae240642cf901121313f8e56d8ad915fd42ae7f190aa96272c4c58a8f889fc7445c7f19037158a2da281bcb251646301481b4fe3964a2c8c7f14f89917630fa817d02f2069380e5d58e029a1334245b74cf5979a33d26a7d0e91856353a77fcbdb180934265358a651ecd425e56b8d711a1e425a814d0291e7240ec670501b830637e281cd0e916de3d247fe8e6d081240e2808cd7b202242aa67ace3f19ae2f6c66c4ce396de3d246718ec49f573eac6878d2d1cde082c2cf8d709ecf3cfc65050619b6e1e7c8305065973232148748c2b20ca393c648847b1d123d9a5cccadb15b239ea744c08f1681419656d8ad91b4239da719c8bf197a33ec2c58e331b553f066aa90651f8133366aa8ccd1f823a245cc8d629fef35547e04da99b523fda894cda922513a1e6aa8e869fdb36a47f64cf799ea33da6a6cd551a9a33342d88d19203634245488d6303623bfc5ef8f890f8a33c46db8abb18d2047c5a8879f19ae26542ad8c511e3e2e3c7738d0b0ca63a942a28c11160a331c6468b75000e285466d8b29193d40a66aa9028a0ab36a482a501d9aaa1984685901d1e6d296e6aa8d089a6334c452d4fa99f52296a763cdbb1d8d2bfe6aa8afe9cef355473b4ef19aaa3bc279fcda91e7d2d066aa8b409d0735547414e859aaa3a12760cd551d8139ee6aa8e7a947336ec51c4eb99aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x339c7a48b7098bb358c7ea8a7714e63cdc6958c5ca1b317ac82d4e339aba38cc6d24c5da1960f8c67c8cff0b3e35c46738c5d2012341c3b985eb21b129ce86583e319f233fc2cf8d7119ce34ac80384bf1526357456b8fa9208632ac7ba8f7314e62eec085915694ef34ac25f8d6321960f8c67c8cff0b3e35c46738fd51aba29dc6958b3f0ae212fc5498c4f1712224c8178d5d1d2e369253bcf37208632ac5b6502f9aba13c46d78b07205d3a5e6b190cb07c633e467f859f1ae230ac7ea8f3719ce2bc4719905a9a5712fc6958e97223a29dc204895718562f241de8d631aba2c1c69f8d311faa410c79b8c5b1526332274bcd631aba34ac5838d3f1a623f548218f3718b62a4c74b8c2b12ae102434d8a7713ba43c46d24e979ac635745838d3f1a623f548218f3718b63a5c68c8bad179e2c4456c86e71aa230846df4e979ac635745838d3f1a622eb47ea90431e6e316462d8a570b6e1d2425f8bd521960f8c6e48cd3157217bc5628e97220639bc6088e9117362e8c5888dd1061a307470986e71aa2412a748cad714c6358c86583e319f233fc2cf8d7119ce3d247368a571d2e2dec5d68fd51d223a547498f951e663c1c5d58cd918362cf45f790cb07c633e467f859f1ae2339c624830d14863f9a5f7d01717de310461b840c999335748788da495b30c346ae8ad91b552d8e6b18d5d1a32369486583e319f233fc2cf8d7119ce3f9c1868bad0ab636ac37390ef9aa233ba74bcba917423a4474b8f95178538ce1868bad1ac61dcc71950f1975a295c6b190cb07c633e467f859f1ae2339c82d90f11fe21dcc73790ef1c6738cc73089951a3134ae25f8bd51ac6432c1f18cf919fe167c6b88ce71faa35742788f191bb63cdc7e58957081229ec53b8d2b16c6359c6328ff320b63fc46648a6317b240f47cc8f1517563d9a664cdaf059e0c3486583e319f233fc2cf8d7b1991407e3b990d89a5710244ab8a611aba13c45e88daf1b4a34ac81ac2cf21960f8c67c8cff0b3e35c46738cdb196635ec08890350dce354482d90f91fe140d686583e319f233fc2cf8d7119ce36ac1868fe69f972a4c6ae84f11eea3f746324ddb9f52262c1298dda972b2a4c6ae8741220e34fc5a04cef98222c127d9cc0d1611354e28e84f11aba31945ec8ab91f5e37b47b34e53952e394a63bcab718ed2bde86583e319f239d457b4b73a1960f8c67c8cff0b3e35c467389291fe131de5ed81b11f2545167378cd51ab6440c8a28c6f18ee2dcc5178d53030e3b846048d07188e093c0068d511f6534266b18d089b5b33bc6d64fb599de3ed27e6ccef1f9939c67388b949ceb33bc73a514599de451263cccef18f1447e677911ea1e333bc8784b8199de2e027a0cf4117293cde79b8b9499ff33bc67f4ebf99de3afa792ccef1e4939ce6778e7299b333645ca4c9d99de327275bccef1d6d3e5e5528aa11519356e6778d5a98ef33bc63b4af799b63fca693cc9f19b6349a770cee11ab93af657b8ebc9a13177468c4fb79ac61d3468c4cf589a632e26e6cdcd1ab93ebe3e28f66a1df2e5486583e31ac63f54186813f1e6e3744129830721dd412e5828d189af7358c48f8d189ad70a5c5848d6b1cbd32865828c9b1cbd44066638e80949f33bc59f8a9321960f8c67c8cff0b3e35c46738f0d1e2237ac8298a4f16d9428e4568f669f1b3c4c7c64b1199de432c1f18cf919fe167c6b88ce71fe12cfe67790cb07c633e467f859f1ae2339c23a8da988122db25b7ccef21960f8c67c8cff0b3e35c4673905a9d13358c810c1951a3133de13c8d1895b3156c6d24d5399de432c1f18cf919fe167c6b88ce71e9239b456b85770ca22dea655c2c720a531be6778c6f195645146a94b419bf22ac47b35107823e3d9a82fcd5d011e3692775cb831dd529265248b9497072e545c18a489ecf2e546b18f671faa3362865cd631f523fda7f3cf491d863f9c5b84af394c629a45b64fd19fa22e5282dd05b1a0d3bc666b8b831ab1454e6988e6317063562674cce920b5395e3698181187a395a881ccef1ab6440c8a94ae3958636946ae4b6d9a522db2688cce71e922dc2639d05b1fe2341c1868fc321f12d465a88d071c8a332666d8cb321f204446a886e71b552d466b88ce71ff92bc66738f4916e12eb66b1842d1a3129765dd8ac51ee139ae5d48b9d1da93d9e6b18b211a312b5e6778d631f523fdc1f18cf91f6a36d2803cc5d146529267ea8a491a3132fe4d48cbe957b2af48588d631fed2afe5508aa509b13f067e0904d957a2afc8264d979b2e401c6788ad71fed296e5ca8b2119b2296c5c18fd494cf299c5368f66a1b3324460790d8a2432af48904fcf957a3f3a842cbdb03624212843ca93210d43e660790f896f72dec7354f9594ba3e5257bcaf7175930f65788c3c9e73365c5a88f389a33365c68c8f389cc72d442d84fd59a3216c2719c2cf1c65405e27d90169b1b2a646c64f2998363ca2864ca5121913f7655c8fdca0a310248284ab395663f5278cca931e313fa66da8fe8997f33bc32c879f197e2cf414b8e610ae622fc75f8cfb168d32fe6778c130cb21e7c65f8e63202e33225a3c55b1b55398e3cf82150376398c5a38daa997f1e7c4ca855b1cc632fc6d5505ba0b631ca57acaf515ee3442775cd591dd6296a62fcd590b6231b468c4b6195da303c5b085411921) (ReplayFast.packedGroup 6 0x33e467f859f18222e9465f8ad90e0a1b9c7808d51223a391466d8f57196613bc68c4ba5a1960f8c67c8cff0b3e35c43ed8ce71e922dc2765cb7b0dee2d8a6e6cdcd1d962e9466a80bb15e12e967658d631aba2c1c69f8d311b4a317486583e319f233fc2cf8d7119ce3f3482d8e6f0ee630445d28f94a1032b5c8038c5d1f523b4c4498d631faa3cdc54990cb07c633e467f859f1ae22e548178d31175a42047e484751ee60c7c5a287db197e34427e4cfc91ac62e546988c5d1f9a2eb486583e319f235742788e6f1a3e43b455c8c649d97358c6ae8b071a7e34c46e68c5b112631747658ecd200e432c1f18cf919fe167c6b88ce71e9239b47ea8ad71f52440c5bd8c111fce39bc17c8d7910fa06b40a58edf1596359c560905b0ee6405c62e8ecd2196430466a50179f2a405c60e8cd91ba228645cf9120974b3b2c76690cb07c635742788c1d1ba231940088ba5224133561f18cf9189212bc37d88171a3e33546e88ca317022e7c4278bcf1af221f48674dcd9b9a432c1f18cf919fe167c6b88ce720b617ac7194fc9a1022b5c8038c5d1f523b4c7e480bb16232dbc588508195ae401c62e8fa91da6432c1f18cf9220642046088d63220639bc5ca8d31175a373462e8d5d09e212bc4d48da518ca2ae45398e130dce32f487450819a3e30446b191031cde3fcc5ca8d31175a373462e8ecd21960f8c67c8cff0b3e35c46738d5d09e236946328ab914e643047098f950dce31043b98d5120b64204528914b1ae644e27e4c893152629441378475227235cc7b950c1a20639bc86583e319f233fc2cf8d7119ce312418686fb1fce37445cf90c09f2b2eb46e68d631c261b9c65e8e61132a3462803d0cb07c633e467f859f1ae2339c5319006a05f40bc55b8f66a05f40bc18f8f1109e2358c6ae8daf1faa3cdc5ca8d3118ba3ea47ca8ae31ace2b047e48b8d17b2312c8718d5318963f345498c5d17522f5452a8c6321960f8c67c8e6f1a3e37443de83db11262f4462e8bd51cd5438e4498f011ac62e5469890cb07c633e467f859f1ae2339c7a48e6d15ae440c5bd8e6f05f237448718c5d1f5e31dc7b350e39a3e29846ae90e321960f8c67c8cff0b3e35c46738f491f6e26a41ed90e9060232f4663858b215e38bc72d8b71189a06b46158e9a9f2b40bc62e8ad71f523b4c5718d5d1f522b042f78fc89cd726a47db8a611e02052c6ae90e321960f8c67c8cff0b3e35c46738f4921d20c0465e8cc70b1642bc7178e5b16e230ac6268e6b1d3614647ca50e9852e39826e2c5f91b8940be2788d5d1b5e2f4462e8a9315ae3ea481790e91eea224c5608ed315722f6453d8ed0972b317454990cb07c633e467f859f1ae2339c6ae8ad71f5213c455a8b950b5a3cd47888c7b1b5e40bc874889315822f6475485ef200e3b4a63dcb950b5a3c4462e8ad71f5231ec4ed8a2f1f962e542d68c7b13b63c345d48a2f1af630447888ab518ba2b5c7d48ed515a62b446bd8a771af23fc456c8aff000d3fc686583e319f233fc2cf8d7119ce3fc276aced317423b544ed8a2f15ae3ea47698a7b1aba13c45dd8ed118c93b564ab8a770c4616b47888f191f2a31745ea90cb07c633e467f859f1ae2339c76a8bc718e53f2e8298fcb1da53c365498c5d17522ad45ea8a5518c628bc56b8fa903063c3420484751da53c367888f0d1526313c6f54c7b972a16b47888ab518ba2a4c5ea8c7b175229546318a5d03062cfc6278a4e94bb31bc7378d7b21960f8c67c90ed1a3e2dbc05d8b1098f735742788c6518de432c1f18cf918ba2ad47378d7b18f643b468f9107172a16b47888f19152633fc2cf8d7119ce35746d28a5d1aba36946378e6f21960f8c67c8cff0b3e35c46738af31af629dc78c8c5d1e922b5c7d485ef087a3b4c6e88d790df62d445b84a5d9da22eec52e90d7112640344ab90351fe5313e2b28f7296df35ec53b8ad90dce354487c8b6e972b2ad462e90cb07c633e46ae84f1172a313c5718a3f18ba3ea45608b9522ae13c46b18d5d214636bc53b8c511f522b046b38ab521960f8c7b38d19155a156c768843d18222c146a886e71c2a36ac60e84af2005313e8818e6f1a3e31ec6278ab518ba2a4c7d490a31682394c7b38ac117be3b444249156989f3a246d790ed94e634aa63dcad721960f8c67c8cff0b3e35c46738f491cda2bcc5bd8a931aba29440c18b3f0ad631ec55a90ec98f71c146f54a73a1960f8c6ae84f1178e30746e88c65087a3b42695cc1114ee12bc70986e71aa22dbc33d8f58a2af2ad462e8f6717be3e4a62ecc5d1af612fc6b18d5d22ae34c469f8959172a34ac86583e319f233fc2cf8d7119ce3d247ea8a731af232ac82984751e6e30ac5b890cb07c633e47e68d1f21960f8c67c8cff0b3e35c4673905b13822d8406e90f918f6393a539d0cb07c633e467f859f1ae2339c695900c94ef35741678da495b3358c56c8d18a2af31746e68bad22ad317686583e319f233fc2cf8d7119ce34ac25f8a93205e224c8065157a1960f8c67c8cff0b3e35c46738d2b097e455c6bc900ca2af432c1f18cf919fe167c6b88ce71a56455c449900ca2af455c62e8d631faa29dc5398f371a56276425f8a9321960f8c67c8cff0b3e35c4673902f16da32fe5288d5d204609bc6d290cb07c633e465f8d1f1f99455e69590cb07c633e467f859f1ae2)) (q (ReplayFast.packedGroup 6 0x358c62d8d31214a3be46364da79b4e356c6934ccfa1463dbc7b98bd1220a3cdc2a28be09a6f3cdc882ccf11fa92a2685f89a91cc128ce4568eea96a7327c2cf8c091806348c5a98cb2a22b2a7c88a4fcd9ac63a9c7e6811f180a2f1c0d88db51466172455b8a8914aa37e45bd8c5b166631248824abfa20e2afa5aac7b516a93b6652a83970e593d9e67c8d251ece0f8c5cf8fb11ab13d9e53b8cf91a4a0f8c5f18d59154236126ecc3891ac53a9e4308d629d5b251c6b14a77855e358a684c7791ac5441e22f8d629f9b03846b150a39362358a726c66d1ac52bb63fc8d629b5308dc6b14e098e1a358e6b18c9099eb173467a4bd397a6023407a8e0895ef354483c514995324522605cc0b15ed406e54e8ab520353c865e88a991e4229f46d44aeb95d62bb47264bab996639d45a9c409223931966348c64a09b33fc2cf50479ac621848234d5da09a35727e0cfc11ab935866b08c5f08be2afa6b0c4f11ac143868708d5ca0b341646ae507da0fa35726b7cd6f1ab931966328d5c97c335bc6ae4daf9b5e3572849c085212530b62d5911c980330046164f2197a22a647ba4ad78bde3be65ec8ef8a0bf24a48a04d1794a2345a577caef15da096a53eca7d1ee93696609813f1c2529f653e8f70a06709948194af7851234ca60cca510f2a345a563c55b059e36aa6bccd63136235e2747cd6313622a4c5e789571d1e2b1c7ba4e15980e044470a4f299e52196409f8c18a00f302483c83ad1ed139de5688ad31ced3bc67788d18a197432c77590851b2d3c462ee8ef11a3144766b189b1223945265e481f72291358e6b18f111a62401c57b8d5d1b4a417c6b18d1904f231d66048b0918ea2c126b5cc09167a35aa650c44919413c467888959152e2ad46b18fd51aba2b5c2788c651e4210f45f08b530d62428c5d54b539b5e2d4c7e690cb07c633e48838d1f1a1212bc53b8d5d1b4a401c756800715ee35fc7d94b539e6e17245a983b10dfe2eac7538dd91ece3b641eb8aaf1a6e2a32756ca771ac63ab46d5510789e235746328f2117c210f47888959152e2ad456b8741220e24ec66786ff1ece3e747c58ded138e12d476b860f1a6e3f3c26c8b9f14a22c42790c4f11ac635746328da51e22256454b8ab51faa2b5c7908c5b07622b1456386b11e6e36bc7898c5b21960f8c6b18c51220e400c75590071822001c57b8d7f16113c4e7898741199e1bfc7b381b11f3a271c25a8d3715193c4e7888959152e2ad47898ccf030635ec7e690cb07c633e47378d1f1ba230746954f2189e235746328bab1e2225646ab84f11ac635746328da5156a401c7ea8ad71e4213c46ae90a31b5e304457b84f11aba428c6d78a7721960f8c7e68e6f1ba2307467980071afe2c22790cf370b92194c7b38bdf155e3a9c6ec8ed907ae34dc5464f13a1960f8c8018d6318a61bfc68c855b1e261b9c7908dcf1f9a33e47378d1f1a9222ec4f188ab187a30fa789cd7b1b553aae6d58ead8ab634625d5cbd71e22256454b8ab51bf237bc7b38bab17be2e547568eab1f3a1b541768f12972b2eac55a8a971bf22e541d388491f193c466b18fd51aba3c4479b8d671dca38d46d28fcd09e235748518daf181a3b8455a8e6f14e633cc0038d7f161138d671a8fa915c62b0271ace3517be3d9a71acd631aba36942788e351b5e3f547888f371dca3b846b38ab521960f8c768843d1ece3e4c1cb81b12206400c7378fb314e630347708a1519f635ec7094e359ace2a5c55a8fa91c6a359c55a8d5d09e231fc6ae84f118ca312c6ae8bd9087a36947988d631faa3c4479b8ee51dc2401c86583e319f22f145e98bcd16e63acc850800d228a37441ed821b1702347c63b8f669e63359c6b18d5d1b4a2f640438f311dca3f547888f37156a432c1f18cf91c3238fc62b86411ece34647c98c77072e440c7378d1f035213944858c0919463a2424a8b7519a131fe63f8c649c6b37e47298f6715822f7c7c9884918ff2f647684eb39dca358c7ea8f111e6e2dcc6b18fd51e223cdc7728ee1156a428436c8c851d6631fc46a8e35041e2be47b390cb07c63e4c61b839719d643fc88151459cde451463c8c6e96eb35fc7404ee5a00e2bda5caca97156a0bb46f74cf394ee432c1f18cf918a2441c6798e129acf2b8c62d8d631faa3c4479b900721960f8c67c8d5d1f5213c46b38ac10d6236bc5ca8f671dca358c68c855b21960f8c67c8c5116ea347c25790811b552dd66ad8c9f19b62dd2772cee5072e28648818af71cde347c6068dd11a1230745cc5081800e2bdc6bf8fb29733432c1f18cf922062bdc68f8fb3095e2e62801c4af0df6400a5cacfa91582441c7b381b11dc93c467d48f1109ee0ec45604f119aba13c4788865318c93c4678884f118ca3572788cab51da22f7c7b35007a00e3c445ca8d5d2102410c62e8fa915c62b0481e8bdf1ecd401e6ae9081208631748038ad71f5232ac6ed8ed2972b357484084f10ca63192840d0071ac63f546ae8f372102357469f8b94a10334c48408b07205d420662e8d631faa3cdc8408a7716c6295c6ae84f112ae2e6c76785ef18c942066b18fd51e6e317480390cb07c633e467f859f1ae2357456b8fa91da6420462d8b071a7e34c46e68ad7200e432c1f18cf919fe167c6b88ce71e9239b47658ad7200e31747d48ed308ea2eb46b190cb07c6) (ReplayFast.packedGroup 6 0x3de480e8f4b1d4e26a452d8f4b1ef240742578ea7117e33ec6d58caf13523bc459d8c211c3d296e73084491de13de67788cdb1ef235c46738a5b14e2327c5308be31a4639d464e8c49155d2f8e6488a6d217f42fc7f34c498af631246928fe717c62a3450c8b9f1b093de652d8a7114c2167c6be8cff193a2abc624857b1a4a2f8c50c8f791a4e3d9a538cf4b1d4e29c47784a8d95421f7462f4aaf94c232747888cab168f3bc46088b051aa23f043738b4694ef2a845528a7699573bac655901d1d4e454c62d8ab50b922abc6fc8a97192132ae65582cf1f81364e6558b651b263fda557cc5b155e3a945468d271ab12a3675391530b922a845528a8c94c7327c66d500d94d233fc2cf4a6994d235c46734a6994d2298c8064a6594ca35c46734db59f6a36d2655cc911b2e32ac6ac8ea722a628cc62d8eeb1a4e2f6c5eb8b95218532ae75391531b2e32ac80e8d5d192240646738fa6a03328cc80c8ab516a932ae6488d9718b63a9c8a98a33152e418655a85c91bf143863528df89d4f316c75390e120c232ac6cb8aa31d4e2af480c8bd118b632445498f751856438480e8efb170a29846b8859f193a38248308fb1181e2fa44e088c71ffe30c2551ceeb203a2a84551915517b635c480c859f17a233fc69288831bae2abc6ec515599ce3e9a55ed06119ce2e4a830cff720c2365c870901d157a317a602cd59180a407285fd0932019438687090bf1fed29865308d710b3e33fc7758ef122aa2adc80c8ef921963044778891f1dd606c46558bd3219630447788cc718423d725e9c3011f8226545e98d4d1cc231047cb4ef9a2a63be43a08f4d153634946fc8c5518b63e2c07f901d1f86365a76cca671a0d29866738f491cda298476c8fa714ca2bcc6a68b7b1922304473481371fce0c345e98e3e9cd329846088ce719223e9c6a68ef11216247c5e98e69158e38fa5a7cf491cda2bcc532813716f53b6652a851d1db2454c77c8b4f0e822d246ac4ca1958e3d6276cca6118223bc452d8bd3156e3b625e9cbd31de232ac6504a619b2e42147754ec39e922dc47618a611a5129965328a6b2019407e82d90d9203d2d5654b8bd101fe3dc40c78dee980f1aa470a8c070d2e2fcc5aa4ed99db235327aecf59166a3d727e7d04d1e913b5e5e789571b9129be604890b222145568aa90caa09b41346734ff399d2341a66dccdb1fe541368268d70957f273485b8d309f9b2a7464883e1156a060c6fd4d3388263b02752cab717be194c7524c05957a349a88fcbdb214d41f62e4907d156a37e27f4c6511a0d38fe6ac91531c7e407269bcd271e6d411e44c90471aae0d6c83e8d36978f22648234e179cc634c479b8cf1216231b28aad15517a63a9c7788a7199de31d476086e8a2ab3bac8a991551ab23be48838d269abb104c6ae5155a2a645545a78a7114ce15dc6835155a2aa299c7758d5922a63be48838d26a2ab454c8aa8e17178e364c7f48e17223e3fb46128c0d180a40746998741156a285467d8eeb1de206c47e68abe9a6734cc09b8a6e9c7f3be42758e3f15623baa71fca971bf239ee1d88d2699272b4c5688c09192634e473d4d938c5635725e3cd97210a3baa602cc0d1df2311c50a8d7f19f63a147758ef1180a40ec2ad8bc71a4a1bec6c94e6fa076349270bcd591a4e3be48838eeaa2ab454c77c874114aa14745a78b491ab1441e5ef8c0496932ad46488a971bf2349c8838b489df3047c7754f299ae2339a7a5c42d1de12b1e6a886e7198e3a145638ef099571e7c7e04a6d94da3fdc8688caa967b001c1028c1b09f62cf47948f4a9667307409f8b331de12ace3298ab29c131d347784ea796ba023c6ae8ff6a14f0e5c85350a3984236fc5e9c2791de140260478ec096a71e548114f479d863d1c66d8b53201144560ca8ef097ab2f5469191149f8730747e14b9b9af2403452b8b9b1d1d369e0f58d26970b406478c8b84992f325c6d34da99b522f4a8a4d0a32291406e753901a9e43428c7904a7da14629f25cacea7172944e670491389a2f382468b4d639df2358a849d0931ac5394e7538e529e33428c78c50c3a186358a655d0a31955380e7018d62a14f429c6b1503ba076358a842d0851ac53f867f08d62a2d33a9c8b44f4d9e9a358a77dd0a31df5362e8838d8a980b30146b14d579d4e355a843d0a3210d3ab67569154a193382486450eba14643aa726ce4d1c2d41de83b8d629eff441c7bf4d2fa20e34ba6c6cd8d1ac5414e85190529ef33de46b150239c12408a858d0b11ac53dde7bb8d62a0a341446b14f819f02358a816d0a3205941d683a8d6295672acc6b14dd19ba239ba6e4d0a31b9135266a48e6e9a3f347c6d34f97a20e3e5a7ecd1071fb13a967528d629d3b3a746b14b4fa20e2d3a64ad0a3192935566aa817c9eeb428c7ba4f73a1463dca6eccdd91c7d3dc68518f709edf428c7b74d09a20e095a546d107151929de883872c9b0b29dc6c24dd794ee375a6fecd091bf937ee7538dfa9bf33a9c6fc4f45a20e10326f7cea71bdd2bb657681e69bd738246f551018ab644047344bfda1463e2c77d4ed9a20e2a945508ed89f87247c6778c110df63f0a70ec81b0dce38745fe8b3295af358c636802715ad2e865ce8ba11e8930667048c189cdf39bc6d34ded83d6349a7c5d0d10f4234c27cecc031925349e6368fd49ab7))) (q (q (ReplayFast.packedGroup 6 0x314467f859f20c23a147948cf91a3e36ac5248db720ae31b2830cc511b4936ae7d9800d1aa243e476180bb169d3a1e74390a51b561a1c5b28ebd18b6418454b8c909b572a1488290a5156635ba743ccf91d0e33e48068db51fda36ac5f6888b123e347c6778b0f18163b0c05d8f24961f33e48068db51fda33fc2cf8ce91a0e15dc3288b7a97db298467c900d1b6a36ac5548bed1fda30345879033207637445f48c1d1d86347c64b813716f53a1e6788e87150a34640ca8d1f220e2f8254eca9d21c144168828f370826416275ecfd51e6d3a1e6048cf11a3231d45828ec10dd13c9609b8b7a99df2aa47784c1d983a15ec70986e71aa233bc7924dab9b56247c4fa8e869b5733e48068db51fda30346d28e851a3e36ac0068d5118423d626d5cc0b1d86325c09b8b7a9d0f335c66c4e859b4a303433d8d7f1eb235440068fb31d09369667c900d1b6a3fb467f859f19d2341c6d28c0d206632445878d7f000e3a1c5f6800d0db2354467790af1e4a36ac60d857b17d63af2743cfb31ed20eb474391109b4b347c328857716f53bc6792800c9d8733e467f859f1de23b0a5f4cc1d17d2369475e85209de335c46734d93983a36926d5ce131b56306c760855b1e492a166788a48a16f292485b8e709b2f39dc6a88e42a01b33e48064db59b6a33e667c8a6194c20f8a64ecd79180a40b2548c47508122db285fd05b14a2241c5a990be95672f7c5594a6194c22a4464e859f1ae2339c6cb8a851812364c778890b123e3d5c63a8ec10dd1365e7d38d9695232a146c98a911b2e3c447788a6f18ea3b043744a91950a364c5489153181244546938d5915422a946c58a671aa200345848e8294cf30247ac867b14ce341a542ca9122a62a145588eea950b2a146be8b551b2e3bc45308a850b3e32746be8a911e2232ac7c5901d095e2b1c6774cab94c22a142cf8c9d1e223bc467f8cab1522454c6488d57169a3f0428988ab170a1ed43548ef31d023c9c0dd8ef7180e3a0a519c51311563bca5aaca9122a632445198b549f8344546738ef1121622ac2898fa71b2e44047e04fa79a4e3e9c6ac4a8599b6324454282ed184235c46738a9122a62a5c64f8a611f4e35646938d9722d240746508c9d1a46369c66d8d7119220bb408c8ce71522454c54b8f711e3237bc5e78cb318a23f9c618830d158d45a673d9168950b2a146b88ce71e9239b45348a65148a32445489153152e2ea451f8a77199929165bd8a4519222a448a98a97150a41dc6b88ce717ae336c6b88ce71f4e35645238a411522454c6488c9f14c237f45ec8a971bda29f25eccd231cea32745a68a9122a635c46738fa71ab229045ec8ff71b6e308488a8dad19720e1c6638ce5088e377c6738fa71ab229046108c911522454c54b86f718323f9c80e87df13c6352c66b4ddfa0b602841f78c91152e377c5808c5315da30cc4b885b3109631a25ebcb6d153e380c7754d2797ae349a650d115182212bc6504c5398a63fe472b4ddf87de377a542ccdb184235c46738f491cda29a45328a9122a6324464f8a61150a296452a8a5714a23e9c5bd905b16da35645228a41148e42546738fa71ab232445368d79203a3f9c2f58b61200e362284acd231cea32745ec8dad1bfa2d341f790949bfb2a5c44c86ff1bfa2a045764bd99216335a803c90b19ad35fe6bf8cc7200e32425ebca9122a628cc6488bd717b2430c3588b951dd539be8578ec2980b255c5b64a919de22a444858c051cde339c6b8859f14c232745488ef108923d2c6cb8ea7198e317c18090b120be398262fceeb156e2a4477884491d4e331c1808e611882115c62f8d2f14ce2944683505f93524072602cc21197139be66d8ef1121639bc54884491e96365c6488c9f14c23f9c7d38ff7180a417c5cd8d23193a2a241808cc7184232e25cdcfa71ab22e6c693505f9d4e31d47e04e6f9dd62adc5488e6f203a3d2c6cb90b120be3bc42248ea715b6331c1808c5f1cc22a845528c4108ae34245288ed8a1b315ac6f5505f952239bc80e8f4b1b2e298464e859f216235c46738fa718bd2a4613c8ef09cdf3bc42248ea71cde26a47308301198e2a42737ccdb1cde3bc42248eeb1d4e327c5308c9d0b3e2adc6b88ce7181e2a446a88cc7103600341808fc11cc2417c6208d2321b229446c68c211856434a86ccc0f21b230848694e6f94c23bc47758e6f1de2349472f4e6f98a21d347378d1e9a4b0c046638a91981e2c1272fcef108923bac7538a611cbe39845488c4113521dcc68f8c9d1a4a167c50c8d7119ce3584528905a9ac33dfc6b04f4b9e96296c609830d158e428a609cc131de23d2c3738d5119dd304e66d901d1de211247758a5b18263d2c7538c91193e29845998d0d19b6296c753901d1de23d2c6488c9f14c20c0477b8d7f1f82156c7d98c071b56196464e859f1a46421c6594d0d9cbe39845488c411f82156c6d5865900b6347c64e8cf91a4a167c68684a9143235c47a28fd919ce2db45288a6d1d5a416c6918c2b0b1e4504272837b1bba3ba47b04a5b9e963bc452d8301198e33ba52dccdb14c2296c7758ab71de2112464e859f1ae2339c7a48d1f1ef240747a58ea7193e398462087731f82156c5a38fb309ca28541bd8ddd19f622546d54b479a462d1c37d8d2514323f647fe8b711a0e29442d58d8c968f3a9c7a58b4694b7) (ReplayFast.packedGroup 6 0x37e27f4cc0919263fa2632c41318c93a7e5538b831d3d3a1e74390a71b5e2f5467f8a631a46316c6788cff0b3e35c46738a631a4632446088c5b15263274761880b177232346df8f5d012a416c79c4cf199e23f746484bd59fda33fc7438daf14c6348c8538c5b17aa33a45288a9919fe167c6b88ce71522341c7ba8f731a3e2f145e48c331966444454c8a911eea2edc5e28f7320a644e45b69051003e3a72888c27122221ba46de83869fbb33fc2cf8d7119ce3c6464e8cb31d86300c4058bb9191a3d7468c4bb9952630ac2f58f7520a62ee45b68fdd1eee34da6decdbd19ca2bd45778eb69d3b046474e4d3999be202c646cd51191a34e440d801515d536be8538c911b5e3a1c73a8ad315a2316c67f859f1e3232cc7ce8eb90dd136be6488daf13b62b4c5688ba11c863ae43744daf9b5e2b4c5688fef1d721ba26d7cfcf18222b4c5688fe91d721ba282dcab518a2222c6fc87411a3d3fa62e689db1c8644447f48d1ea14f3a1c67f90a714c6348c82d8daf19fe3a1c5318d23167a2e4c628888b123e07b468f8f3915362ad43a08c551bf12e4e6488cff0b3e2cf46b88ce718223a1c5318d23172633fc2cf8d7119ce36dc60890f90dd20e1c6a88dbd0dce301c6a886e719fe167c6b88ce71836384c88e8cdb1e123b0c1868b711e6d4476549911d229232cc70a8c68980f3afc6038c2b19b63c24761880b1b2638741868dd10cb23d047a68d1e980f2a4c88e91491966301c63450f999fe167c6b88ce721f2406c66d8ec297272e4c761880b21f235446468d3910361b9c00a907b1b2637445758c2b19fe167c6b88ce71d0e298c691902d1f02398c5b68f3721a2414a6d7ccf11b5e314467b90211d8936be67f859f1ae2339c6d78cf1184a2f3c6988a850dd20e1c6a88c8d1a7236f4672881b002a32445498b931d86303c405901f15d63af46159087199e32cc619810b04e22bd46348eb7052e32da542d0f91d862e4c6484bcf99fe167c6b88ce719e22f3c7618c0f101643e46a88c8d1a72206c00a8aeb0bd63af45428ab317c12f3e54d8bcf180a2f7c7ba4c0590fa3012575caeb1f7639ca5c9ccdb172531560f58c6c967b2cf448f8d18967b324459e8ce719fe167c6b84b3d99fe3a1c5318d2317aa2cf46088cdb1d86202c87c8d5110361b9c784907b1d792cf659e8cff0b3e44746598c55182209c461883871aa2206c3738c95152630a46bc8bfd21d62db4619811914ae3e047c18e031ba22fcc73886fb1c253256761880b1b2637447c08b6d11263254829907b1b4e3cda59ecd31205b33fc2cf8e8714c6348c88e8cb3205a30c46a886e7070e36f466386e9167a3afc6038ec0a05b3b0c5c9cb9315262f3c6bc902d1b922db483a909319a62b042db507b861a17ac83d501b99fe167c88e8cb304e231b466f81eb205a3b0a66dcd791809416e67f8e8714c6348c674905b19e2336c6288cf71a622f7c80d4cdb99fe167c82d8d7119e23a1c648913199ce44c46018cdaa293042c4148f72a0b7416c6484d078ca215dc6da4ce999fe167c6748d06a0b730447f68cff1d0e298c691859f20b6222c68f91491ae2339a82dcc111fda33fc5318d230b3e35c4673905b19b6452489c8d1f1882060c483810f1a9237146088f391cc613bc79b84af14621b9c6a88c211eb5294667f859f14a23fca898cfed19fe298c6918ce720b6336c8a48d1f1862331c18091312192352486c8a51156a060c6c650d99a6217e40358e60a2732944549913916da36cc20490d91b69452682d826f0aee294489c8db51b662db266dccff14c6348c2cf905b1966336c8a48b6ca14f2b4c56890a718a23ef47fa90a69f7b3ef475a8eb90dd13ef64ed8ad315a232445d08e431d721ba27facc5115a62b447fa8eb90dd12dc65908cd697433f3c7438e7519fe167c6b88ce717422dc468350a7a14e3ef47a48c9115a62b447438d9714aa390c75c86e89b2f365c5d489da9d8b34c468f8ab50e822a6c6fc8bdf83d62f82853c9db214e3fbc5688ad31d721ba2853ca85214e2f7c5f04f4995a22b4c7a48e431d721ba27a4cc9119fe167c6b88ce71e92276c7438e7517422dc46834fe981763b147f44b7196e2300c7a38c2d19652e8667f859f1ae2339c7a48ba11d8a3ff45298e8f17c1295660889db19fe2f5473a8fcf152629548538b711c062eec68381191ede41344ab8ec4975329545d48cff1d0e2f5473a8fcf152630445b88d07209a2e847628e8f179e3b5c4ab8ea31d4244747c0900d1e9e2f0a5b8cfed1b663c945b84e879f7a3a1a5d5ca9720f933e667f859f1ae2339c5a7c0bb169d3f3e67c8fcea09b33e48268ffc99b7336c67c8baa9ceb33e473a8cdaa01b40347cc4dd194c2374267fccf919fd3ef667c8fbc9a9329846a44d1f99f2347a6dacdb5201a2dea659ccb319b53a2e6da900d1d153c968068db50fb63c92743ce87160a33e47438c51181a418462d90a50c561a1c5b28a49023e3af468f8fcd0cf63d6476086e89f9b33e467f859f19d2341c7e68ea51aa941866288fed20c2369464b8c0d0cf63d643748d51001a3ecc7604c97992e00348778cee9b4b31446d24b05960a44145428c5b1d4a35ba582cc0919e2314468c8b0518ea3b043744a3394c20f8437f8c691a922d0c5194f258dee2dea64bccf9201a36d468f8c0b1d86325c792506199f2)) (q (ReplayFast.packedGroup 5 0x3c64659910d1d721ba2531cc9114c639d473b8e87210a347c62c8ab7157e3ce453786e92012385a79ccf3916ba346255bcc5b210a347c55b88ad1fc22a5c7298bab1bde37e46db88491ac6319273bce7714a2302c7618e87210a347c6008f37210a347c6bf84470cf6302462c88ad1fc22a5c5e3907d186e352405083ef1fa206544558de49fa33f4462381a515293cde79b867b1812037462381a5001a36846a88e4f0a8241e279bcf3721263a1c7f68cff0b3e35c46598ce716da14643d78da917622e747268db4975731644568baa952b00346d08e4e94a33fb467f859f14a233a454a8d7119ce3a1c8428d1f15523bc46748e87210a347c7928ab11d853bc677886f70fb636d2778cec31de2428461589291e6e241c5a98d1716da1ef454f8e029de300346a88a6f1de139de74389db1cee447c6a88c51226d36de7e88ebd121606545378db714660e1a79bcfd11e6e31d47314ab1955222b45588e53153a2c240068d5114de3bc2584cc0921422c244948c691b6e3af254ec8891539298e6488cff14c639d47e78e771aa23fa2531ca631a46429c6998cd9156a324c62d8c091faa19ec6ab8cd71a9206547ae83ef11561ba46638eb1088e352c6f2815918293f567318b5d1fa9324e68f8c931cc62d745244ab59a6633648538ce9156a398c5ae8fd49a6733fc2cf8d7119ce429c6048d330dd21b6475f8f7b1a3e2d3c761828919be0eb46354ebf9fda33a475f8cff0b3e35c467390a714a233a40168b21005a30246f58f25185639bc3748d5119623b02590cabf16423cdc85f890716a642bc5b686e9131640246ad4ebf9d7e347a7bdc02d1ef534ce7438d331d822b0c73890b11d3d2ad654a8c5b1d0e2ad40c18dfb07c242dc8588e9ea14f3fb48538d1f1d7e33a46058cf91d85302e6048c0b0512202c0068a15190a36845c88aea9d7f15dc3288db499273a1c64986b10baa3a7a853cc091d0e31648538ebf0cf63da433d8c09005a3d643748d51001a311c70b8d6b1d813da666c8e630a92115c7ac8d51198e00341808f690f36398275fd0a719d23afc0168fed19fe167c6b88ce71ebe2bdc3ed86f71b693afe66c8e630a923d7c63a8ebea14f33fc2cf8d7119ce429c66c8a97156a30247438c591afe335c5378d51001a42847b48c2b08f637ac6238f41208e22242e48d491bf60fbc6294deb952e3fb46748a51030637ac811856b16da36cc6da50a7805a30247af8af71e4a19ec7ac8d51001a2c247604f259fda3c946744af7805a30247378d51001a2c247604b219642335a63ac27918ea3b047afcc090dd21b647af4c01980209c457b800c99272ad454b874112fa) (q (ReplayFast.packedGroup 3 0x298c5698c5b01fe11fc6368ebd1a62346467b908495a729f45318e8719222b4c7614f2194c63a1c7908ce918b631b467b8c3519fe167c6488d712261421622490851a3e26a467a8c9b1cc13b0e8428d1e99d333a45314f2194c63a1c7908ce914c53c8607f8c6d1a6133a67908ce894fb298c53e8c9099cf33fc2cf8d7119ce3b0c7f680bb026e36d2636c02718d93b0e7618c25203d2a4e5498e8717a233fc2cf8f191eea32cc6158d71180609c46738c9d1a723b0a53ece8715262f4453e8e87004e31b45244a7d94fa2e0a790ce8719fe167c7908d7119cd2e0e7438b83154e292456b8e8a95a72b4c5688cff0b3e) (ReplayFast.packedGroup 1 0x7438a6314fa31b468c80ff1a6233dc790847f1d7a1dcc62d890b089239841808cc7197219ec6738d1e94fb29f47908a631526324253eca7d1d0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1004040000001000040182045000000000040440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1004040000001000040182045000000000040440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b126 : plus l z d 126 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 126 = true ↔ _s 61 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 61 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  exact peel_all [9,34,58,66,77,102,106,114,156,158,162,169,175,176,186,204,234,242,252] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b57,b78,b79,b81,b84,b87,b88,b93,b102,b117,b121,b126]) rfl
