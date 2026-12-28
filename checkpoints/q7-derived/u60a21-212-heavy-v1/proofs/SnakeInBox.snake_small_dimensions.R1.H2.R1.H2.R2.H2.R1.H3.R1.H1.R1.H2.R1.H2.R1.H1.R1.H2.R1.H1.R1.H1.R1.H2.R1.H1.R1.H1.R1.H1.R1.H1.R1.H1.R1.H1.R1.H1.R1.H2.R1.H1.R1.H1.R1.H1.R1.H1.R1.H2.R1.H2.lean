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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 110512261243017)) (leaf 469282267927)) (.fork (leaf 42686259806) (leaf 56335047))) (.fork (.fork (leaf 53598585) (leaf 132507191861423)) (.fork (leaf 871577492225609516479488393248) (leaf 57072417)))) (.fork (.fork (.fork (leaf 4391265) (leaf 118211393167559)) (.fork (leaf 99509359501333) (leaf 4407683))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 133)) (.fork (leaf 99509627953173) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 585)) (leaf 30238650343447)) (.fork (leaf 70926889607261) (leaf 69825498701903))) (.fork (.fork (leaf 16079800114231795843) (leaf 43085619283)) (.fork (leaf 55401045) (leaf 4538849)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 822053845287149898848545570828)) (.fork (leaf 4211023) (leaf 132506789388489))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 70925010083873)) (.fork (leaf 58006419) (leaf 58039191))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(monoC true 29 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 931005867666333557036501762104)) (leaf 85214231765019)) (.fork (leaf 4530727) (leaf 51132995575837))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4227441)) (.fork (leaf 68727329169461) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 46440415236)) (.fork (leaf 1228113899115946189564484649072) (leaf 92919001391241))) (.fork (.fork (leaf 35738356211743) (leaf 134702322573365)) (.fork (leaf 124808194449539) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 96218475782191)) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775440055))) (.fork (.fork (leaf 139104664330421) (leaf 128108608643239)) (.fork (leaf 54303183) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 673) (leaf 70927023808625)) (.fork (leaf 4587985) (leaf 1148880900271092483464258715728))) (.fork (.fork (leaf 453979579121) (leaf 95119232573485)) (.fork (leaf 4292939) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1129071441495734758279226654792)) (leaf 62128917192777)) (.fork (leaf 132506789404841) (leaf 132506789404873))) (.fork (.fork (leaf 4292893) (leaf 1247920940039705221737177612408)) (.fork (leaf 139105067245805) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 55794309) (leaf 470758843163)) (.fork (leaf 29138736029701) (leaf 54712833))) (.fork (.fork (leaf 4374815) (leaf 70926889590897)) (.fork (leaf 54876693) (leaf 46734412161093))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4555257)) (leaf 841863303177095435342177665044)) (.fork (leaf 131403384741935) (leaf 70926084087873))) (.fork (.fork (leaf 70927023808577) (leaf 56711925)) (.fork (leaf 822053845287203943693542785036) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 812149115899509319876720771140)) (.fork (leaf 55073325) (leaf 140203773255855))) (.fork (.fork (leaf 54663675) (leaf 139104127590573)) (.fork (leaf 35737953542169) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 33538661785629)) (leaf 653673446877058986333161201670)) (.fork (leaf 990414902064898750246514917392) (leaf 58384719))) (.fork (.fork (leaf 435992208065) (leaf 460288582399)) (.fork (leaf 4309265) (leaf 4489713)))) (.fork (.fork (.fork (leaf 54860307) (leaf 4268551)) (.fork (leaf 11545476112387) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 55614063) (leaf 1193447346517305449837751713954)) (.fork (leaf 105015105675311) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 671)) (.fork (leaf 53823291506) (leaf 43433863553039))) (.fork (.fork (leaf 450892194535) (leaf 757673105447744466510940487698)) (.fork (leaf 4407703) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 123705863905425)) (.fork (leaf 138003407855771) (leaf 50064736314))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 767577834835439091427274178582)) (.fork (leaf 51944013910) (leaf 132506252353737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4276569)) (leaf 461765157637)) (.fork (leaf 58203051) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 40133852209159) (leaf 48185458718)) (.fork (leaf 4391247) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 31339772813337)) (.fork (leaf 4456905) (leaf 29139004497941))) (.fork (.fork (leaf 4506083) (leaf 62128917192721)) (.fork (leaf 1015176725534081272640691126410) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 55531042086981)) (leaf 55056939)) (.fork (leaf 53332689936415) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4587983) (leaf 68725987057741)) (.fork (leaf 767577834835439090877182820374) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 4309257) (leaf 141304224751809)) (.fork (leaf 4210975) (leaf 926053502751125314043747418166))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 136904298930389)) (.fork (leaf 127008023060679) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 136904835899561)) (leaf 653)) (.fork (leaf 464852542219) (leaf 47782756376))) (.fork (.fork (leaf 42334217805837) (leaf 26941189365777)) (.fork (leaf 80823433846787) (leaf 5218508)))) (.fork (.fork (.fork (leaf 56728311) (leaf 4301323)) (.fork (leaf 4538777) (leaf 136904298930391))) (.fork (.fork (leaf 4440533) (leaf 4587979)) (.fork (leaf 52822711) (leaf 4260209))))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 56138415)) (.fork (leaf 96214716899371) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 17044108140551) (leaf 66528306044981)) (.fork (leaf 58186665) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 43488321625)) (.fork (leaf 4506001) (leaf 26))) (.fork (.fork (leaf 92918464454791) (leaf 55417431)) (.fork (leaf 4260161) (leaf 4374849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1105924)) (leaf 105015105904687)) (.fork (leaf 136905641205941) (leaf 29140078338053))) (.fork (.fork (leaf 4227393) (leaf 452771472107)) (.fork (leaf 635) (leaf 4489645)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 1129071441495734758279361364040)) (.fork (leaf 52212482138) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 18143082831881) (leaf 44025258081)) (.fork (leaf 58384717) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4571537)) (.fork (leaf 56187573) (leaf 679))) (.fork (.fork (leaf 43756789853) (leaf 58384695)) (.fork (leaf 66526426767385) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4506063)) (.fork (leaf 58384761) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 58384665) (leaf 4456929)) (.fork (leaf 53332555767885) (leaf 18144022454287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 1030033818471898054197563752480)) (leaf 52231030431771)) (.fork (leaf 1049843277800734667185862017064) (leaf 50467438656))) (.fork (.fork (leaf 4407727) (leaf 475322802985)) (.fork (leaf 114912858284177) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 58384713) (leaf 41877512257)) (.fork (leaf 16079734143533146123) (leaf 7147429601283))) (.fork (.fork (leaf 67626206978075) (leaf 139105066262651)) (.fork (leaf 45501833335) (leaf 46173003905))))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 473980461859)) (.fork (leaf 128106594902153) (leaf 53614971))) (.fork (.fork (leaf 58384741) (leaf 4276553)) (.fork (leaf 827006209981051255601953816590) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 38655893521)) (.fork (leaf 70926889525345) (leaf 40266702889))) (.fork (.fork (leaf 4210971) (leaf 822053845287203942044074016780)) (.fork (leaf 110512261111943) (leaf 141304224768237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 66528305913909)) (leaf 141304224555201)) (.fork (leaf 44535388905489) (leaf 54319569))) (.fork (.fork (leaf 4506097) (leaf 1109271653573446052925511303232)) (.fork (leaf 35738356211759) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 455590388467)) (.fork (leaf 4432411) (leaf 4424137))) (.fork (.fork (leaf 4571585) (leaf 54483429)) (.fork (leaf 4587977) (leaf 4571571))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 56924943)) (leaf 64328209031237)) (.fork (leaf 51132995575877) (leaf 432904823479))) (.fork (.fork (leaf 56367819) (leaf 69827109511255)) (.fork (leaf 69825364418591) (leaf 4358445)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 1064700371882249584611865968782)) (.fork (leaf 583) (leaf 43891023967))) (.fork (.fork (leaf 4374801) (leaf 470624609051)) (.fork (leaf 4587989) (leaf 4555261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53332287348761)) (leaf 55958169)) (.fork (leaf 140203907735727) (leaf 99513654517813))) (.fork (.fork (leaf 51809779796) (leaf 8246941245443)) (.fork (leaf 1228113899115955198964373258352) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 54680061)) (.fork (leaf 76425118900227) (leaf 53332555735117))) (.fork (.fork (leaf 4424097) (leaf 134702322065461)) (.fork (leaf 134702322458677) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 85218258313243)) (.fork (leaf 4235779) (leaf 4465183))) (.fork (.fork (leaf 4440523) (leaf 110512261177481)) (.fork (leaf 53331750395977) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 136904835915977)) (.fork (leaf 4555201) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4571573) (leaf 4440549)) (.fork (leaf 4407743) (leaf 4309347))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 56515293)) (leaf 58383297)) (.fork (leaf 53795217) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 4243787) (leaf 742796666782183246296282071052)) (.fork (leaf 131407143526567) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 4407735) (leaf 136903762026697)) (.fork (leaf 4309329) (leaf 58384687))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 106115288703145)) (.fork (leaf 48934106603603) (leaf 55040553))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4325755)) (.fork (leaf 141304358969569) (leaf 62129722662957))) (.fork (.fork (leaf 106115288719541) (leaf 47245819920)) (.fork (leaf 39033266823171) (leaf 822053844696854088489839919116)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 56351433)) (.fork (leaf 4497955) (leaf 47830836387863))) (.fork (.fork (leaf 4276601) (leaf 4342033)) (.fork (leaf 439079592649) (leaf 99509896421429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 53975463)) (leaf 99513654485013)) (.fork (leaf 4243795) (leaf 4243797))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 681)) (.fork (leaf 792339658304644129070137081888) (leaf 4374835)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 55433817)) (.fork (leaf 85214097530891) (leaf 127004935774343))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 451160662759)) (.fork (leaf 70926620958785) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1143928535577245169356555534414)) (.fork (leaf 25840603750407) (leaf 42951385169))) (.fork (.fork (leaf 4424185) (leaf 80823165411331)) (.fork (leaf 645) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4522419)) (.fork (leaf 105015105871919) (leaf 85222151577731))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 53328528777233)) (.fork (leaf 629) (leaf 836910939368709853920291733522))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 99517815234611)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4391295) (leaf 4260121))) (.fork (.fork (leaf 99509627953203) (leaf 55024167)) (.fork (leaf 473846227747) (leaf 44531361898505)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 4260129)) (.fork (leaf 120406926319643) (leaf 4292929))) (.fork (.fork (leaf 134702591025205) (leaf 478410187567)) (.fork (leaf 46732801122309) (leaf 56875785))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140204577906811)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53330676293663) (leaf 131404458745903))) (.fork (.fork (leaf 100616656707719) (leaf 4440451)) (.fork (leaf 35736342732817) (leaf 625)))) (.fork (.fork (.fork (leaf 601) (leaf 4260225)) (.fork (leaf 30238247673863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 62129856700463)) (.fork (leaf 1084509830362490931464203714614) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 871577492225609516479219892256)) (leaf 53942691)) (.fork (leaf 48051224604) (leaf 132506252353681))) (.fork (.fork (leaf 42145980485) (leaf 62129722466349)) (.fork (leaf 69826572574767) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 4399639) (leaf 72018749874179)) (.fork (leaf 4473335) (leaf 4522393))) (.fork (.fork (leaf 53017886822) (leaf 4456897)) (.fork (leaf 911196408632676376074215096368) (leaf 53332287234073))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 136901614280857)) (.fork (leaf 693292364427837485998026178580) (leaf 53689057392))) (.fork (.fork (leaf 55530505183301) (leaf 1228113899115955196763739390064)) (.fork (leaf 4325759) (leaf 58219437)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 440690401997)) (.fork (leaf 593) (leaf 139105067032699))) (.fork (.fork (leaf 53330676293661) (leaf 69825364353055)) (.fork (leaf 58384685) (leaf 54843921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(monoC true 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 54499815)) (leaf 135804116164759)) (.fork (leaf 57662313) (leaf 472235418401))) (.fork (.fork (leaf 54696447) (leaf 5021748)) (.fork (leaf 123710025162959) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 463241732871)) (.fork (leaf 110511187435657) (leaf 100617327796375))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 442032743119)) (.fork (leaf 4440531) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4358453)) (.fork (leaf 45636067449) (leaf 96216999387271))) (.fork (.fork (leaf 94018647187587) (leaf 70927023825007)) (.fork (leaf 139100905971885) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 96218610196615)) (.fork (leaf 4555177) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 51407077454) (leaf 4260217)) (.fork (leaf 955748349207967563039883952259) (leaf 140203907735783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 44535120011273)) (leaf 4571547)) (.fork (leaf 44) (leaf 452637237995))) (.fork (.fork (leaf 141304224686273) (leaf 4235779)) (.fork (leaf 4227373) (leaf 4211019)))) (.fork (.fork (.fork (leaf 4407763) (leaf 35736342700049)) (.fork (leaf 655) (leaf 85214097530899))) (.fork (.fork (leaf 107211712913411) (leaf 4456873)) (.fork (leaf 1143928535060736335292688089166) (leaf 443777786579))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 139105067180253)) (.fork (leaf 4588017) (leaf 13745036271621))) (.fork (.fork (leaf 4571561) (leaf 56498907)) (.fork (leaf 68725718556749) (leaf 649)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4538755)) (.fork (leaf 136905372803273) (leaf 52642485))) (.fork (.fork (leaf 461496689413) (leaf 141304224751857)) (.fork (leaf 53330676293649) (leaf 135805726941411))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 437468783299)) (leaf 39035280089091)) (.fork (leaf 70927023349823) (leaf 5014111))) (.fork (.fork (leaf 4276597) (leaf 4489627)) (.fork (leaf 665) (leaf 131403384938543)))) (.fork (.fork (.fork (leaf 689) (leaf 135805190037671)) (.fork (leaf 136904298930329) (leaf 4342045))) (.fork (.fork (leaf 4292987) (leaf 131405532487823)) (.fork (leaf 4497955) (leaf 123708011454617))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 138003542139035)) (leaf 1109271653573455062324326301760)) (.fork (leaf 50601672770) (leaf 4972590))) (.fork (.fork (leaf 4456857) (leaf 53746059)) (.fork (leaf 4522421) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 57269049)) (.fork (leaf 1030033819615609698666218127392) (leaf 55974555))) (.fork (.fork (leaf 56548065) (leaf 64328208916533)) (.fork (leaf 4440573) (leaf 4268551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 7129)) (leaf 136905372803301)) (.fork (leaf 1134023806189555049689116655690) (leaf 38521659407))) (.fork (.fork (leaf 119311307448517) (leaf 467805692693)) (.fork (leaf 4342093) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 4473219) (leaf 792339655980340863884071403552)) (.fork (leaf 123709622509721) (leaf 53385567))) (.fork (.fork (leaf 4489613) (leaf 39192829977)) (.fork (leaf 98416693764227) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4210991)) (.fork (leaf 58022805) (leaf 4571565))) (.fork (.fork (leaf 123708011454609) (leaf 42414448713)) (.fork (leaf 4407759) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 15976151900248694787)) (.fork (leaf 4243835) (leaf 4473337))) (.fork (.fork (leaf 42334217707533) (leaf 4243757)) (.fork (leaf 45631544647683) (leaf 29139004465157))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 132507057823917)) (leaf 127005875314855)) (.fork (leaf 457201197817) (leaf 55810695))) (.fork (.fork (leaf 69826438094895) (leaf 172)) (.fork (leaf 52883652708) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 40133315338247)) (.fork (leaf 4325697) (leaf 137997233135739))) (.fork (.fork (leaf 57056031) (leaf 55990941)) (.fork (leaf 132505178546321) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4473257)) (leaf 95115071070253)) (.fork (leaf 66526426865689) (leaf 85218258280459))) (.fork (.fork (leaf 128108608430249) (leaf 46732801155093)) (.fork (leaf 132507192074449) (leaf 53221707)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 123709622067353)) (.fork (leaf 935920755438411884356153589818) (leaf 466060649233))) (.fork (.fork (leaf 123709085573265) (leaf 463107498759)) (.fork (leaf 114912455172233) (leaf 53332555702301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 980510172086854270676569718796)) (leaf 861672762837928402911926845468)) (.fork (leaf 137997233119323) (leaf 226))) (.fork (.fork (leaf 53330676293657) (leaf 4342113)) (.fork (leaf 80814775779332) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4522389)) (.fork (leaf 70927023611969) (leaf 4456951))) (.fork (.fork (leaf 53565813) (leaf 4424081)) (.fork (leaf 66526426865737) (leaf 26940249612297))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4505997)) (.fork (leaf 1005271995260933923337441165334) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4374827) (leaf 136903762043081)) (.fork (leaf 457066963705) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 472369652513)) (.fork (leaf 4342047) (leaf 4588003))) (.fork (.fork (leaf 469013799703) (leaf 53188935)) (.fork (leaf 454248047345) (leaf 137997098901595))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 141303419248833)) (leaf 140200686117039)) (.fork (leaf 4334095) (leaf 125906229502117))) (.fork (.fork (leaf 67626072629275) (leaf 990414902064898750246649135120)) (.fork (leaf 141302345244833) (leaf 56154801)))) (.fork (.fork (.fork (leaf 4588029) (leaf 53582199)) (.fork (leaf 4342091) (leaf 4211043))) (.fork (.fork (leaf 4538769) (leaf 127005875364007)) (.fork (leaf 464718308107) (leaf 4522395))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4407779)) (leaf 4456953)) (.fork (leaf 53008689) (leaf 467671458581))) (.fork (.fork (leaf 62127843418129) (leaf 136903761928345)) (.fork (leaf 434515632827) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 35737416605713)) (.fork (leaf 56908557) (leaf 39058595863))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1129071441200555326253214793800)) (.fork (leaf 4407783) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 106115288703129)) (leaf 111610833232003)) (.fork (leaf 99515801968661) (leaf 54893079))) (.fork (.fork (leaf 105015642841239) (leaf 698225385127853240133640929290)) (.fork (leaf 1129071441495703231432567619656) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 58384669)) (.fork (leaf 931005867408065628105368862776) (leaf 4374811))) (.fork (.fork (leaf 69827243728991) (leaf 466194883345)) (.fork (leaf 35736342749201) (leaf 12644987756547))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 26939175854089)) (.fork (leaf 4211071) (leaf 66527500738633))) (.fork (.fork (leaf 48453926946) (leaf 4243789)) (.fork (leaf 141304358985975) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 4522401) (leaf 85221614641283)) (.fork (leaf 101716973494325) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 53205321) (leaf 24740957921293)) (.fork (leaf 4588001) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 1188490447982663666200514658400)) (leaf 66526426882133)) (.fork (leaf 106113677861009) (leaf 139104933028021))) (.fork (.fork (leaf 4563499) (leaf 69825498701855)) (.fork (leaf 35737953558581) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 44535523156043)) (.fork (leaf 95117218521101) (leaf 135805324288227))) (.fork (.fork (leaf 136901614280873) (leaf 35738221977645)) (.fork (leaf 98) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 452368769771)) (.fork (leaf 4325729) (leaf 34638307647519))) (.fork (.fork (leaf 4407775) (leaf 141304224768245)) (.fork (leaf 68726792233005) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 62128917192781)) (.fork (leaf 130) (leaf 55531042054213))) (.fork (.fork (leaf 130303739125805) (leaf 132506252353743)) (.fork (leaf 136904298930377) (leaf 4506057))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 473711993635)) (leaf 131407143362735)) (.fork (leaf 58384725) (leaf 116008879808643))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4522493)) (.fork (leaf 72019286728707) (leaf 4243741)))) (.fork (.fork (.fork (leaf 154) (leaf 435857973953)) (.fork (leaf 136901614297269) (leaf 70927023743041))) (.fork (.fork (leaf 123709622493337) (leaf 4522489)) (.fork (leaf 443509318355) (leaf 69823216607263))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4440493)) (.fork (leaf 439213826761) (leaf 4555249))) (.fork (.fork (leaf 122) (leaf 4571545)) (.fork (leaf 57645927) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 99513654550581)) (.fork (leaf 85214231748619) (leaf 139103322218709))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 57252663)) (.fork (leaf 436126442177) (leaf 70927023824991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1228113899115955198962762645616)) (leaf 4473241)) (.fork (leaf 100617059377319) (leaf 62127843418185))) (.fork (.fork (leaf 470893077275) (leaf 57731139264581)) (.fork (leaf 4440461) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 25839664226311)) (.fork (leaf 4374813) (leaf 56695539))) (.fork (.fork (leaf 49796268086) (leaf 931005867666333557036501631032)) (.fork (leaf 132507192058031) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4489665)) (leaf 42336097181701)) (.fork (leaf 1079557465668652625655670014100) (leaf 53328528793617))) (.fork (.fork (leaf 54352341) (leaf 40133315338245)) (.fork (leaf 615) (leaf 43435608825863)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 851768033450220264447797690392)) (.fork (leaf 101716972740661) (leaf 441898509007))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 13745036271623)) (.fork (leaf 69827243532351) (leaf 66528037642313))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 85218258296859)) (leaf 101717107974313)) (.fork (leaf 4440475) (leaf 4407707))) (.fork (.fork (leaf 55450203) (leaf 66526963769417)) (.fork (leaf 123709622493385) (leaf 55630449)))) (.fork (.fork (.fork (leaf 4538825) (leaf 132505178595473)) (.fork (leaf 18143888236565) (leaf 141303956250849))) (.fork (.fork (leaf 96210421899303) (leaf 91818415939715)) (.fork (leaf 40669405231) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 132506789159081)) (.fork (leaf 4489725) (leaf 96210421899279))) (.fork (.fork (leaf 4538779) (leaf 53401953)) (.fork (leaf 99517413531813) (leaf 4538831)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 55827081)) (.fork (leaf 55530505150469) (leaf 58384753))) (.fork (.fork (leaf 623) (leaf 4440469)) (.fork (leaf 46843117578) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4260113)) (leaf 4399639)) (.fork (leaf 55528894341157) (leaf 440556167885))) (.fork (.fork (leaf 28039358603267) (leaf 117110136316053)) (.fork (leaf 455456154355) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 4227357)) (.fork (leaf 1158785629363652716749034520660) (leaf 72019286777859))) (.fork (.fork (leaf 136905372803241) (leaf 871577492225609515379708264480)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4596271)) (.fork (leaf 35737416622125) (leaf 460154348287))) (.fork (.fork (leaf 70925010280529) (leaf 4358465)) (.fork (leaf 1064700371365736244199323451438) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 54335955)) (.fork (leaf 4424105) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 136905775554777) (leaf 792339658304644129070137147424)) (.fork (leaf 4530727) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 30239724199943)) (leaf 4596271)) (.fork (leaf 1247920940039705221736103870584) (leaf 124808731320451))) (.fork (.fork (leaf 57285435) (leaf 62128917192783)) (.fork (leaf 54532587) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 24740957888517)) (.fork (leaf 70926621089897) (leaf 478275953455))) (.fork (.fork (leaf 4424177) (leaf 95110776053773)) (.fork (leaf 56171187) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53331750412365)) (.fork (leaf 641) (leaf 66524816023605))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 18143888236557)) (.fork (leaf 53778831) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 68725718491165)) (.fork (leaf 4432411) (leaf 134702859460661))) (.fork (.fork (leaf 141304224751841) (leaf 4334095)) (.fork (leaf 4210999) (leaf 58384705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 51129505521691)) (leaf 931005867666333555936184696888)) (.fork (leaf 4276505) (leaf 54628696190))) (.fork (.fork (leaf 136903762026649) (leaf 4276563)) (.fork (leaf 1059748007188411278803332268172) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 4456945)) (.fork (leaf 464449839883) (leaf 127008962797667))) (.fork (.fork (leaf 138003407790235) (leaf 37933755179011)) (.fork (leaf 4391267) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 841863304062557166928214392852)) (leaf 250)) (.fork (leaf 57105189) (leaf 136905775325399))) (.fork (.fork (leaf 96214717030447) (leaf 4473289)) (.fork (leaf 4309361) (leaf 1178586625400023222798062420060)))) (.fork (.fork (.fork (leaf 52828443) (leaf 4243739)) (.fork (leaf 4424129) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4489697) (leaf 817101480593356630685620125706)) (.fork (leaf 639) (leaf 69827109511223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 657)) (leaf 134705544077493)) (.fork (leaf 127008828317795) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1010224360840251973481186525208)) (.fork (leaf 56531679) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 4309293)) (.fork (leaf 58399683) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 135805190037703) (leaf 4243813)) (.fork (leaf 57088803) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 871577492225609516479488393296)) (.fork (leaf 127007083520135) (leaf 455858856691))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 141303956119745)) (.fork (leaf 136905372803303) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4538837) (leaf 136905641074869)) (.fork (leaf 4276533) (leaf 124807791796355))) (.fork (.fork (leaf 4358513) (leaf 41743278143)) (.fork (leaf 1158785629363639204299945443412) (leaf 737863646672391243276268879882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 123709085573321)) (leaf 70927023743073)) (.fork (leaf 575) (leaf 4440499))) (.fork (.fork (leaf 65426915254295) (leaf 53002939)) (.fork (leaf 437603017411) (leaf 48932092846089)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 125909315919971)) (.fork (leaf 437334549187) (leaf 4440541))) (.fork (.fork (leaf 44964896879) (leaf 18143619719177)) (.fork (leaf 70926889607285) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 911196409186092209084383756336)) (.fork (leaf 443643552467) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 53926305) (leaf 4440517)) (.fork (leaf 5014110) (leaf 53332287299657)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 96218744414255)) (.fork (leaf 140204713140347) (leaf 451026428647))) (.fork (.fork (leaf 47834058006599) (leaf 58384657)) (.fork (leaf 4325661) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4243805)) (leaf 56892171)) (.fork (leaf 95115071037453) (leaf 134702322327605))) (.fork (.fork (leaf 62125695672337) (leaf 55777923)) (.fork (leaf 1119166712108040132263515553860) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 4391291) (leaf 4391281)) (.fork (leaf 53959077) (leaf 16084238292916330507))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 437737251523)) (.fork (leaf 136905775440087) (leaf 66528440164409))))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 34637770743823)) (.fork (leaf 22541129293829) (leaf 123709622395033))) (.fork (.fork (leaf 95111044505613) (leaf 140200551833775)) (.fork (leaf 569) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 52228882915351)) (.fork (leaf 101716973658265) (leaf 35736342749209))) (.fork (.fork (leaf 106115691372719) (leaf 950815326183454880137596502112)) (.fork (leaf 822024830477183337389646970892) (leaf 633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25d421683bb02d5295e40181ea92f705ac389815f12f52956131830c94a729343074a518412098c186837b09221c92527c1b101221b0c3858601102a1f8421f84c313120ebc165838b065e13541db85930c2603e41214a4d904616324afc95f0111292e363897a92eb02644ba49798e5e25e2524c5810ec9259e1008966948f020c3dc4a458a6a0972521c65907712906070870e947f11c40cf4a3d860600a251dc82f0b3128e615e86c4946f10a40ac4a358efa13a2519c375012d28c63e48540945f09dc33a4a2d879e03f2515c319007d28a63ff8562944f0fd40964a258e9a12e2511c1e70bdd28861a3806a943f033437c4a1d85da004a50dc8410b45286616286ca942f1e1c27c4a15843e188a509c37f013d2846217896a941f05844b54a0d8f0225aa505c4ef12d5282610c896a940f186c4b54a058b020cfa501c96b06ba144a48fc91f12d52806236896a93ff066c4b549fd85fe25aa4fdc02512d527e6415896a93ef16544b549f5857625aa4f9c42712d527c60aa896a93df091c4b549ed92d618fc4b449eb92d60e944b449e992d61bdc4b449e792d606344b449e592d60bac4b449e392d616844b449e192d6182c28949df92d60d9c28949dd8b0201a24edc51712d527662c0883293af16041ee82da93ab170c4b449d3864225a24e8c80512d1273e2b48968917f22fc4b449cd92d2166c11e49cb8f9625a24e4c67712d1271e1e88968938b1cac4b449c3891225a24e0c31b12d126fe4b585a512d126f64b582c712d126ee3668968937325a421a896a936f25a427d896a936b25a4312896a936725ac1c08968936325a4050896a935f25a43ea896a935b25a4140896a935725a4406896a935325a410b823c934f25a430c823c934b25a4115896a93470e344b449a1815625a24cfc7e312d126762a9896893370a444b449998d1225a24cbc53f084a11a430081fd0e160494361873706e601924cac66f0485264e16a840692c3258423c8270931f25ec4ba842d0d8e02644b249918e4a154421f898909220dec4c88961126a261c14c838b04e20b2c23c83af043a041c4c7499184c60c34138498f880206b24c4c701126a26224c6c1f30359262e38089898eae06b24c3c82311b608242c68962930b1f344c1c48b100526063c384f9046125fe3d2897f10aa215c39f83e700da0ea24bfc95d0dfa033c322806d0e7e216c1f3497d92ea10b404c897d110608b24bec5430d8e14224bdc54312eb06cc4bcc6a303d61e944bb897910ae216c4ba497992f2092c2f986a3053e07ac3f3806d11ee0f9a4bcc0cf07521bf44ae88550e7e23c447983e70fce147c14f85f292ef216442e89759032257439f89738c8a1bf24b6c70109861d5c325896c92e31424441822c92df0d2c1f3496d862624c40d6496b8f46259a4b4c51d12cf180c1af49658a12220c1164963929a183a4b0c7c112bf1db441182ae92bb1604250495b86d6113a4acc47d089d255e188844e92ab00d422749538ff2113a4a8c55b089d253e22786ed02f5253622782df02f5252e2e885129293014428949479026144a4a2c4830c65250e0d7863292830c54319493f8ffa18ca49ec5610c6524ee34d86329273030c31949378b6218ca49ac633045e0e6a499c6330fd60e6a498c6330d1e0e6a497c44f031e02ea496c44f05e202ea495c44f002e02ea494c44f108602ea493c6330c6e0b6a492c63307420b6a491c63301820b6a490c6330dde0b6a48fc7b50a25247618785129237144c019823c9233144c0ed823c922f144c2f0823c922b0e2405d491381761f7c374491181760a34374490f817618ec16d490d81760e8c16d490b8176031416d490981761bd416d490785b610ac05d490585b6057405d490385b61dfc05d490185b613ac05d48ff80320b6a47ec5a705b523ee16d8739000123e616d81bd000123de16d8329000123d616d804d000123ce16d8575000123c616d82a5000123be1e3817a91db03c40bd48eb835605ea474c7fb02f5239e2ae817a91cb09040bd48e3873e05ea470c17b109a113a46fc17b0b72113a46ec2d302f5236e0bd8233089d23660bd87f3089d235e0bd8693089d23561ad823c91a701dc11e48d18a5a08f2467c65504792336222839a9197141c1cd48c98736127c31948c783920e6a462c17b02161ba2461c17b0e661ba2460c17b03721ba245fc831047922f609f823c91771d6c11e48b9899608f245bc7af047922d6294823c9167095c11e48b1847a018c28948af8a2a08f2456c23d047e144a455c23d08a6144a454c23d02fe144a453c23d0b6e144a452c23d0166144a451c4390dd1228627f86e8913f0294374489d8fb21ba244dc80f0dd122662bb86e8912f0a9c37448958a561ba2449c6e90ca602ea448c6e901b602ea447c6e908ca02ea446c6e905f602ea445c6e9003e02ea444c6e9104e02ea443c6e9056a02ea442c6e90d7a02ea441c6e9084202ea440c6e907c6000243fc6e9022e000243ec23d0536144a43dc129047921e63a5823c90ef12dc11e487583c608f2439c5eb047921c6201800090df0d54000486d80e60002435c7ab000121a6292800090cf163c000486585620002431c6b900012186000871705b5217e000869705b52176000874305b5216e00084ad05b52166000833b05b5215e000806105b52156000879d05b5) (ReplayFast.packedGroup 6 0x2b4e1eb8002958f164c1ed8ac692d728ec2cb88e903392bde31c815106692be657c8af701f2019425a867f0c7a18a4224897907221f3408e896a95f3051412c80230c261dec2c98065076e0c9c57c4aaf8e42013a580c725061a2b9a588c32d01a5218e41d87d095af0cbc56b4b138b8a1c92578c70d08d619f42a38af11626218c39489671622190c3e986210ce22c044698aaf15b206c425a888910b2253c14c8ad3090a05ac2f48a8695a7090c47d893314de1f9c0b5831303d62b4c5438523100617a42d583d5007a00ec314867f15662a9403248658d860dca559c2cb0b560e2c01d832f03761d840924aaf911219f42a3816b155e2acc1a0829915be06c425a8ad310b2219424283170bd2265c5414865848623ec5378a870fce07ac2f48803007a0f544cb862895072a0c4bc8628956724444898ab290c72c443108add15b22b6c39489670c8619c404886c30e162c4c4d3886310ca11ac0cc8af116122224386854716222c0451b87d31162234c468894f05322b2c11483af0a46070c2618313156227843368a0d15a2164c10980650d822a2c586832703ba2c2c0924a8b807600741c5832f09aa1d8432b812503ba1e7c280805b00ce2a2c57185e49617102432b4ad195ba2b6c11481c3028a0edc29884d503ba0cbc5868ad107152c4e4d3886310ca11ac0cc8af1117e2c4c31081bf092e0f7c132820b0d1612bc45788d3118d2a860538b0382360b72588c1990e1a2c42589cb131606090c47c88fb156605aa581c4850bd22a1c0b5490f9462243a589c9a710c62194235819915e22c24589496d85aa153a584c8bf11aa13dc45781bf095e17dc1ef4b1395e222fc0cc846b10c6269c5898a89092e0f7c132820b0d1612bc45788d3118d2c4e578888903321c34235854714262c4c3388b011162234c4688b09146e253c14c896d156219b458181dd154200ec56c866d0bb60244361870b161a0c4c29182cb07160cbc3b08125140629dc3ac8a0f16152c4e321872912cd2c463948b0912ce19c43214b0f8782258e1b486b712c52c362ed8a0314ee1d645068b0b820a1c6c110853a92db0244361870b0c0220543f0896d087d2c2645f888910ca219c4318857037e125c1ef826504161cf40228755160f28ac2e74aa195b62b6404886c30e16180440a87e1003a16ac1c58523065e0c4c26a8761076e04942c9821300ca016c3cf8aa093d3176c5018a770eb2123c3eb830708f60f0c38d89e9160b24044ec4b0395ba2b6c56c822903860244361865709aa0cbc1c582cb003a148c01d8b0306252c0645f886710c6269c4578b010e8a28ac3b7832309812c0e0a280910d86195c29884090b26049410980650f3e1fc45504b01917e22244338863134e215c457833d0e8a09943b7873d0646173c2604a5194a209c257fca5104e12bf630e866c95f7034c3364af9881204924b5c59d00b225aa57bc14504b2008c109877b0b2603e41db84b5081218f4092844903760e44314811d12f201643e684d715eb097c2ce4af388120eda578c6670c861ca44b34aa193c228443608aa095df164c5634aed950625e44bb862895d708843ed4ae98b8a17ea573c37b092129ee53d879495cb280c38d4ae38cca123a4bbc9df12ed2ac64b084f315612b8612f811d00b2135a4b4ca2112d12b7e3f0881492d7135c12f4969869217c44b4810d12d52b764228adb849e2b6609b8ab5956a258410e4ad789aa03e41db8ad58b26184a569c377057e097c55fcabf09ad2b4600e803a95970244361870b0c0220543f082cb0b560e2c01d832f09aa1d841db81250b262b2a567c593065e2b3626a83b69597084c19380649593262c369803a958f084c0324ac5861a257c0464ac38f1219ea560c4370af52afe02c86f1023a18f4224839093d70e4408e8058925b0bdc09c490f921e249c496818093d327a44f5891c957b03543c64abb8f2a2ae630280b1094a207255bc64b087d2ad608387249567220c2848aa70de12a86033881115421792558c4910e492abe555845b0de12ab652083ac955714344bdc7ed03a216141b0897a9553206439f4aa794960eec302881d094a02c43ca80c70bd206c424284b50c7a11241c8811d00b2135c12f859d0f9a122c4b2875312de1f9c40181eb14de090a552c3730e161b0a551c43702f92a863328288953f298c2d64a9d866a18e254dc2d50e612a661eb8104952f277c0bb4a95926a06b2549c1ff15231bc40c3863d0dbd2a3e4a6860f149a294426183af129e0b2c1c58298951b278449982cf0b5a0a143eb868108f6275c480890512392a2e023866c91fb113447e8238951322fc4cf87d3037d2a1e4be83bb0c0a207425280b10f2a031c3784a8594ae1f9a541c7cd085a0eec540c6050de2207406384a50f2a02c253fc8f107cd29f62458617045929ee06386f094bf297c4294a7994da1cc253bca410eb21404403497793fa1b924b7c85f12de25da53ac9cd049a194419a4965857e159c24587cd0c2e16744b24a7389ba1b92538c72912cd29be47a88f912fd29b616a885294d7280c1a685f50c721414202803a94d30bdc1b14a678f120b92532c43708b1298e33281a894c3153c52fc2d50021297642982d5108d263e01e85e902d6263c1dd8605103a12940588795018e1bc24c2c883110a14243f3859d1309296e3e6848a94b3)) (q (ReplayFast.packedGroup 6 0x220c378863d08920e4408e805909ae097c2ce85089693289448f86d70616110a4f4c9e9167a151c5a480650426164c1db84d5065e253c4c8824311120a6456e81c3028a0964011877b01f22d2c54a816a93d327a459e8547169201941098593076e13541978889129e0a644a68a51149a183c4af899104862b740e1814504b2008c3bd80f90a62267c43b88bf165612ac0df87f707da177c5588b4b02d62bc413f8a13142e269c59d8763145e006c0a580e7115e19b40ee80ed0a022a1c3a489df153a2bdc523808d032e2c3411c49e9967a151c5a480650426164c1db84d5065e222426183af05960e2c4a782989693253c5a44b218e52259c32188b5146e22243618b2b07da2ac414c8add0386051450b8877117e269c590801b0296039c457866d03ba252445289e891570b543714b4995e2285c4448b3d01222d2459585df10ee1ca44b38643116a1d8c55888ab053209fc5098b2d00761ca44b38af1142e2cac2ef88770c8622d43b18a2f156209fc509814b0cda25245454b0d82fa2c342b64b2d8d862b6c1c5832f09aa195c596499585322b740e1814504b2008c2738727132a184c4c88ace9517277c33684670eb22a2a5a4cb3d01221b0c444829916922bc413f88671426285c43b899f117e130c58983af05960e2c19784d50cae2a3c5a4886307822cf404888890532130c1d782cb07160cbc26a86c30cae1c2c3b088ab0c0220543f085ab007619fc578827f0a8e284c50b8877146e1ca44b386210c86049445a8b27116a2d2433f8af104fe151c5098a1710ee177c3b18a2f01ce07745a682dd0f12029c5a94b27882a2c9c4b182090a72283c4c58a2f0fe21d8c33685d511a20cb43b781ef155a2c445418a3d056e023405b800715462d324c5ca0f0cfe276c5a78b4d05ae16f416e82850fae1e2405e81a9014e262c14b804f0792243a547c1bf092e1cec1ef84ab04ca1f0c1058ae30e7a205c022861d0e52259c32188b50ec6052c073866d03ba2a3c2fc88b115a12a3e42b8b0696370cc45a3c5f705252a6e54d86e296a72abc4c54a95917218e43a48a8691572bc44338877133e22fc3e981bf07be082c0228a890ed222ac1a84ad795b616ac1c58ad7075e2ad454a4b518776292c2844b4b929e2d240b58b3d15e219f413f8547142621dc4cf88bf11120a6456e81c3028a09640118b4b16a22ac43788b2b0bbe12ac16c8b531692267c43b8a130a8e09fc5788b3d11120a645a58b511562277c04886c3142e22fc2ef84ab037e28dc5a386c30e16222414c867f0e6e00ec56d838b065e1d843108124968f1ca44b38643116a1d8c5178b2d0cae1354197814b071619b456d8467007608e45a38b1a96a706fc0328a3704261dec2c983b70a621354204832f093a0e2c4c882cb15b6090c1d7803b01f22ad425a863d16a6277c4448883146a0a0c15181bb07e204944af808d151e27442a2850914960eec302881d094a02c436f8a93108e0e0c42989770472081c51e8187138a0aaa5a9cb53142e190c45a8763162e25dc3b581ac96a71ca44b34a938f06289448f8b310a0a2a4c52389c50b0d2cb60a580e70cda07744a48b2c955f054c5574b17945e214c1c181cf163619b458b808703b92d4604886c30e16180440a888905321f844ef8a25123e130c1d782cb0b560e2c01d832f0f0613541db8593042601945a7823910a60e0c42384050a092d3e0a9898a969b25dc3b5898a962f1e0c512891f05ae214c0018285070608841b88627108e073c35686d7162e1ec40ff831d1216286448a88f101ed2d2e5a588b50c861ca44b34b4b95e22a22547ca8f04e12d2659e80910d861c2c3008815111210fc3f0894f05312d1e53681ce968b0bdc04a4b4393b61cdc2974b41861a082413148638e0217ec392827110c61712588c66d11a22c424ecc84f12be27440464aa793a6213a544ca1710ee1da454487630e7612c440b498d926a14fc212846900fa15f4147878d131a1c942e289df13ee211c1c18853047228f4372854f0b5a1f5c23d8307123e248c49088f909be2a9c1cc891f13ee277c47c85ad108e1f5c1c1830708f6214c37284df13b12a9e571837b0c3a12444c4843f0da627643f0803b0ad620543e186010f521c2c06f86c306e60194233867f0cda070440f81dd11a217341d649d993b20d4459fc8b112392cf60b58b3d167e2a9c378498d931a064a553c883154e142259ec8f916792cfe47d8b3d96122a1a59dc6430e52259a59cc5c503e52cde30080de966b099400488dc96671c0421f4b31944a1e0c36b4b2f9242248c2e54b2d8cda2b4602d8ad096572b8c1bd84910e492ca6519884e964f2b8c30e894f05321f8421f8b138e022c4c2fd4b25886e0612591c3f30c712c8629886570b261354309832f01f226441214ad193be14042338ad1008d2c7e4c4843e95af2b5c1214b1d94861822580c4d50cae07724afc95f160209c2573cae70e492c6e405878308192c66378863d08912c5e02b830b10352c561e0860f0d6e0da2571c4150412098c18682709617294426183af05960e2c4a782989557116c555497b82e225ea56dcadb003925864b084f295bb2b741144ad995b2148a55acab508012c3621b827c95170a84568ca7904712b2e3e8883b04e12c261218997890a17a2541ca470eb22bea552c9fd0f0614bc3728ab38d5a) (ReplayFast.packedGroup 6 0x28bc3704b6d93c2019a5b5ca290b952da6520804696cf284c2184b65942e05ba5abc9cd16ad24a64948a370e9d2c9e48f8b26947324ac51c8614949728945254b63917e06fa597ca29165d2a965148aa492ef287c4bb49e7948a279a4eec90913b929365228a4c96c328cc37589b908a12d4e5a9833296bf247c4fc8b2696bb29041504b5b824a1d843854b558c9e2d525acc3d709b12d5e51280550406128a589c9db162526164b7848b130a097c0b54b55926a2c72598ca210ce52b8651083cc9227285c1a982510a15265e28188fb11f2245252cca590bd21bc40d88485096a265c31e81eb0892244c1c88ae102d529ce4ef8a1f03d229ca56bc71111662b5a554c3f10e16174c300485b945a039253fc51f04960ea453f885b10ae2aa253fca7f16612d2e3158691066e2d2a58bc02304b221860a28add83862b7405482cb129e0ebc43084c295572aac3784abb85960e2a52cc6f115762962549c57d00fa2a0e2348b11884a14fc4ae4995824e26264a7898915ee2652430caf70531257601e85e912212a1e54385e9090a23ec121497d92fa05aa543ca8702d5265e537824294af295c4cb895c94af23e4121497d877625f24aeca8702d525ce4b9895c9317262c52b886110ae258a4c5c85f16a61f9a4b1c81912fd2d4e5a9896301761d7416d496392c61ba435f80ba92c700043bb82da96a72d4c4b1800109c60b6a4b1c6e9057202ea5a9c0bb02820b6a5a6ca45046d25be53781eb11f623e42b388030ea625bc3f34b27944a1412431c6470ed2009a547ca2d08e92c4e51989271242043c505869890ef287c4ef8a1710ee1b72567ca1700221cc42858251008d2c3628c82d095ef236c5284b3b948e17fa4bac97504592c864818905098925c650d81fa9497273407188b303992bb647a8243090a17a450d816b0ea22bb252cc16b077629645258970965b0cb41d64a899166273435d832d0c9207345a3cb47069d25ee063897a953b29144dc89b3104129ae561818a967f28740214aff918a2304468844707fd263e40184ba92cf052c46881f096931f0c2f188ae93b31a1c40a4af98c021c2a562cac504e12ac650f8ab09313130c1d782cb0152070c0a282590046139c393866f0c26090c2c98989076e10fc26a8551065d2cc606783a90dfa1cfc42a895c94a329444afc94d14a52d3e2fb8330930712140f049eb93d6135a4c2c2bf0c2e08b252ac91f144a1b5a4c3c98714aa09c24b2c1b109692446543816a9227244c48882bf12ca26143a9822d12de185c4c187e6949b01744da86b09577031c55d4a8b87ae0ba243bca5f0dc92ac6350897693cf0e5c4f3879695af28944e686ff138e128a595c9df0dca297c4c04a61954a29844c0486b943621ac1364a718c8629c257dc8df15f5293e3a48638952b082429c49e982a61ad43cc4afb929e222459e80910d861c2c300881505321f8457d89e910ce151c44d85f515ba070c0a2825900462a540328a4f16560e6456b803b156201fc13f8a1310ee0d4445888d10cda1fc45454aa59242248c0e04a9584261dec2c980f9076e090c26a8991065d2bee4f4834d02d62bec25a867d02d61bc454a89e90bea222414c8b3d0a8e2a9403282130b260edc26a832f07162b6c01d8b0b149a0b2c4c8816b1426219c13f867d0f6601fc5a7889b069a28741d78ab512be090c444829916561b9c11d83ed0de22ac456e81c302d6267c4418509166228d414181bb13b22be2598cb3116920e0c42989770ed606b2598c3a71662211c1c1885312ee1dac0d64b31923e21dc45f89a710ae1414523856f10160234598866c952b2a543144afb8c721d245434aa582d627a41a68aa511122cf404886c30e16180440a82990fc221dc50988670a8e09fc0b589e900fe2d3c59583991562226c1a68a1d123e2bec2d58ad906a222c446888d30cda0c4c4f086c1027a283428285ad00161f5c110869f0bca0f0c08280670e360a843cf87f10e9d2bee33e816b0de212d457d89e90bea00ec3948967167a284c433854704fe19f40b587b300fe2d3c59586e707da2ac444d834d143a285c4c78a4d15fd2bee54a8628954b18e43a48a86931b0a14425893696632344457845f114a1fbc3918173118e105c1c7498f8cfe247c4ef88890532263c43b88bf134e190c5a483830146101c42987b104721b944858a3d08ce0bd426e84df0cda2cc42d6898d0fae275c23d8901123a22c4457826907592d26321891f13be140c38c88471692141417a840b0832291c4058aa50c1e19b4484832d122a2bec4808b3e969f0244361870b0c02205444482990fc210fc26183af059616ac1c5832f09aa0edc2c9821300ca2d3c5358749150d29ae4ef8a1d0472214c1c1884714d527a64f488b50c861ca44b349e993d22bc44338a1710ee267c45f888910ae13dc46a81bf092e1cec1ef82650f86082c39e8817008a1d8c2fc80e7160d27a64a789e89697051c3de49e995e219f44f48629142e21dc4cf88bf16962cac2ef84ab0ec606fc54e8af115112a7659e809111120a643788ab102d609fc2a38a13153a0194596803b16422cea54ec88905322b740e1814504b2008c109877b0b260edc26a832f1322090c07c8b3b896a2a564bc87cd110618f42248391023a016426b825f0b3a14225a5c67d13d218a44bc816b11120a6452784b50f9a))) (q (q (ReplayFast.packedGroup 6 0x2ba24e9c9d31965336e5ad895c99b3146c5c24cd795662e6266acc5b14f9334e4688be899a3219453e4ccb98b6332a667c9ff11f933365a88c59110625d2665c97919823012664c9ff14e5331e5e5883510ca220c56c4cc590b22174661c81918c933064418af4952727645498af9197f2f3452c4cbd8e46321265dc9d5190932e60428bbc996f315455e4cb5956a314a659cbc9154e0e545184cb194f62ae2657cbcd1955325e64b8aca995b222462c8974995706c458484b5157e3262654c88912ea3284447886514fa25bc56a8af5194f12d455f4c9f93d62b5464f4ca59212242c4b848db91b623de54a8ca3929a294a448cca11122223c4448ca30436219453e898e9947328444788891945263e4c788f70aaa159c09848f791e623dc4bf4ca390ca25e2650cb0d1695327e25a8b18993b27dc63448ad826a22b43aa4c9b93ee081c0ff8c6914ba295264cc8891309292662d8a7c9127224c4488b530396292264bc8db161d325664a888f15e93256444897492e7014c1f3873f0fce155410a86790b7e25ca524c81900a62922595ca1f165528ce02983e70e7e1f9c18f8a329927014c1f3873f0aaa01044b94c91939a289418284a294ef252453b4ae591be046c3e28ae4991f26ac05687350ae1323622b87850139322e4d5853d009215c25b9c9a9096216bc5b94c8991be19941e18ae4990f199430f809c990b26a40bc8b729907237c1338ae49903237c0458ae498ff13d404e4aff8c0e21e457f49e993be287c1fc89e898fb242c50c827294eb22ec5128a74960f23145834c7b918228dc2194c79939a28942eb4c77939a289402a4c75939a289419a4c73939a28940e64c71939a28942514c6f944a247c2214c6d944a247c3c74c6b9446071a634c9df143e1b9254bca1f152d319e4ef8a1f0f3123f650f89df11f9220650f89df047124be50f89df089928ae4928a2b125e088a518ca3111021fd2582c87d07ae11cc5824c6580a60f9c39f8567146527764d286650bce2772631c87d0cca0c1c5824c61934a12cc4ee4c5f90fa068c5824a05944e24845024c5d937e12a408181b496db232433285e516d926563788187132a14642da497b8de225ec0c34b0d8de226545864af582d62bd42844b5196a205aa5a5cb4b02d5316e0b5825f057d31660b583bb0859315e116862909da0f524bcc22d0c52185c4bc4ad9845a13b40804b41968209c255dc31305322b6455d4983862600ec56c85aa956f2adc1894abd957a0c4a56dc29900762b6c1c54add85320ebc55d4adf95be0a62549ca93051e0a62588c12503ba2c443b080de95072a0c0fe812495e7049456e8af290c3218429881dc966f077459b8b10962f090c0328b170ef603e2555c2430c72260c5554ad584862b5407c4865805a142254aca9501192576032886512b92ce63928b3903592586392866d12c21242574cae90e4931563ab81ac956b2ad40d64c5380760ebc2d5498980761c043694b2393122c8a463c5f70fca231a628c5f70529313e2fb80c8989b17dc1a74c4b8bee01124ddc4a905de26ea624c4a903a9311e2548808988b12a42874c43895215e2620c4a9041d30fe08d8850926f0f5c0c48936987b0b541564895815a1aac44a4b63815a0a1c5b14c3b815a1fa261cc0ad038930de3db845d137522be3db8745115d30d63db81ee98671edc2ab49ef88ae07944f7491d88ae198c48e491588ae10f448a4c3185ee0f2c07a4c2f85ee189c48a4c2d85ee056a615c2f707c930a617b837091c314f413588e0984f14f416486ce984b14f40fc8894984714f40174c218a7a0b0260fc53d0e79307629e83f6983714f423148dd89620b8c46e4c19896200544dd4c178962133c44a4c1589621cec5b14c13896220fa608c4b10c69303e2588234981b12c42b54c0b89620452604c629042a09ea603c62906ee0f52602c6290f9a25e253fc7e70aaa0c7c098498f8fce15544c78a7e980719940078936980319943d089ee97ff199423d891c97fb1994113891493af19942a689d697f7199434f4bf98cca0e725fbc66502c92fd6332855e97e708344704bf186da23825f7c0bf11b92fb60c188dc97d7115446e4be987da22ba5f3c2f30d9d2f960888b6297c70f7c5b14be18d062d8a5efc49716c52f762558b6297b71bcc49b4bd9868627ba5ebc71912392f560b3891497a71e2c48a4bd189fa275a5e7c1930f192f36361809097970ddc080497387f625ca519c75312e70d2c4b94acf94822b3a530ca2914c12b4650f8ad090c728ec4314aaf94522aba5a1ca1b16852a9e5198aa6979328cc0024bc79482201a5e2ca410ad92f0e5208324945b28b41304bc1945a0ef25dfca2d0cbd2ef650b87929777285c2854bb9942e1b725dbca2f00bd2ed651a84c6976728d409d4bb1943a00c25d7ca45081d2eb651983ee975729143174ba994661a625d3ca3302412e965198296974728ec3574ba1943601ea5cfca3b08192e76514832a973728a40e04b99943614ba5cbca2909312e565228820944328840974b93948a14425c8ca45016d2e3e50e8838971b28741614b8b947620b25c4ca1b04d92e1e51d846e970b28ec1804b83948a161a5c0ca2d06f12dfe52080d296fb290422f4b7b9476165a5bcca3b004d2dde51484d096eb29043244b7391921b625b8ca170ec52386470866896df) (ReplayFast.packedGroup 6 0x289458f894f13220cbc5668d5312de296c47d88f917622214441888710ca2bd45e98c2f179635744f58aeb034a35546898b19171a28bc25a84d30362353c5778a1315492ec6512894f11f623e45d88c2f034a2e326a4cbc514f233f2683c94d14a52ec6512894f13220cbc5668d53106a25bc47d88f919aa29f456c8bd3185e27ac6898aeb034a2c645d884b509a606c46838a2f142620f46a44d07963e354c6834d0993922d5c4a68a5295ef34c44f58af71a122f3457c8d511a652bde0d884b5163134266848af71ab6222469d8b1f129e2b9c6b28d0f1a6227ac69a84db12c135960b189391ac727ac6984d6195be2c646a1caf9096a2f340d84d09929e356c4418d3b1aa634c44f58b19096a06c44328d091796344a57bcaf7036212d46988b1913d52bde6ad888915ee2f3457c894f15bd2bde57b8d5b1a762c7c5738ae3168225346a187f714a634f468781571a4e26cc5258a709a7b354c69e896e9a2f2f2c58c8d1694ff2bbc0d84d378fee22e44398d3718ed2bde57b894f13220cbc5668d5b110e220c4428d3b145e28d46a9892311f623e44908a6f10ca2f4c5e58aeb14fe353c5778a1317352bde0d884b5163227ac6984d5d95ce2b8c3fb8b41110a25bc47d8a6f1796301c53f89c711722d5c4af4d5b9a76354c41a8ad91ab6357457b8b1f0aa20cbc5668ca91a76354c41a8ad91ab625bc66a89eb1aba358457b8b1f15be29646998bcc9ac32be45e681b1096a2c6257bc96f19aa27ac57b894f15ce2c6469a8939096a25840b181b1179a2be456f84db1a1d357e0428b649abb35744b78cd513d634543fb8d5314fa34ec4328d5f1aa625bc53e886519aa27ac68a87f7106a2b646ad84f118ae2b5c5384d5f9312055c6928a709abb354c41a8ad91ab625bc66a89eb1a7628bc51a892311f623e44908af7129e2c644c884b51a860cbc0d88c57159a2f3427880ff15f22f4c56f8aeb1a1e2e6c3af8aee9ab734ec689896f19aa27ac4a78b19096a06c4684c991065e2b345178a3511f623e45e98d09040a2bba568c80115a135265528aee9a7734ec6a48d5b1aaa356c4418d5310ca2f2a6aacd1311722bc42ef8d1513d634c26adc96f19aa27ac6ad8bcd15f2355469d8d5312de20d456c8d1314fa341c58f4d5b836212d458c4d5993da2e426abc67d0b8e072a6aac551065e2b34654894f15bd354657b894f15bd341e43288751a0d354e5868b4a9a9334c44f58d531a91353e2498547039535260d884b51631354e6a98d3b1a6227ac68a85df146a23ec47a8b1f129e264449c832f159a35246898a131a9e22144438af1117a25844fb8afb1466124c6a88aee9a9f34ec6898b1f12de353c53e4d538aa2354c1978acd1951354e5e68af9129e2b7a6a8c4671a7d353e5868b4b1a1a21926a6c96f11f623d43c188651a56222c4468d058cfa34126a5c501178135265868b4b106a2f2c56c888310c9351620f870711ed34fe491892115422e726a3c5cd16fd34566808bcf15c6325c5738b19163e12d40d88bcd15f2253c56f4af190e6221c44288fb11ea2dc45788d149a7734ec5738b0d1696253c4c8832f159a2b8c3738af7146a25bc47d88f9168225345298d3113d62c6425a81b1179a2be456f8d471a762bdc4a78d3113d62c6425a81b1179a2be456f8b0d169625bc6a18d3f1a762bdc4a78ae7168225345298d3113d62c6425a81b1179a2be456f8ae30fee34646a28a709a8f24e469a821b02c625845e98d2b1a1e2bac3d68aef1a4629c451e832d116e23445564d459166038c63a4d4395ce2d044a68a5315c61fdc4e38b57116629c269acb0d169626441978acd146a25bc47d88f9163224e425a821b02c606c45e98d2b179a2bac57c8adf1a1e1eb403a8aef1a6a2b126a0c4f71a7134fe6878d3d89e234aa69dcb1f0aa20cbc5668ca91a6227ac58c84b503622f3457c894f15bd34e64cc887b17b934de4d98bdc9a6b0bf46914d3395f22c7c2a8832f159a32a44a78ade9a6325bc6968a5a9a5f25bc52d8b1913d634b657a888319a934ae41a8c57180e34a644188649a4f21ec3e98bdc9a4b22cc3888c749a47248c4908b9d07a62e5a690c923124215943848b9c9a3f23442e68aac95432a844404d1d85662c3a68dcac50bfa281c0cb8c8908962e4268ccb1f0566294268bc9eb18b534564348a329a2723ec53788f5192729fc42c885d10be324a688cab5156d343e49a8cb49a1b21d46834d0b849217345c04d0995d6284c5524d0795ce2b8c2ef8d0314e12a0e4c8832f12222a0c5ad8caf995e2b7a682c5c71465340e45a80fb16e12626680893518aa2622680c91113b22a4c57c8cae975b249c4908a0f175933fe4358b398136072a5e7cbcf126a2ce267ec207125d33ee4988ab699f33284447888910ca25e267bcaf7098533d64ff892e99e72b9c57186e7116229444a48a7112c222dc30380f31659288641b8a2099e3102c6374cef8ed624ba676c931156933ae444888f15ea25d24c6c30518e524e65918b189657246c4fe86a1130200444c98ca513fa1a8448d898100222cac54585b30ed624e447c8ce8927327f4536888112722632674c94f17a52a6e5c88a9b16b92da62808b6899cf291c67289610a022f1a672c6bb12bd338e4ae8af90aa22b7c1978a59159a2bba670caf512e9337e62c897499bb316c4bc4cb39596)) (q (ReplayFast.packedGroup 6 0x26145cf8a371a7234aa673c93913d634c24c2c94f177e23ec47c8b5f17fa16b268dcb1f15ce2b8c4778d5d10f635ac5388d0f0fee253c4c8832f16822efc4598d1b130a34244a68d13158a294c073814b140e038c5ab896118ea26cc4a48bdd146e32242ec848f173e339c2e48b109ad723bc5178b1f15ce2b8c2ef8a711ada354c4418865179525ce435809b12e5357643d8d5c9adb344c45a8af09a3729c44778b1f15ce2b8c2ef88b315e2261658f8ae715c61fdc5a08a711166342456288ef1a1e354c41a887b129a294c0718b5718ea26f44d989c717ba302451b8283130a252468d4af195e2344a477cd0f12de23bc66a89eb1ada101449c8a71148e2c7c5738ae30fee2d044598d0918ea2b14071825514a535b658f8d6d12c225bc66a89eb163212d40d8894f13220cbc5668ae7168229c469d8aef016a35a41c28d6b07b62b1452884e112bd35ae5098aa49adb18b44b78cd513d62efc5388d6d12de335453e8a710c5a27ac4a78bbf1aa623ec47c8a1317a621945458a99130235aa6b6c9391ad209f45de891b178e2d743268c6d00162a2c5098912977b253c47d88f917a62f545458a67177a0ec463649819302244c6b649819482260448d82a09adb246c5e34a5191a22c7c5738ae30dce24d449988b7156a2adc3918b75065a2942699c6071a652a9e3c88aa69ad72c7c5738ae30fee2d045df88b30e2234246388ac5137a27044ca819719fa2a8c536827d00222f1450ac251177934ee58f896114e222dc4688ae715c61b9c49a89330c0e2ad455b80f3165a294269aca71163e253c4c8832f159a2b9c57186e7126a24cc5e68aef1602173455a8d35156d3416042814914ca2ef2477cd53106a25bc4778a7d15b2355c68948ef963e343c4778ae715c61b9c6a9883512de24d44998a7d15b2315c6898d05148e34ec4b088d1117a052c5be8ab5156e1c8c0fb8ac49a0b21d458f8d0512c2052c50a4d69929e23ec47c89149acf27945934d35919e03cc5564d579aa62194445888d1aad2cbe4fb8b2e9a772c7c5738ae30fee2d0440586a712722b1445c8d089ab713844af4d33963e2b9c57186e7126a24cc5be8d1181e6344250acb1f15ce2b8c2ef8d5314e2340c4324d599ab22e62682c875163e2c6425a81b1179a253c4c8832f159a2b9c57185df11f623e453888b51a0a28545b8820514262bbc33f8aa5122a0e1250ac8b5163e2c6425a81b1179a2b9c57187f7129e26441978bbf1246249450a87730cce19c45808501178205243b38b2515862d7c5e3893911622734495cc7113622fa2682c8b5145e176c5b88671160123be4b789eb19a931e64fb8b269acb2c945934af788ce19fc69f4ab39566220265fcb19096a06c45e68af9129e2b7a5d8c641160134f620f895e977f2efc69e8d31176227aa59bcb37160232fa5d8c889163212d40d88bcd15f2253c56f4d3d977e2c7c5738ae31a7a2ec44cc8d26976334f458f8ae715c61e6c5a08bbf17622bdc69889eb1aca24e468c87d3170a1fdc69389b318f223bc4af4d659aa625bc10d8d2a9a7b2c7c5738ae30fee2d045d88d0f1a7a35944e38a7111662d5c4a68a52977f25bc66a89eb177e2f346828551065e2b346548af9129e2b7a5dfc1b1096a2c6252cc39313ee15945974d61929e3582657cc5b180d2cde2a8832f12222cdc5808cae96f70464619853317162dec28d8549166934166a9883512de341452c8cd514fa315c58f89eb163212d40d88bcd145e253c4c8832f17622efc26d847712c22c0447d88f917a62d646a54bbf963e2b9c57187f71762354c6878d6510ca2b5c5384d4b924624940428d4a9a0f22cc4e38c7694b32c7c5738ae30f362d044a78bb115ee354c4b788fb11f229640b18cd514fa2f5468789eb10ca341c58c84b503622f345df8a47163e2b9c5a08a37125625344f68a5315ca107c4a48960977f25ac4a68a5294b3341458f8ae715c61fdc6a9883512de335453e8c5713d6219449c8ad714e124ae5238b1f129e26441978ae716820f644a68b5b14a6283c5d6841f01de25844a48ae49a0b2c7c5738ae30fee2ec46a9896f09e2086c6988d0f14fa27ac43289391a3234945384d079716146c683498599ca25826aec9a10c422f725d8cbb11aba220c4b78a5b15ea27ac4448985179a06c425a8b18930b2be44a78ade976335746a68d13176208140738769145e15441978acd1aa620d44b7892311f623e44908985171a262453e8ca910ca338c445888d1426341462b84d317360e143428a6912562f3452c8914930b27ac4c2492b8aa20cbc491892515f22c0456f892b177e160c5164bb19a9a344c43a8d5312de2ec44f58d150bbe29f44328d0314e12ec666a896e9a5f2c8c6974b8d9aa2350c58c4d4d9aa620d456c4d5d9aba28bc6a68b1f129e26441978ae715c6354c4b788fb11f22e34689876901ce052c687896117621e0c1858bd317aa34ac54c8d39146e188453b894915ca283c5884bb1976224e44f58d30971b220c6a98865179535564cc8d269abb35346ae8d4d1106354c6898865179535764418b1f15ce2b8c2ef8d5310ca2f2c57888b514e134366378a5d19f935366a68d0f1aa620d44b78a7d15b2344c3b48b1f1aa634344324b2f88ce2a865508b2e9a0b23ec47a8d049a9b2ec46a9883512de34c453e8ad913d6344c6a689389763) (q (ReplayFast.packedGroup 6 0x287447d88f9175a04f45af8bfd0b592eb66a98bad18b621944f5896d12712eb65e58d13145e24d44998997156a2ada691cc09180e344c5888864975321bc5bb4d4b8cd62e5e4698c8492db354c41a8883177e0eac56c8d1296232234588499790ea2c7c5738ae307322efc4b788d302da0d4444d8a7c9623222c6a74d6d8d42220265dc8d319752a9614e867f154a0e145328085177532de6808935126603cc65b4ae58f76309a493c70911012ce60848b3892d7248c4928a3f0b9a2cdc0428bc094d72eec5358bc49373024c2f6811317012cde2a8832f166d34a620f832d16fd35366a98bcb1a5235325e3c8c1118a07c2567c9b1135e2fa243bc6a110ed2cd643d88b318ee31d44d980e317be237c59a4b2b8d422cac5678bc718d1339e58788bb139a30cc61a8ce718ea2dfc4d8871d115d23be4e38c70922718844d08c149737248c4908b9a9ac3261c6b04af793fa2bda5dfcbbf1a6227ac2a8832f159a32a465f4bc78e0611845e38a6b17752b3e5518a6d04fa00445678913178d2c3e35d8b0e99cf22ec5ab8b0e94c315945304b9b8cfe2e6a68cc68d18822e22495ca71139a177c3fb8b710ee6199c4954ce38aa20cbc566891115de32ac6714af790022bda651cb410566328a5dfcb1f177e3464673813d12c234f45384d199a3223bc5384d19927227ac6984bbf977e29c250acb5d178a246c50a4cff960225724afc77512bd2efe6738b1f15ce2b8c5a08bbf1a7a258467f88ef1a32349c6ae89b9134a26cc4cc896b145e0d9423b8927129e2644197892312422b946b68b011622265c4ae896d05fa2e5a493cac5129a294c3ba8949163e2b9c57182d9129e26441978927124235a40a483c504fa352c5ae8b11147a283c5d78a35175125ae68c8ce7163e2b9c5718d27136626e43e98d3d12c233fc16c879b129e26441978b4112d634646738b1f15ce2b8c6938999134a35744778cff129e2efc47d88f915ca27ec5938bfd0b5925ae562894d14a625243ba896b16f228d4293864111d62e5451e8d69070a09f46918b5d175a25725cbc495172d2eb62538b009acf25245038c8895cb253c4c8832f122225bc5278939036227ac5e68c5b16b6301c5898a01021e0f1456086a1173134664778b1f19ce34f44b08cff129e26441978acd12de33544f58b19127212d40d88d1906ca29645774d19963e25bc66a89eb163212d40d88bcd11de24e46738d3d12c2253c4c8832f15ce2d045df8d19129e23e447d8bbf11de25bc66a89eb127227ec5938bfd0b593466562894d14a6252468c8a3707b22d6c5078ae5190203bc5928d67175935b64fd8b2700162d646a54d1999ce1dd458f896f14fa2b9c571879b1aa62de428d8864988b31141f048ef963e2b9c5a088b311de038c4a68a5299ff2c7c673894f13220cbc5738ae3177e354c41a8cff1a4e1f4c6ae89a51366266468c8d6d1a2e302425a8b2313f206c45e68b5b153e34226b6cce7163e2b9c57185df1ad635b267fcb1f19ce2b9c57185df1aa620d44b78a7d15b2344c43a87691a06219254fca9f164d34266738b1f129e26441978acd15ce2b8c3cd8b41124e24844a68a53141e2ea451a873712d60d945774d6b8ed2344a68ccce7163e2b9c57187f71166346463b4d3d963e2b9c57186e71682136c69e88b711a22dfc196894d14a5346e3388b7091df339c58f8ae715c61fdc68c8c749ab727ac6574a51963e2b9c5a08d5b14a1339e6878b1f15ce29c46738a470eb2258452881f71589339e6738a7111de343c58f8ae715c6253c4c8832f16822efc6ae8d1b12c235ac6848cff1ad22ef453888b71a1e28bc0e980b51a6a06c425a8b1913d634c25decbbd1236355c5ad8bcd036212d458c89eb1a61342658f8ae715c623bc6ae8d0f129e26441978bbf1a122c7c68d896114e222dc6738d0f145e074c05a8d35036212d458c89eb1a6134266b483eb173e1bec5ad8bcd036212d458c89eb1a6135ae53888b70fee33944a68c7501c6294a68dcb1f15ce2b8c4778d5d19ce29c46878bbf0c5a346c6b58b1f15ce2b8c4778d5d14e2343c3fb894f13220cbc5a0896f116634244a68ac514a617241418b5716b6271c5e68ca7180d35ae67f8d69177a09f448d8bc70c9a0944636800b1516284c5dd4d1b9a1e339c3168b1f15ce2b8c4778d5d129e26441978bbf12de346c6878ce70c5a23bc43d8a71163e2b9c57187f716822efc4598d09129a2b145298949140e2d5c4d98bdd146e35aa68dcd1b1ad20fac5cf8985146e34e460386fb15e1355e01c8a0f190133fe51a88ef110e22146878b1f129e26441978acd15ce2b8c0ec891112de24e452789eb0362316c5e68b5b0b9206ec1938ac5180e2bbc4e5899919fd329e0d88ca718b52bc662d8b5b13d62f344b2c9651631346e49c89eb1a6135ae5cf8ae50e81339e53888ef11062c7c5738ae30bbe354c6738d6b14e223bc6878b1f1a362bc468d8a35163e2b9c57188ef1aba221c4428d0f129e26441978acd03b2354c41a88fb11ea2f2c68b84b503622f345ad85c903760c9c5628c0915de26644e58d5712e52bc668988b515e235a453b4ce792c2339c4328bca99cf344c0a58d6c95e32b9c5718d5d0bbe253c4c8832f1a262bc4073820516022c44193895c94ef09f453b4d1b9a362c7c5738ae311de35ac6878bbf1aa625bc6738d6907d6) (ReplayFast.packedGroup 6 0x25bc0378a489b1f2efc4b787a7149132465a58bbf192225ba65dc849197532ae3c18caa95272b4c5494d8d83fe31ba6bdcd7b1721362e5048947153535c633084e513cd28465088d709b13058c5934c8593aa233c36d80f31909361e17389a307b227545944d8593fa22026c1c09b15dd36062b28880927713841968b74969b2d3449d8b909aff05b45cb485f98de0bd44974c658266341a656c1e909ba2a5a65ec8cf139e32f26a3c7151a8d32ae4fd856f164d2a4e2dd8b90931f262c4c74d179a2e344a658cadd15ce130a5a8cb51161232c2574cb8d13d634c255ec9d916662bc44998abc979f27645e78af115d22cca586c83516972c345a549d993b22be45e68a93195632b242ec85d10b2206442f8c649afb262c4c78d7d131619f44c74d7d8b8e330a4b1ca57150e258a6bdcb6d0895327e4438c9f149135e653d8ad5149d35de3908ab49aeb260c6298d7392622ad26b8c9db1801334612681ed19a1249e20a8a95129a249a5a1ca5d125d216e042885a99231bfc6484d4993e635224c6c9c11319259e43a896695cb146c5724ad193fa2b42597c9f9165e200456986ad168534064e08d0095032a0460249d386fa274a6b7c13d15f92a065408c589303234c5f44d09916634226a3c8d1116e351a68dc8b501ce346a662cb51161232c24b1ccc512c52bc657889811112253c56f498195e22be45e68b5095e32bc45e68af9130215441978acd195126064a78ade92ff33144bf4a7791be2fba5edc01114ca29b454b815317b525ce46884db16fd2bc65848cb09a73024c1248c26991b05344f98af6958327f44ef8aa3158227bc6338ba10d3a32325edc02117b526163b48b7093d32b4c4f488fd004224da653c3ab18e1355e5848b9a977b0eac6814d5193ee23f26b5c1ed049a33826b2c3ab069a338263ec6470bea305a614cc29168a31f2542c0d100de3342648c8650f4e29f2680c3051a023242487c90f17493316662885f150934d664a89eb16322b5425a4d0b8a6e342a488c9f7122125b65718ae69443270c1668a209223244464e4af798d2244613c892e98fb2b84598808f18f92a7e5848a9f18092d464418b0916a1321e4d58c86996332c46a749219502353a5cdca5b153f32c462c49978ea213744bb4b5195022d42597c801193928ce40c8a32924f054458a4d09938232426a7cc5912e921de4fe8876962331c4680c5c118e533166628a84931f33144c74cad950232b2650cca1106a222462b4d538b5a16f44fc89eb1a2a1b9c5c68bbf143a2d7c5238b7d147a32dc67188011101348e6918bbf0b3e354c41a8d13179621944418ad89a47354c4b78d2b1a46353468988751a022f3c5888d231a9e338c6a68d131a122efc6a9896f124e2e345978865132e2cbc6a98865177e287454f8d2f13f2202c593800b15d6284c5cd4997931217d453e49279a9a344c4b78a5b13d62bd45df83ab1a5e27e44934b119622358457e8d1511a2052c1cc8bc7197d2c464f58d30953f2efc4b7834d14f92cbe5df83ab165e34ba6a7cd4d1a26354c6a74d239aa625bc6958a711a4622d443a8b1f129e26441978acd15ce2b8c5a08d09177e28744b78a5b153e348c6a982051622219449a8933132e2ad455b4a9f953e2efc6a9896f1242253c5df8a1d11f623e43ac891113f22c9c5fe85ac9223253c4c8832f177e354c4b7891112720eac432834d14f924465668bbf12de296c48889eb15ea0eac52781b115ee2bba490cd0f0c8e17d44328a7c953f258452888d11a7a052c5628d0f03ee280454f8af513d62c6425a81b115de2eb449c8b2700162bac5098b9a965f284c5974bad8dce1fdc5388ce516fe09a40a78acf18e5348e6a988351a262f2c432888315b1249e2338801154134266a9896f1a1229c45df8a1d1aa620d44b78b1f129e2b9c4c8832f159a249c4a78991065e2b345df8d53106a25bc6918bad1a46253c5df8a1d11f623e4490896d027a2d7c5fe85ac9243354c41a8d13179621944418ad8975b30246038d1318b621944f586471632343c5d684b4924f25845288d3d158a343c0fb8d3b124e28bc69d8b1f15ce29c44b08d3d1a1e294456281f7116e23444a78991065e2b3457186e716822efc50e896f14b6248c4908283140234d454f8af513d62c6425a81b1179a2bbc40f8b010b9a2ab45bf8a13147a33945ce89391aca0e1269acd53106a344c5e5886511062b62493cc09180e344c62d886513d60eac58c8939142612d44fd8b270362002c5778ad3124d34266a68d131a5621d45178d531a022f3c4b78a5b1a12338c69a8d0919c629c445a8a2f177e28746808bcf0c8e0eac69789f91ad635444c4881f166e34c44f58d611a2a2bf437388d1080a17345938aad1426002c51e8bbc9a6b219457a89eb1ac234541cc8d3513d62e345df896f0fe226242fa8a7c9a6b2bf44688bc7197d2ef656988809aa3354457c8bcd036212d458c89eb1a6135ae5df86470fe226246a88af9179a06c425a8b1913d634c2684cd531a9f2c44432896f14fa22144438d4e953f28045df8a1d11f623e454f8b2717fa16b254fcbbf075624e44f58d3092db253c4c8832f159a2efc4b78a5b12da253c4c8832f159a2efc48886470756343c5d68a4e92db2bd44f58b19127212d41fe81b11a1e1fc45774bad8fe229fa691cd53106a25bc691894f177e))))) (q (q (q (ReplayFast.packedGroup 6 0x27845084d29916e34a2685c0931a15346e43a8d1a9a6f0d3469b498d91662632489c87b1225359e2fe8d669987262c6614a5b9a5a296a485c90b121a2cc26b9cd991ae62f3a4bbc90313fa25dc2308a7092ef25dc2de82d715a61ab44b88b4b1206242c47f89d692e325c44848c2e95a329045684b3396662bc65788b4b969628b44f58d3096972d2c6914bbf939205445254b4b969627f45388bbf143a23ec56489eb1a6123ee316875916552b2656488fb11f22efc668896e91f304f449c48fb95922efc4b78cd1177e287447d88f9127231e45fe85ac96972efc50e8b4b1ab6365c4f58ac9158624e452c8c791322002c569886514262c7c5738b4113ee345416c8bbf143a326c44089d9132921964328ca119da2ce26cbcb4b19da25bc62d8d97195e301c6878ce914b22ce46714d5b9ab62a145644d5b93d632bc09e8ce895872efc4b781ed0266315a5a5c7590c5a2d2c5618d5b129e25bc697894f1b22324449c4d9193d634c2697cc0718b627ac6978b1f15ce364449a8933147a119c0cb8991158a33cc55a8ab69ab7356c5328a149a5f253c6978d8f13d63244650c96f19422b7c57c8bcd036212d458c4a1594e22efc50e8a1499fb27cc67e4d5b84fa25245ae4d9192de34546c88d5a929f18b4509894e93b328f40cb8ac512be27624c8c991065e2b34577896499d32b246744aa786fa2a9a564c9351592343c5c64a2d945a258457e8b1f1ac12766293893512662762674c9eb19d128b65168b1f1a9a2efc50e88fb11f229bc47a8aa1145e052c30387151926338c59b80850aca2eec61785b2954328b458f88d114e222dc55089891a9a2efc50e896f11f624d453788f5196e09a42e68b3718aa2af44d48cbf19da2efc45f8899113622bc14583231aa532fe66a89eb1a2a32fc43e88751926074c682896a997f0e645e38cbe996f32dc4f58d30996f28b458f88d114e222dc5508989159634543738aad16fe28f465b82b719c6350c4ff83db142634fa432c96f110a222c4328a7c99d3363c6974d53960e07c2550cd2314e22a844f58d309933096c5c34aa19a2a1b9c45b8a2d163e2efc4b788d109b62a845168b1f09b623445658d150dce326445b8935150a1a846a98a6319d22c4a550cd2f03da04cc3288c5716fa351c4fe86a1147a32dc59b8ce306722a82589cb7d1a8a2c4c5414ce991f623e451e8d8515a633a2516ca2d14e12a165df896f150a34aa657ccaf12dd34f64e48c72945b28b469e8b8d13d634c2516cd23145a2c1457380b514c20f6c5628a5115d128b65738bbf143a28b44fb840518f2002c4238c3d11562d64671896d147a1f1c5aa8ac492db2d64671860715ce234445b8b4112da1b9c5208b2d129a294a5accd2314822c1451689f715ce10145df8a1d18f2002c4238c3d115629445628b55147a2d6454588d1116e2d044b686e713220cbc6888991065e2efc50e8a2f0e2a181c65c8cfe9a2334445568b2d12ba28fc2e68a531602074c4914b5595a633f44a68a0717262d545c84a2d916e28b453f89eb1a6128b65c689eb1a612c1646888b715ce2d044b686e7177e287443e8b05148e07dc2028d47158a28b46ca8a51171a34bc59b89eb175a363c3038aa519c52c1647d88f917a6234445b896d0dce2b9c5698b051a2602d40e98a2f015e33946a385cd155a28f415b888113fe2b12689cd13116e2b9c5a08a51158a2534529832d15d624941f54aeb940e2bac48d8a41177e28745828ba3173e281c0158d6919012e7e5cf8d21187e2d2a690c9ff11a225b43738991065e2b340158d21172228f4556860715de06c425a8b191ac52e8e5df8a1d17460f6c69d81b1096a2c644f58d309a272e344f58d309b2b21f446888b715ce2d044b68d9518c616f443e88d1116e2b9c5a0896d177e23ec53788f51a5e2eb4689814b13d6324c5c68ad914a21e9c5628cf7161936566ca8bad1a5d36564c8832f159a052c3038d951a2d33de3848abb90023612516c8d1116e2b9c5a0896d145e2eb46974ce5916e26441978b37160234444ae4d3b93220cbc5668d3b15dd29fe4c8832f159a2c6449c84b519ca29fa492c8fb11f22452491c923124a28b2688c8d115ce2d044b686e714823444596894d14a5344649a89331a2128b63968a2c9a7b34f4687498193522602676cced12dd27664e289d894c32efc50e8a6099e7273c6bf4ced911a221c6364d4391b62c6456f8d4295072a0c62a8cbb157934ce1ec8b869a272efc4b78c5b19aa2f2c1a68d1299cb2c7c5738b4119ca34ca4eccbaf156a273c55b4d8f92de316c6c78c069933326456f8af9179a06c425a8b1898db219453e494f9696299c5df8a1d129e2eec53883b1027a31b25a5c8fb11f22f524a7c8fb11f22a2c5e94a9b940e252454d4cb1929e32c2668cb4b19a12a165a58a84998f2d2c6634ac99592276256ec94f15ba130c6768cf315752a0e4a78a829a572d2c6954adb929e154456d8cf718a52f3e4a78aba95fb2bf45e74c97992e2f3a586cb0d181124564a7891497a7253c5e94c2f929e30ba432cb4b10c92f564a78bd495b32c3456c4bfd929e2ff26ccc94f15b9315e5868c5695972b2c5e74adf929e2b7a4c8c94f1321365e4b788851491365653f84b49a6723446994d6f979e2b8c6b74d93979e04f457e84c9158936466978d1513d6363a657ccaf177e) (ReplayFast.packedGroup 6 0xcb420a8acb15822a542708b750a42365c1978acd15aa12d458c89eb10fe325c61287bb145223840388c49188e30d43d48a89167229343e78bb313ee27cc5ca4bb38f762b8c6968c531b2e0cbc5668ad5096a2c644f58c5b1796241c47587cf0a8a2b0c57389cf16e62ebc1738849176628cc666827502d22ae45f38d7915222874202841316862c9a4becbcd16a12a1e5438d97065e2b3468a897d11a226ac19684e116ea1ea46cb832f159a225c5778b0914ae25ec47888f3029a284c64e8c2f05ad25f66bc8ab912f9225e2028ae31b2e0cbc5668ad5096a2c644f58d2d06b20ecc5ad8a0f0df62db455b894b191216b463c8b9d8f06332a5b6c9cf183305b45b94a8789c22a1a68acbcd12ba2c244b18d5714ae2aac4bd88591a2a053420289f7131e36240f4800b15a63272621c8bf1886151456189cf16e62ebc60c884913322eca4dbc9cf05ce2dca54ec32d09c21f3c4a78ac2972b293c4bd4a4d95c626ac27088d116ea01c46248c43189a1ea42908d97065e34b44a78a4d172a2a745f88ab7146a26dc4e883450bda2db45ad8aa916020a243cf848114262e72470c8d115c626ac196841515962b0454a84e116ea01c462487a90a42280c6cb832f159a2b5425a8b1913d6241c64b88e109b626ac20a8acb15822a5427088d1065a2dd40388c491886313412d87a90a4222fc3e988971832273c56148e190fe30943dd851b11c21f3c2a28c8b15862b9c4e78b73151a2ebc51382e702da212451a896319822bbc5e689fd10022ce45548b5b0792283c4ed8b9d13de0e1244bca9d112e23ac5bc4c4393522b0a560c9ab11a22a246cb832f159a2b042648d7915723332560c9ff1582365c1978acd15aa12d458c89eb18b62f2c4838c43135623445448a15140e26ac4ff8af9172232645e68b4b1989310e60f89631982356c5778109146534ce4838c9701a234ca60fca071922257c5c88b930c9e28d45a889ab10f223446cb832f159a241c5e68aef1552181c2238b2d0a421ea40388c1f181a310c5bb81df160e13024afcc910b762b4c50988809a6701bc6124af993fe365c1978acd0b76001c5698b2512fa2ae46bc891105ea31ba64cc8d11b2e0cbc5718d2d146a0f6c24a857318a62d6c554841f09b634a41ec80cb189a326250acae314292b066488ac1135623445448af91402281c571854b172216ec5698cef15cd2be657c88d115c626ac6cb832f159a34b453d8d7916122f345778607165a313412d8d75146a0a0c025810f18a62aa45ad841f019634ca57ccab9199935d65008a071722001c59285bb15a631bc17a892e9513038c5444bdb96962f6a64fcb4b193d2d465a58b5095e335d45784d79969635e26abcb4b1aad27a65a589e89a6b2d2c69a4a9f96962a7a4c1c98315e1314e6298af095ab2d2c56a4c039696300a49bcb4b126d2f465a58bd0956f2adc5784b1796962c5a4ebcb4b13ad2c265a58b0895572d2c5554ac1969626ac19688d11b2e0cbc5668a4709922dd425f8c3b149635e455c8ccc93df277c4f7890d15812b7e55c8ccc99bf29ec55c8cde9b1f321c6004a1589ca2b9a532cae30c222b9a5a3cacb161e27245428c73168e2dd25c1c705170533ce1fc8a9699d3038c6744b6d95e22b8c4d58d97065e34b460c89bf13a2273c5ad8ab70f3e252c5b64c1998322e543e78c8a926719ac5614a87950e2eba546c0750eea273c5d749e193c22a3249accef15cd3246571877915cd2a362d68a8d1b2324244868c009a5f33bc53c8bc2929f233c4e78b75172a312403848739696343c4598d97065e2b3456a84b5163227ac61c8c3b16e234944398ac8950b1c8c5614ce39696365c1978acd15aa12d458c89eb199533a64678a889a1f2d2c6cb832f159a2b5425a8b1913d60eac657c34d159133b65a58d97065e2b3456a84b5163227ac52d4b3995c632860a98ae693b308445734d159696365c1978acd15aa12d458c89eb18b62f2c48384930a8e28ca58fcb4b1b2e0cbc5668ad5096a2c644f58a5a92ff09346924a87939e2b0a52bcb4b14ae2a1c6ab897e90cb2df44678ac2932303cc5614a59948235ba6b9c9871ae533ee67d8af0930f2bc44c38cfa95872bc45718c551a5a2ada6cbcae3192e32c2660cc5b180a33044bc4d5b910a222c5644cb5996a2bc252dca5b131d334655a89871b3125be57e8b31130e366255fcabf14b52e6e2d4814914562f024b1cb4b16122e6c4b148f9969616f416b8bff168a241448589d695932bd44ba48fb93d6316c4bc4d2394b6332c4c78283152635b2698c9eb18b625e2516cae306de2b9a47fc9a7133630624b8c1f7140e28041418b4c98ab2b8c4988ae6920f2d2c5718c9719620cbc5668c9f131521fe524885c99f734b467d8ae69357253458a8aca96a729e454b48db918223141ff4cb3929204f45ae4b33966632cc56288db19612f3e5788931156e2f3c4c38d2c93cb279c5c883bf13ca243a636c889111e31b24e9c387129204f45e14b7b911e2dea595ca7113fa2caa544ca2514822a2246cc8d913a52cb645b8a411659352e4e7816d1a9534064598d009adb27f46b64a3396a628ca63fc9ab18fd322e43f8c8a990f24346434a2b920e28aa518c8c314612586599896118a92b9e5998ae718a92cc64b084c29a5b2b9c2614a9b8bfa2a6a6c5c4231b1524ae45c892a9423)) (q (ReplayFast.packedGroup 6 0x269c43c89a3169226ec64587cf04d2069c5f988a112d131464b18a3315de29943f88b5d04fa2a8c55d89790dfe05a44ce8253171131565718d2d18a6219462a89330e220a4c6288119183a27245718afd1a5a314c69e8c0d181622cc4e6890715ce2adc4d489cf123a206443c82e716922dcc51e8b530dfe19f447f8c8b0f9e11044b48037184e17b45838bb707fd2d4e4a487591b2e0cbc56686b516a62bbc54f897d15d924765718d2d156e273c57389490eb2365c1978acd15aa12d458c89eb14ae2f3457782110fe22d7413e848f154631245ad88491652267455d8cc0914b10545718acb152a34b46298d3d120e325c60b89ab10f62b8c4328afd1292280c4998d3d116627346cb832f159a34b44ef88d504fa123c5518c5515ce2adc108876b13522a5c5a488a5123a318c0f4856515de295a6a4c5011a912d4e3f883f916a62d72594cc0f18222ca420d8a31179123564a48ae30eb22b9c10883871785253e20a8acb152a34f464b8bbf11be2372432cd3d1596325c20a8865097e30ec4a78a95177e237c46e494f90ca12fc61d894f10ca12fc46a8819187230ec69e885911e623c456b8d23149224540034d239b2e0cbc5668ad5096a2c644f58cca90b3365c1978acd15aa12d458c89eb103221644838c97182e1e9c64889ff03ee281c6914c39916634f44d388d1139a21e45a48859120e325c0a58c39069a0eac60b4c39987630e44598b4716e1235643284bf1876234469e88b3139a23544d3887916922b040a58d0f168e21ca560ca571922365c1978acd14762bbc673809b19c5235652b8c911166365c1978acd15aa12d458c89eb11aa28ec57789911582271c6768cc0968f11fc63a4ce7992233b652485bb15a635b4676486590ca23444598acb082a339c071832d168e2dd45bf8a95147a052c5038b3899cf34f464b88df11b928ee5038a3a91ab241c6cb832f159a2b5425a8b1913d6316c5e58d5b146622cc56588750296343c24388d511a2339a46ac5d516e12ce66cb832f159a28ec5778b0914f62ae46664a3b93fe07dc1ed8b910b762b4c6768565110134f669e8c9107d22b8c5658a3b15fa2c3c3d488651672365c1978acd15aa12d458c89eb18b634b446a8ad712fe34941d58c53143a25e46cb832f159a2d445778d97065e2b3456a84b5163227ac52d880112ee02d46b68a5f177523566cb832f159a2b5425a8b1913d62ce46704a4995c625c45734a3b9a7a17f45168a3a9a7b365c1978acd15aa12d458c89eb16720fa44598d3d0e22338251dcd97065e2b3456a84b5163227ac59c83e914762b5c6704a3b9b2e0cbc5668ad5096a2c644f58b3914761c446704a3b947629245718d2d11aa22546298b39102e0fa44598d97065e2b3456a84b5163227ac6388d3d137a2b2459fc28310ea340c5178a9a94772ce46cb832f159a2b5425a8b1913d6316c4bc4a4995c634b446a889518a62ce45244a7789e2296a595c2830c5a2a6a524cd97065e2b3456a84b5163227ac5248cdd131e18b42788b2a912b365c1978acd15aa12d458c89eb167221fc1f488b31596241c64b8d1d12fe31d444a80e314ed235659c83e915c6365c1978acd15aa12d458c89eb1a5a2b2c46a8b391a1e2b8c24683e9116628ec59f87111a7a2b9c4a4894091ab314c68e897f159134f65658415152a249c69e494195c6365c1978acd15aa12d458c8d2d18a627ac69889710b762b4c54c8bc312822ac452d4b3987d22ce446a8d09069a1e9c5718acb124e2c3c57e8d2d1a3a2e5462948d595c62b2c59c8927161e2bf46968d1d18a622cc46a87a7069a27fc61a48d595c62b2c4938b0f15fa34b468e8c5311aa2b9c51689c719c625c42dd8ad31426361246acae31596249c5878afd145a34b468e8c53148a291c43d84cd0c1a0fa44e68d97065e2d5c59d88d509ee238c5f28963179a27fc5ef89991342338c5ad828314162e442dd8ad312692f7e483888515c6365c1978acd15aa12d458c89eb18b62f2c43d8be5146628b46968bdf17c62f846458c4b186e26a455b8a09128e35ec6cb832f159a2b5425a8b1913d628d4141886b198135ee6c58d7b145e289c1a84b9593fe30d2543cae31b2e0cbc5668ad5096a2c644f58cc115ce25244b885bb15322a1a5d9cad318852f964d3899f17be2f9464589ba96731ea41f48ae31a5a2cd4629894f1672292c4d54a4d8c5a2caa59cc41515c62b2c4e48a95137a0d343d388b31b2e0cbc5668ad5096a2c644f589ab140e07dc61a8afd11a20cb45ba8a3d1a4530d60fb8a071b2e0cbc5668ad5096a2c644f58a2d1a45253e4598c7501c626aa59acc970fa607b459a486591662b2c3038991161e2192621c9ff19dd2db64fd8cf0921f2fe4531890e9adf26ac538893392662b8c6b78afd11a224ec3d48b6d158535be4a48ac302da273c49988d316e60fa45df8adf15c61ea449d8d6f15fa2b9c4fb8211142625f44404c25925e25f6551827d150d24ee45b893a950f08441c38bc296db234c5b64a9d8c9a2f0a56fcd97065e2b346bc8ade9893283c37d8c88973b365c1978acd15aa12d458c89eb17392a2657189ab1a5a2b2c20a88d1065a2a245608a9509c22dd40388c4911c2314c54e8a8712fa28a44d5841515962b0454a88e111a20cb42708b7500e2312462387a90a423094621894f158530964d5890711a2) (q (ReplayFast.packedGroup 6 0x241c4538879146609d443681949843136c6068c0b116e234469e887f1b2e0cbc5668ad5096a2c644f58c5b1796241c64b88df11ba34a41968521183630845618b79143a34cc63e88a710f621e460b8963146633043dd889d15be33340ca8ab910e220dc6858a9119362c1c40088ad02da2bba63ec87f192e241c5bc8c7d09b6234446f88dd1a5214846998a1d158622dc69e8d97065e2b3456a84b5163227ac5b18a89136a26f45b98a2702da0b9c424896319822b7c5e68aef16b6283c39b89db163e0a745cc81430552298c5338ba712aa2d7a5b1c4db11a22b0c60688cb06a12de656184db11a2325c46f88dd1a52313412d84bf181a302c45b887f120e2de428d8641182e2c1c43d83ff16c6232c4d98a889a7b2b8c64b8d3d124e2cd41498b4f16f6253c2fe8a2d1596249c68e8d3d10fe365c1978acd15aa12d458c89eb120e325c61d8081182a30ec69e8c971226249c126871101022dec4a785fd145a2b2c68e8cd90a36252451a8b79145e2fcc517894f140e17f45168a3f178a1cc445589ff17212fce5f98a4313ce16ec54c8b5c9227237c46e4c15982e21ec0f68c15122626644cf88df1982258c4ff88dd179a25245038b5b021e2e442dd8a9916ba2f0c517850117622de25a7cc4d15fa234426d8d2911be237259acacb124e347469e887f120e325c4bf8b35182d2dee4a785fd145a2b2c4938d1d1a7a21fc4838c97146e1a943e98c17140e359c4bf824d16f6112c51a89ff1721253e56589271a3a34f443f8907192e105454a894f13920a4c5a78c4f134a305c1268ae510aa21e462088630d4a35bc5de8a1f16cd218e4938acb1a3a105454a894f139209346208855187602041498c4f135624cc50f851b10c62d9a572c927120e21fc69e8c97134a305c126894f0232365c1978acd15aa12d458c89eb18b62f2c519827515ca258c5e68d97065e249c5658d1d10fe253c61d89071a7a325c4d28c1718022d6c5668ad5096a2c644f58c5b179628cc13a824d0232105454a89db1142152435288dd16f624cc50c48a19356258c5e68d97065e249c5658d1d10fe253c61d89071a7a325c4d28c1718022d6c4ed8acd15aa12d458c89eb18b62f2c5198275049a020408c8415152a24cc50c8cd895cb33040b48ae51355310661d80810d1a31044cd807517122dec45086a5170928665728aef146a2864532880113fa2acc5d04c01849a020420a8acb152a34741ec870519b226aa4d2cacb124e105454a8d3d1b2e0cbc5668ad5096a2c644f58c9710f61f4c0f68913182a26944cc899f11be330440c896311ba2f34501894912662d6c5778a0f0e6e299440089df13fa22042de8ad318021ab44868c7f17422ff434e812b120223e2493c87f15c634b45658c53124e2b2c5878864924f2bf44938a871a7a2b8c6968c5311ae2cac4ff8a07133e28b40fb887b1b2e0cbc5668ad5096a2c644f58b910896303c60a834d1536296a493c9271149303e51b8d66950f34f45718d2d18a6235c59581f712c627fc5e68a87145a07dc6cb832f0f4e244c5ad8a0b17222524624844a9657365c1978acd15aa12d458c89eb0506172459585c907b6303c6cb832f0f4e026c4898cda981f0a0c6714b2b92c633045e687a712262d6a46bcae31a5a314c69e887f1b2e0cbc5668ad5096a2c645658907192e305c46b8a47124e2c3c57e8b2b120e21fc6cb832f159a2b5425a8b1913d6316c5e58c0f120e21fc69e8c97182e0eac5168ae31b2e0cbc5668ad5096a27fc46a8b3f149217542dd8c3315a634246a78ab9125e2a442098ae691ab365c1978acd15aa12d458c867d13d6316c4bc4c0f9466171c5434b2b9656303c46a895d013634c246acae31596249c5878afd145a291c50389ff172216ec54c88d491af241c43f8d3d192e305c3888ae31a5a314c4598d97065e2b3456a84b5163221944528afd145a235c58d83ab18ea0a4c5a7867d13fe2cfc47d4b1b96362b8c4328afd16a228b46cb832f159a28ec5774c0f95c62b2c4938b0f15fa2cac52387111a7a303c608887f1b2e0cbc5668ad5096a2c644f58c5b179634b44838c9712c628cc4ff8cc1179a09d456b86ff02d2046461388e9162a237452d862d182634f46088d97154e2572609cc131b16282c55b8b5b1092267446c495d865e2b3451a83db0b921aa4577895d16b62aa454f899d0daa271c56b86ff1a312a6e516862d15352cae5168d97065e2b3456a84b5163227ac5008b2b14b52c6e46b890710fe34f464b8c171636026c6738ce291af2b8c4328afd145a241c43f8d3d192e305c6cb832f159a2b5425a8b1913d6316c5e5896314662f344ff88d715c6219457e87f107b627fc5168a9a91af2bbc4d588d704ea2b8c4328afd1b2e0cbc5668ad5096a2c644f58a2f0bb618b45808a5b0e8e21cc18489b891af2a6c141810919812c6e38888b310ea08141d58bbd163631d2553c963179a365c1978acd15aa12d458c89eb146a0a0c2e48cc116b626745534c13945a17f45718b910b762a645e287dd15cd21fe6cb832f159a2b5425a8b1913d6221443f48a5914a234c56148a5929e10545658a95114a26ac441868d188227245718d2d18a6219457e87591a7a304c6cb832f159a2b5425a8b1913d6316c5e5890711ae24cc4a48a1f18aa31ec62889d10e221a3408c8c1d1876272469e88b3139a) (ReplayFast.packedGroup 6 0x227c4724bcd979a2cf2584cca30ca22bf2669ca59139a22ec6694cdf93e629ca42ec85d1a592c464998b10967b2cf45848cde984b24cc6388c7513922ea462982b311ed2aae6298ba9958a34b2454c7231ae521765a089bf929a294a4d5ca7b096a27dc4f98a4f13562a42490c8bf1241258e52c8a8512c603cc6bf89bf02da262c42e84db11a622a443c8b7d1466291c5a68a351751236e53288da95c319845704a9d940e07dc5c8491990f20b9c2fc4c8393fe277c5c986611406363a635c661127e075c63584c51232320a671c2d914b12a163738a5895031e6c52c4a57847629624dbc63114b129961cc8a5892c702e452c49338fee2962648c55914b12a3634a8a589773076452c489f8bbe296652c8a7099e7137467949f195a6002c2de8a0713e207fc6c74caf939601d40688b8893f32b4c4884ca79172329a610c9f918412e2e4e488b91716227c65749019202240c5dc4ac3952235e44d5c34d1a112a6654c8350928b29643fb8b41158a2efc5294a99893617e26a2cad50969347e52c86e71a3d2b2e6a28aca91ef23dc5654a95952a2b2a6aac06f1aa92e0e25e8d0893e313246374d8d93e236324e8c9d117052e2e4e488b918ed336628d8cd90d4a2e2a5ebc9df17ad261643a8984945b241448181f4913f227c63b4a019402043c5c8489f913e31ca686c1ff1a19308610d8b2691cb21d4323898495af29643fb8ad697bb29643fb88b3138e1e9c5ee88e518ed2b8e4fa80e917252ffe482890117fd2b7e4fb891105ea31ba5e9c8f111e62f4a668ccd115cd365e6cb8d731a962cca69ec4e519a22b9a684ca590fee3422653c9c10342329a52cca591a7a2b7a52cca5913f62b8c6108afd0bfa28b45038ae715322b8c5738a5918422bf44a489fb0bfa28b449f8945178609f4551892e95332e4c2dd8a9913a5296620a8acb14b22a5252ec9f719e229746774a599a7a2b7c5718ae715c6308457e8a59135628f44fb897d142622024bec94912f934be1c38d2e935726ac4698ac293572b8c4d58a8d192227dc4998d97065e2b344b18aef18422bf44a48ae714ca29641c38bc304fa2a8c6774c91992226dc5614a8d9a7a2b7a648cae3135634f46cb832f159a2b5469685dd1922314c5468a5713ee293c4fe8a8094af2b8c4d585dd1a5a32446298a8d12662b8c6108afd1a7a365c1978acd14ae2bbc5428a5915bd2a165428ce315c6308457e8a6512922aec5698aa3001609f454e8c6e951b272c5468ac294af2b8c6108afd129234f452b8aab14b23092648cae318422bf44a487591922295c6598c2595ce1ad41088c24996734f44fb8aaa992332445718c2115fa26ac4998d97065e2b3457787f114ca2a14659827d15462642648cd3d13ee2b7a4c8ca1311012a1669e8ade98432b2c20a88d118421ea44d58a8515c634b44d588d118421ea44c88b2d09b6314c19688b716ea291c3038c90950b2a54542893a932327fc5038ae3135634f46968a3d1322291c20f8c5316a22b1c5248b0912c6295c5558d57150223f4569800b1b1219f44c74991932228f45038ae313560cb461087a9116e23446968b7f12e6052c59c8c5296a307dc4c88b5098432b8c6968acb082a3084629890712be28f44c88a85152a101443f495f92be10545718acb192e2a546968c2118a6241c2028c9196a232424afcae3082a2b2c64b8a951a5a30846298907080a257c5144c9795c634b46108c53120e101448f88b711a234f46cb832f192e2ca45718d2d1842314c48388b71a7a325c46f88dd151224cc4da89bd139627145ce8a37080a23446cb832f15c634b463c800b0b5a2b4c68a8c19191231245068b5b156e09145b94b2991be23745448933136a26f44d989cb138a2e7463c800b0b5a2b4c68a8c1918922d6c5948849001a2adc40c8a0d13c130666cb832f159a2b8c696894b15ce2adc3b58b7312220b9c60c4d15979a34544f48a56920f34f456f4ac783ee365c1978acd147a26445638b9090ff27fc5038d97065e2b345a88a4917220f6c5778b0912c6295c6ab8a810cfa23f44c78ad300163622514ca29116e2a244de887f1b2e0cbc5668ad5096a2c644f58c5b1796241c5248c1f14660424660495f916e2a244de895e9923324445b8a89137a281c6cb832f159a2e441ed8aef183e258a5a8cd3d1b2e0cbc5668b5115f22bba60ccaef12c5308664b8c21083e0be446e4c21916e23446108991151226d460c8ac2984322dc26d8c21192e152446e890710fe1f4c60b832d11a234a42908c1b0a3631343dd8bf104b6308c6068c0b188e03445c58075104a1c7c4708ac31486232c2208d39160e1302521ca430d91311e45b84db120e21fc64b8c210fa6305c468854911ba34a425f832d0a4201c460d851b189a1eec5f88a4304b6311c1ec8d3d1b2e0cbc5668ad5096a2c644f58c5b16a22f345778b5b141e2b7c4bc89f90e6e2eac54489b1135e2d245bc841515c62b2c6108549192e2374483887f0fa6305c28d84db11a234a4626832d0f762fc41ec8d97065e2d6c69e8adf199a2ae45668ad5096a28745978737099228546ba4b2f952a1f3c5738a9108262cba5bcc66709b622dc5bc8b8b023e2ed454287bf15112de605681910d9d2eae69e8adf1596105451e8a85152a132457c8baa9837306c3dd887f1b2e0cbc5668ad5096a2c644f58c5b1796)))) (q (q (ReplayFast.packedGroup 6 0x2ccc56d881919e60fe426e88790b7a0b5c56986ad19a22da4602826f13fa298a66cccd9180a2aec4fe89db0b7a2b4c5ec8bff121a275a671caf307b21c146718b87139619046028ad110c1336666c8d551591338e1ec870519c623ac5c34b699b322b6c66c8d55159130b66aa8ce0955b22c42fe875915b604f45178477155a2ccc4a68c2c955b2ab466e8b68955b2ae45998861155a35e2616cab9036e30b4534848f17ee2b6c3b48a2f110629ec5388a2b177e24e46bc8a4f13d6267c58b8501146e120451c885b14b528de0db8a691782021452d488391062c6425a8ad51ae6334451b88d31272268c6cb8cd10bfa25f45e749a392de268c3038c8511762bcc5be8a41148e2c2406c8adb15262cca5e7c7791885220e4f58c5b1796220c5e78c95110e356c56e8a3314e227fc585810919820a0c6978bd49617220c4ff89eb14e2325456e8cd10ed61de46978cf5153a2f5257fcc5b1796356c443810914652f3e5e7896f13462bfc3038b0b1b31246654e8880979f220c4ff8cd1179e34bc46989189a5f337466885fd1a5d220e5998d4b1ae5301662d8979180a220c57a4887910e22346704a4d94b629dc5264c69916e272406c8c73029e2dd2570c58b15c627d42bf89e315c1292e35d8a4a9233246456e493d910224f463449639a8a316a46dc9c70f4e2d5a455c9f70ed62bda51bca371b2d35166a289ea999b2afc4c749f1923e27c255ccab9199935166a28b1899b3034466c4b27975210146294971883e2172694c8d109b634a26b3c9291acd336603a885d0eea336269ac9cf172d283e26d8acb11a22df2661c547131d2f566cc896f17aa2b6a555c85d18a5347e38a8d1f1a8e0adc5658aaa98931c5468f4a37946e33746688c4311272a8c13e89d2963b1acc2258b911726193c58e4a379ae625bc4678a371b32268c303885d165a29c251bc96f146e2bfc4498c6d0926263a51bca3718da35cc6cc896f1346233c303885d165a29c251bc96f146e31242648cc3141e34d46638a1713f625c456d8b270c0e234442388ab1ae633440b6896311b52c9e593810911212f562088bd5119e35ca5eacd2910b929ce47988f113ee29cc5818bd498932ccc6a58d7292e327ec4d18d890b5a25c46248d7319762bca507c60711a2268c6cc885d165a29c251bc96f1346181c57f8d99161723445388b2d10b9268e0798d7292ff2c644f54a9d95a616ec54e488f911e32c4651897e94c72f3c5318ad513460e1c46982e715e630c458589db0e6e28dc507890f174210745d24ca78c2233425cbc2e7172d33761088cd09357191c6814c59980a316455c89ab19b9240e0a98cd09243280c4ef89ff140e363a4e6c9cd149e2482482c90512060d5a549ca0b152532be108892e967b1aec42e4995927226344ca4d839b062cf25dccbb9195d24ce4998ca6971724cc5c54cd995023362671cce313a1227e44f8bbc930b227c4c24d559aaa296249dca8512752636499898c977f24cc5df497f926625fa4c0c98114b12e5e5cb8a58997732ec52c4d4b9a96296265eccbd14b125ce5428972990b321452c4c65926631924b3ca6512cd351e5428d469a0324cc6804d1b913e346a477c93311dd32466488a20959f2b3c52c4bc794ca2f1a495c92b14b134a65428d289a4b24cc6924d03913e340a693cd2714b134de69b8a589abb357452c4d079266341a6a0cd4114b12f365ad8bcc949724cc5254b5792662d5a580cb0117992bbe5778b3c97d32fa452c4b2d950a2cb257fca6515fd29d64998a7498ef24cc63b4c75926631d25d7cce3175d31ce4998c7298e324cc63848ad94ca22b252bca650bf12e265dc8b88970f2a045c34b6194ae2d824dbc9b717012dfe5428b7e96fb2a145be4b0b94ca0d425baca8516e92a36546819496e3227c5b8495792662c2463248b1916225346b9895710322c2c542888915b629c44a4896f1162136c6944b0b94a62464585495794b2222466889491ae625bc4ab895312b2253448d876b185629645428d7311962334668876b11122b6c538894912de22dc4ab895312b225344588cbb1afe136c6948b7d14a62b2c585877919ea34d464a85bd15a62bcc4f58bf914c616ec58c89e5096a125458b4c2b997a2ccc4ff877919ea16f416b8ad3154629b45fb892d185629a461680eb001616ec17080111456320c5a68b931212250c49f83bf13ae28e44818c6b151e2c9c06e8c61171e12545b78a1316c927565428a6514e2136c6948a531616230446288ac91132a144a48d7312de29c44a688b112e22ccc391893b14a62c2c444888f159227ac58c84b513aa2964542893314e225246b9896f116e255c4a9894d1162215c5298b4116162b9c69a8cbb15e62a4c59980d913922dd40a78c7293ab2c8c5428a6513ee25244b78a7112a625344588b331b2e24ec58b8a5316822c2c57388c1118a1dac4b3891115a6002c63689d492e333444ab89530ed62a4c3bc8cf50b7a2b4c2dd897113ba320a48cca65118a230448c49d59b12263a549c779188627fc2e48a9290af2a1445b832d0d762dd25ccc6ad0b762e644f68b4c928b29144a68944955b29c45228d35196225344a2499f959a2184197847715b5315e4cd899f18ad239e5428b7d11ce2ab24d1ca5714ca268c43c885713aa212446983d91b0e17e45e48a990ee22c1c6228a3091cb) (ReplayFast.packedGroup 6 0x32ee4418acd19c2327c4e188c913be331c4fd891f1a1a32ec5e689db1416229c5778d83021228ca665cac51996276457e890315ce054c57788cf0c0e23dc5968a7092a7254c4a88bfe917b22f44614d2d9a5a314a665cacd13ee2b5425a8b1913d62a545628ba912062b9c52e8cef14a62b4c551800b04fa31e44e98afd119e332c6c48c531a5229c2665cacd15aa12d455f898f117a239c2c48c530f06332a57ac109146525d64648c04926f24dc0054a0b941612545c885bb126f2b4c62189369387270c3bc882912e9270e5668ce1193e331c4fd88ad13e22bbc4e1800b15a6284c44049c39842229c6c18109146525d655a8ab693e32b3455c8ce1193e22b44fd8d0d14e2277c6638ad5096a247c2b28adf1102001c2de8ad3001631e46378c211b12287451188a713e2260c6aa8b19152225d44f589c315ea110451a8b89135a266c6488a32946b220c51a80d7140127c6504894b17fd22b65668ce1193e331c56a84b5157e263c45689fb1a1a29c44ef891f15be001c4f889df001616b45698c43157624dc58b8a09092a27746c749f198f231bc17a8af715a603ac4f889ed1722152c1ed8b8e915b2bbc2a384931465301649b800a914f2b3456a84b5114e3012500cb9114162f324edca0b13b628046c7844a914f2c644f54a7b9416280258bca071721240e5628cfa963b29cc56684dd13ee206456a84b517a62afc569898f15ee151c5774d7d97a62b4c4cb4ccb959a2b5425a8abf1afa332a670cacd19c1327e64f8acd959a220e441832e96db16b44fd8d8d16da2c724b7cad71272341a465c3ab069a2b22616ca5b10ea1da44d58c2c97ff2ffc6c88bfc9107220c465896f12062c5c25a88d1163227ac53d88a71106240c58b84b5163227dc4f588cb12de22b45388c9519a232c43b58779168224bc6868b2514ba294c2de8ad3000e34a4005894912422b6c65585c913b929ee53d8b329207229c4568903166634f44fd8adf1a1a001c66889491156152c24a85bd13ba2482481c8a7115a247c465896f14e227dc48188d11aee366446088c512ce31b45698a6d001631bc20c88b117ae21f45e38c5f09b6362456d4c6d93ee22042b28c6d131d229e465896f114e233c6b948a7914e2c8c4548b3319a2220c45384b5162e2c8c4658d3d177e2c2456d83db13fe2a746214bbf9106229c25a8b171a7a334456a8bbf119625bc5388d4710c233d421d8721132a19842c589f5186205d45038b9298d310ec3908c309153232c4b78a71115231a267ac90313d62efc668876b14f62ccc4ff8cf50b7a2b4c2dd8a071292320c2a5849513b929ee6bb8c951b31229e55c8a71114e09a45098b1913d6232c4b788b714f6220c64a8d991aee2ccc4b88adb12322c5c5278b3d15722c644ff8a7104d203b44f588cb12de22dc639898d16ea271c5488a3d198233f41418a9c92e325c44b948a7914e2c644f58c5b1796222c443886d1572284c465896f14f6220c4d3886719a6295c5278d99129a2c5c6bb89d51666246456d486d946621b453888cb12de22dc4538acf163227ac6af8ab9163227ac64a8d9910de21a4465896f14e229ec44189b718ca292c42e4c65949e35e458b8861119625bc58c89eb192a36644348c6519622d04509890317b62a5c16b8aa3125a0e145b289eb192a36644348a1314e2232c4b788b70b8e23946608adb0cfe207c5578ab496cb296c042833914e222dc5b2891717362a3451187bb098a1b445294d5f959222fc4c08d729aef232c4b78a71115224ec42e4919920627fc1ed8918973728fc6bb8b9a96cb0ce45b248a79572284c58c89eb18b62f2c4458887119625bc5388a7b1106229c43e887910f621d464a8a3314b62b246cc886d10d221bc6af89eb192a3664538888f15ae2b6c66084f112ee2f0c43b4d5f949e35e458b8c6517b626dc43083391abd26de45b87150b9a26dc4518a8c98cb1dac55a4bc38ed62ad24a4ca0717212c965df8b25154629c44a489f710bd252655c84b519fa2a44465896f14e229ec527898d01b233446218b3295bf2c945518adf14e12ab655d8c0492731e9c56448cb99a2232c3b58939119633441c38aad154609f44a48bc29273284c54b498b890e2dc2465c21119a1359e5fd8d66985b30b46604a579182231452b4bbf9ae62efc56d8aad12de291c46884db11962df445b8a70977f07dc5df48ad89922efa465caad12de232c45b8a709197232c5238aad12de136c4688b7f115a366442e832d14e122b6556896f09b6230446288ac910b29ec55c4ce191162b5425a488b91162c644f5488b911622146704887910e2c644f54c9f993e262a5dfca7116662efc6cc8aad12de22a4468893b10b92efe556896f16662efc56d840514e224e44f58c94927322a449c88d118d12efe5388b33148e2ab44b788a9116e234426d8b7c918716245be4aad948e04f43ac8aad0bfa2ccc461813d177e24e44e48a4714e222cc63b8a1d0eb22b6c632899511062c6425a8b17194e2ab467c89fd13b6200439b8cd719f9230e6b98adb1182230c67189cf163224e425a89c915aa2bcc3828b6111962eba671c9eb19292efe55689eb19d52ab655c85fd166636643ac8adb027a291c4418a7b10ba22c44a88aad14e22efc49c8d79149e27ac58b8ce311062c5c66e89df16662b6c4588a031b3233644418b1719ba)) (q (ReplayFast.packedGroup 6 0x1ab40088900952b32a45388a95163a35e447988f1148e2b5425a898d1522337c5fe85bc952b29c454a881911e623c466a899717fa16f254aca9511e623c46648bfd0b792a5656689ff11e623c46038bfd0b79296e4688a3d0e122df43038aee980f137440c899715ee301c5774ca9963a2b546548885149e296c54a8ad5163a22145278d6719d628f43848779032e2bbc4b08b411176234430388e7137d33ae5388ad5096a359c58c89eb13fe285c58e8885149e33ac56a84b5163227ac5a089ff1ada16f416b8ad3168a16ec5708ad30b762b5425a8b1913d628245c88d09157235ac453828312f2314a684c8b31a1224cc5488ae314a52b866018ae1143a2ae46b588a70d4229ec5cc8283179a152c4c18c8515dd2b864598d0912662a445708a529adb2b5425a8b1913d635b44a68ab9114d33ae67588a70d4235b45698a6d16061ab42dd80111ab229ec5e68901143a2b5425a8b1913d62c744428a4f1a0e35745988ac918a6328c6924a95958a2a5451e89d91942240a54acad5096a2c644f58a95158a285c4e38afd159616f416b8ad314da2c0c5a2892d0d5a004453888b319d6229c4fe86a1149a24046968a1d1a0230945488a2301c6081c4858a5313ae08945904acb9ada229c6758a70938f2b5425a8b1913d62b1445d89c7114e27f43508d6d15a629b458186ad0022240450e84f1184a34b4565897311da23da4e3c8bb138e24e45ab88f692731bfc49c4901920232945e84ceb957233aa6b3cd670ef22b9a6b3ca711ace27ac56a84b51631359e50b8ad5163a221452789cd1ace27fc55c88a70d4235b456986ad0b7635ac6ac8d2c9acf359c56a84b51a122a4452089ff040e33f416b8ad30d5a16ec53a88b314362b5c4ab88ef1592288c076887b1aba30a44c08bcd13c62bc42e48b9094eb229c3508a7b179a3574564871114ea34946ac8b3d18a5359e57e8d0795aa12d458e8885149e34245488d0719fa2b4c2dd85bd149a29ec6b34d07914e33ae67588b3138e2b5c6838b57159235046aa8b3b11ba13326acc28309e235624a6cb41116624cc4a68a5295732b5c49c4a5b95aa2c744428a4f157e22e452d8ac5157228f44ec8afd11a2052c47388f695732b5425a8a5b16322b1458e8a711acb27ac6b289f3157124ce07186bb18e9296e52d8a70931f151c2498c9e957f2b5425a8abf131d296e4ff8cc715aa2c744428a4f096a296c3848aef12662c644f54a5b93fe331c56a8885149e12d458c89eb14b62ae4499889f15de28bc0a5876901ce2c046a489ff12c22cc42098c5307b635c42dd8ad31426319a666cad5096a21d46664d65998e2b544428a4f13d6296c55c893315de33f4551827d1aca346c580898b10ea23440a5892a93172bf4280805b1789227e43a88b3113e2b2457d834d1316327a499ca5b040a124c43a889f193e2bec5644ab995aa221452784b514b62a4455c8933159132a647988f1195228f45d48ccf19512ea65d48cad17fa16f25d4c81911e623c45388cd5132e2ff42de4ccf947a23cc4788ccf17fa16f24bcc931156933565668b1d1af22b5425a8b1913d633544bc898e995332a45d48a70995332a462d8a7111e623c458e8d7d1a8a265c5fe85bc9afb35f44d3881892072bf457788d10c0e22ec47388f69753197440c8ad5163a27345d48cc911e223cc5fe85bc97532ea45628d7903d222cc4818ae710f22e5c4c089b501da23dc5888c7119d2314c50e8afd0c5a27641c38a6a98b723c44798c5b132e2ff42de4c5b94e22b5425a8b1913d6316c40c8b1d1af233544bc898e980f026c6038cc292f325e44f98c5917062a4266ac8b315aa12d458c89eb18b6301c66a88db11ed35164ff881915aa27346bc8acd116621e45cb8979130226d44c780ed18e235143d38c06934f21e44d38ad5163a27346bc8acd116627fc4bc898f1a8a315c6038bdd138e236c3d38bef17da34246ae8ce118ba26ea4bcccc715f627c44bc4ac3916e283a4b1cad5096a2c644f58aff81362bfa566cacd12c535165668d4519a92ae655c8acd158535e65668d79157133866708c8e979b220c5e64ad5959a2b52654cacd19512c064418b0095df2b345774c9f993e33845194a9195222ae24f8cce1193e19f44f84b1d959a2c7448f8ccb147a297466584c9147a331c4e188c9115a2bd44fd8d0d0aca282c44085bd15a6002c61089dd12412bd657a800b176625d2456ca3d1159297656289df13ee29745238d93164e240c57380f30ed633bc57785bd05ae360c4968a95147e256c482895113ad297656689f7152a2b145d48a3d12062b9c6778a5d0b7a0b5c5698aa314a629a4005827d18f231bc4e98afd01e62bbc5fb8d8918a634a45384bf7959a220c50e8bf715aa12d455f898f14e228ac32683b11a3634a45808c53103e1c845e0495192a236424adc883065a17345298b0112b631a24f8c5c71465360e53888b712e52bd65668ce1193e2bbc61088a71b062bd24e1cacd147a2b5425a89c313e225fc5668aef13be27ec48f8a0718862ffc4a5893718422db445349c3947a22b25b6cd8315fd310e2de8c4316d9332e66589df13ee13245628ae71386247c4a985bc9387284c49e4ccb959a332c5668ce1193e331c4e18cbb0e121de4577897513b63084453809b15e9276e5668ce1193e331c56a84b5157e263c24985471465) (q (ReplayFast.packedGroup 5 0x2a2c5dd4ccd998e2b5425a8ccd157e22d458c89eb163a352c57788c9180a2afc58e8d4b15de27c446788a6980b30142e3867d193d30164538c0518f228743c18c530ed226ac4c28ac90cce22fc4c04c0580162b4c4558c0497a72c7440c8bd31a6a2b4c51e8d50968332d4696876b02a622ac5a0895b05ad26fe4df8b4098a732d462988931661233e4648723119e24ec45e8cf100162b4c4558c0499e327dc63c8cf10f06294c5a08d2c917b1c1c45e488594e22b544428d79159a2f4c5698a72910b22145278bff16fe2adc4688b7d148e27dc60185651a8e2ad45808153127a0ce439085bd15462fd41c28aaf16d6048c5024c03827a2cc25becaef16fa04f459848d196fe2adc5ff8abf11a204f45984b7f95aa12d458c89eb13ee277c5bf85bd0b5a300c6c08aef15fe229c10d8ab105ea2952601ccc7157e300c56a84b5163227ac5ff8021123e27dc4ef84051262314c6168abb129616f2601cc0315dd36060108d8096ff247c4a548d1916a291c468814b16fe0cb446f88c697ff331c5ff8aef18062afc6108963114d30864fb8c2104361a84005884714ce2a2c4c989009807124c2a38c9e96fb2c745be859109c2231a5ffc9f717fe300c2b28c6f0aca27dc48f89df004222044a585bc98df2adc5988467072622045698aa3001609f4637864d1789300e5ff8abf180600846638ad5096a2c644f5885f190e19f42e38c9e98072adc598846710be224c6014bff95aa12d458c89eb17fe2adc45b88d113ee2c745228adf156a22ac569800b18f231bc50e83b116e236244c18d1f0e0e136c5808b7f06722e6a5b8c8b7198e2afc666814b16e2340c2438ac915f6327a5ffc02113ee247c4ef885f1297252c5068bfe93e3331c4f88abe990f36346438bfb0042247c4fb88a7155a2844569800b18f21e0c494894b141a3222498c9311569224e4fb821111261dac657485f93ee16f42d6885e9b1b363410389f900152df646888b70c0e1f1c5be4a7393ee29cc60348c7918e261c5f54b1d963a32a454a89cd15aa22145278a47158a2b5425a8b1913d622145278a7113fe291c459896f114e1a844d98a6d1b0a24f403c8a5b12c12b165628aab14e127366638ad5163a2a544428a4f1952291c4e68abf199a22e456a84b5163227ac465898f18ee31d457789bd1382288c5488af71172232c63b89b1137a31d4692889f159234dc00d8be895ef081c57b85bd168a0b5a555cad5096a2c644f5898d12de2a4445389f30d4226cc536893d15cd26ce4598a1d09e231dc63a8d251366038c5648d2715552d165a2892d121628b44eb4be981da2fa2581cab10d4229b65698a6d1606) (ReplayFast.packedGroup 4 0x58e8885128a26fc57380d915fa276455f83b51a5a18b4523876b070e2f1413e8aa3152e15944f58aee928b251455f8885116629c24a2c945163a22144798a4701b20ed44df8d2d15fa2b9c4ec8d4a91e725144428b1d14e223cc4534abf910a2c7455f8b8b148e26fc4ec8a2515aa12d45388b191ac9352e1c38d4b15de1fc46798a791789229e6a58aee97172e2c4424abf910a2c7455f8b8b11092afe06c89bf15f92e2e5c58abe928b22144a28a7093d72b5425a8b1913d6229c663809b0212327a4dfc151137d229e4538a17149922ce4598b1d13922b5425a898d18ee2a4450e8b1913e6081c4f5896f1606229a5c5cb1d15aa12d45c58b1913d5251658e894519f523ce47988f115aa12d44c68a91191a2ff42de488594e222146bc8bd3163a352c57789f7123e277c46989611156254c2de4961827a2582469ca471a962bbc4698723116e2b0c5ba840516812f4e5e98ccd1842229c58e8d4b15de36346298d4b15de2b7c1c2856513ee29143918cbd116e31245078a271602021419c8cb502a61c845b54cb5996a36240b188b498a7314c2b289f7016a36240b1800b15162b4c5dd84611221314e6298d55163a331c56a84b516322a444f58ac90882196c5dc89ad1336324464f4ac3948a1c8c56148b58016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2004040000001000040182045000000000040440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2004040000001000040182045000000000040440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b126 : plus l z d 126 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 126 = true ↔ _s 61 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 61 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
  exact peel_all [9,34,58,66,77,102,106,114,156,158,162,169,175,176,186,204,234,242,253] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b57,b78,b79,b81,b84,b87,b88,b93,b102,b117,b121,b126]) rfl
