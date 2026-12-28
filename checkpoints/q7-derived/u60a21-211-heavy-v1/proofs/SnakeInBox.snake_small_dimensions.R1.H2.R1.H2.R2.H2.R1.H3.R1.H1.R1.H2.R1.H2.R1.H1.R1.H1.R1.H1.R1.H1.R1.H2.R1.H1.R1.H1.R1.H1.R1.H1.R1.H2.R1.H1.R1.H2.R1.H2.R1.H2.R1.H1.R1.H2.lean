import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53331750363153)) (leaf 139100905971885)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 56924943)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4571575)) (leaf 70927023743073)) (.fork (leaf 4325697) (leaf 1104319288916514748262167855166)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 69827243663455)) (leaf 443509318355)) (.fork (leaf 137997233119323) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 99509896421429)) (leaf 970605442699177659059233914888)) (.fork (leaf 91818818592899) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 124807791796355)) (leaf 47648522262)) (.fork (leaf 62125695672361) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4563499) (leaf 112707257475149)) (leaf 4571537)) (.fork (leaf 132506789388457) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4358445)) (leaf 114912724066449)) (.fork (leaf 68727060930605) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4276569)) (leaf 121510062301261)) (.fork (leaf 4243763) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 708149458509379421723259224078)) (leaf 645)) (.fork (leaf 4292909) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4358443)) (leaf 30238650343447)) (.fork (leaf 1228113899115946189564484649072) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 67626072694811)) (leaf 35737953542169)) (.fork (leaf 1079557465668652625655670014100) (leaf 4227345))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 141304224768237)) (leaf 4522465)) (.fork (leaf 65426780905495) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 66526963769429)) (leaf 134702322458677)) (.fork (leaf 1183538385630951721292142985310) (leaf 4440451))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4555261)) (leaf 871577492225609516479488393296)) (.fork (leaf 55073325) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 51550335)) (leaf 141304224555201)) (.fork (leaf 641) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 44964896879) (leaf 136904835899561)) (leaf 4325657)) (.fork (leaf 4210967) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC false 25 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 43891023967)) (leaf 141304358985975)) (.fork (.fork (leaf 4374801) (leaf 50042823)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4506029) (leaf 52271319)) (leaf 53942691)) (.fork (leaf 70927023825015) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1084509830141125496230477217846)) (leaf 4587989)) (.fork (leaf 140204578660475) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 47380054034)) (leaf 136903762026697)) (.fork (leaf 85214231748619) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 139103322218709)) (leaf 98)) (.fork (leaf 58203051) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 106115557138605)) (leaf 4456943)) (.fork (leaf 101716972740661) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 92919001325703)) (leaf 87421443301511)) (.fork (leaf 4235779) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 4407791) (leaf 4260113)) (leaf 812149115899509319876720771140)) (.fork (leaf 4309265) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4473337)) (leaf 57645927)) (.fork (leaf 623) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 48934106112023)) (leaf 1049843277800734667185996464168)) (.fork (leaf 132505178595533) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 46574649350)) (leaf 955748349207967563039883952259)) (.fork (leaf 48010959) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4571561) (leaf 633)) (leaf 4268551)) (.fork (leaf 35737953558581) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 49125207)) (leaf 4309253)) (.fork (leaf 99509896388629) (leaf 4374825))) (.fork (.fork (.fork (leaf 4325659) (leaf 4440525)) (leaf 4440493)) (.fork (leaf 95111849844781) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 53331750395921)) (leaf 114912858317001)) (.fork (leaf 4522497) (leaf 470624609051))) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 103916265447477)) (leaf 123705863905425)) (.fork (leaf 4571527) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC false 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(monoC false 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 70927023743041)) (leaf 49305453)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 55531042086981)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 123708011454617)) (leaf 4210959)) (.fork (leaf 4309329) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53286355050)) (leaf 58006419)) (.fork (leaf 58384725) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 140203907735783)) (leaf 470758843163)) (.fork (leaf 48934106505241) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 55237185)) (leaf 132505178546321)) (.fork (leaf 673482905652448238364382035976) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 62125695688749)) (leaf 123709890928845)) (.fork (leaf 53959077) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 454113813233)) (leaf 1158785629363639204299945443412)) (.fork (leaf 113809185431687) (leaf 39192829977))) (.fork (.fork (.fork (leaf 40132468775) (leaf 1129071441495734758279226654792)) (leaf 141304224751809)) (.fork (leaf 69826572574767) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 881482221023039860632889884708)) (leaf 29140078370853)) (.fork (leaf 47834058006599) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 53598585) (leaf 72018481422339)) (leaf 55056939)) (.fork (leaf 18143888236565) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4211019)) (leaf 123705863954577)) (.fork (leaf 53008689) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4424185) (leaf 52480950366)) (leaf 4301323)) (.fork (leaf 807196751205662006868798095366) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 56154801)) (leaf 52822711)) (.fork (leaf 4587981) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 57285435) (leaf 643)) (leaf 140204444672231)) (.fork (leaf 58384761) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 461630923525)) (leaf 138004616012003)) (.fork (leaf 4588017) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 53017886822) (leaf 33538661785629)) (leaf 43488321625)) (.fork (leaf 4522421) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 57809787)) (leaf 54494462076)) (.fork (leaf 732911281978543932467369525284) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 56875785)) (leaf 99513654485013)) (.fork (leaf 437334549187) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 438945358537)) (leaf 62129454227497)) (.fork (leaf 117111747322053) (leaf 4276553))) (.fork (.fork (.fork (leaf 4571523) (leaf 132506252353737)) (leaf 463241732871)) (.fork (leaf 665) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 391829185223)) (leaf 4440531)) (.fork (leaf 132506789404841) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 55450203) (leaf 443777786579)) (leaf 85218258313243)) (.fork (leaf 56908557) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 851768033450251791294591041560)) (leaf 110512261111943)) (.fork (leaf 127007083520135) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 7129)) (leaf 62128917192781)) (.fork (leaf 72019286728707) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC false 5 10 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4407723)) (leaf 52229017165851)) (.fork (leaf 4358513) (leaf 681))) (.fork (.fork (.fork (leaf 4243787) (leaf 5021876)) (leaf 139105067163771)) (.fork (leaf 53332287348809) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123709085556937)) (leaf 46843117578)) (.fork (leaf 66526426865689) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66528305913909)) (leaf 41877512257)) (.fork (leaf 68727329169461) (leaf 48934106505287))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4489645)) (leaf 4260193)) (.fork (leaf 99515801968661) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 54352341) (leaf 123705863938201)) (leaf 135805190037671)) (.fork (leaf 101716973494325) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 70927023808609)) (leaf 58383297)) (.fork (leaf 4456905) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 4424177) (leaf 109410601984131)) (leaf 38655893521)) (.fork (leaf 141304358772929) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 478275953455)) (leaf 54303183)) (.fork (.fork (leaf 123709622493337) (leaf 4276581)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4227425) (leaf 85221748859011)) (leaf 136905372803301)) (.fork (leaf 448207512287) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 127007486189767)) (leaf 136905775440087)) (.fork (leaf 1247920940039705221736103870584) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4506057)) (leaf 48568083)) (.fork (leaf 70926084153425) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4588003)) (leaf 54876693)) (.fork (leaf 4210971) (leaf 34637770711055))) (.fork (.fork (.fork (leaf 54696447) (leaf 53332287234073)) (leaf 599)) (.fork (leaf 655) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4342039)) (leaf 130304007577645)) (.fork (leaf 4325729) (leaf 57826173))) (.fork (.fork (.fork (leaf 4538769) (leaf 99517815234611)) (leaf 57269049)) (.fork (leaf 80823433846787) (leaf 140202699579599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC false 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 466060649233)) (leaf 4505993)) (.fork (leaf 4276503) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1049843277800703140339202981928)) (leaf 48588161060)) (.fork (leaf 141303956250817) (leaf 48191205)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 119311307448473)) (leaf 439079592649)) (.fork (leaf 139103322218653) (leaf 54483429))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1158785629363652716749034913876)) (leaf 54680061)) (.fork (leaf 4424149) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 419347178255)) (leaf 139103322218701)) (.fork (leaf 53795217) (leaf 4391243))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 693292363247137775041065943048)) (leaf 727958917284696619459446849542)) (.fork (leaf 4497955) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 53332287299657)) (leaf 4342043)) (.fork (leaf 128106594902153) (leaf 4456873))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 871577492225609516479219892256)) (leaf 55827081)) (.fork (leaf 55401045) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC false 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC false 23 46 11 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 441898509007)) (leaf 50796579)) (.fork (.fork (leaf 4489697) (leaf 4555257)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407755)) (leaf 134705544077493)) (.fork (leaf 52212482138) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 140202833862863)) (leaf 693292364427837485998026178568)) (.fork (leaf 70926889607261) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 54843921)) (leaf 139104127393965)) (.fork (leaf 101716973658265) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 35736342749209)) (leaf 140204578857083)) (.fork (leaf 4391295) (leaf 53746059))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 46173003905)) (leaf 53332287332425)) (.fork (leaf 1223161534422098876556561989742) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 130306155323469)) (leaf 629)) (.fork (leaf 4211071) (leaf 4456897))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 732911281978543932467369508872)) (leaf 673482905652448238364382052360)) (.fork (leaf 792339658304644129070137081888) (leaf 46977351692))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 58384753)) (leaf 68725718556749)) (.fork (leaf 53205321) (leaf 460288582399))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 23641312026627)) (leaf 1054795642494563965795006758954)) (.fork (leaf 62127843385361) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 447939044063)) (leaf 4292939)) (.fork (leaf 57105189) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 437468783299)) (leaf 51541311568)) (.fork (leaf 437603017411) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 140204444672215)) (leaf 70926620958785)) (.fork (leaf 34636696870935) (leaf 58384695))) (.fork (.fork (.fork (leaf 56367819) (leaf 48748329)) (leaf 4473301)) (.fork (leaf 55530505150469) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 53332287348821)) (leaf 62128917192777)) (.fork (leaf 136904298930329) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 585)) (leaf 4522419)) (.fork (leaf 4309361) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC false 10 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 55974555)) (leaf 99517413531813)) (.fork (.fork (leaf 120407060602907) (leaf 4456849)) (leaf 4571563))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 141303956119769)) (leaf 653)) (.fork (leaf 4588027) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 118209782145159)) (leaf 4440573)) (.fork (leaf 4555179) (leaf 4243789))) (.fork (.fork (.fork (leaf 43756789853) (leaf 29139004465157)) (leaf 67626341195803)) (.fork (leaf 1163737994057491022556762914902) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 40266702889)) (leaf 1247920940039705215139034103928)) (.fork (leaf 444985893593) (leaf 4211015))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 68726792429613)) (leaf 911196409186092209084383756336)) (.fork (leaf 473577759523) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 625)) (leaf 51944013910)) (.fork (leaf 136905775308983) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 87421711769627)) (leaf 119311441764553)) (.fork (leaf 86322065793051) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 133605898084451)) (leaf 138005018599603)) (.fork (leaf 42334217707533) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 470893077275) (leaf 138005018534011)) (leaf 4391251)) (.fork (leaf 138004481728715) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 14844950634499)) (leaf 53332555767885)) (.fork (leaf 112713566101581) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 58384741) (leaf 118207768879239)) (leaf 4407803)) (.fork (leaf 455456154355) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 35738356146207)) (leaf 911196408632676376074215096368)) (.fork (leaf 57662313) (leaf 47245819920))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4456841)) (leaf 473980461859)) (.fork (leaf 4555177) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 140200686117047)) (leaf 673482905652376172523805573128)) (.fork (leaf 57613155) (leaf 4391245))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 53975463)) (leaf 827006209390692394298373619726)) (.fork (leaf 767577834835439090877182820374) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 762606125262424593148619816980)) (leaf 457066963705)) (.fork (leaf 58384665) (leaf 5021748))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 133606435217507)) (leaf 52231030431771)) (.fork (leaf 68727597867061) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 123705863954585)) (leaf 43432789811215)) (.fork (leaf 99516339658901) (leaf 4571545))) (.fork (.fork (.fork (leaf 48453926946) (leaf 836910939368709853920291733522)) (leaf 125909315919971)) (.fork (leaf 473846227747) (leaf 119307817394313))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 57072417)) (leaf 124808194449539)) (.fork (leaf 4522423) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58039191)) (leaf 56138415)) (.fork (leaf 48856629288) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 62126769446957)) (leaf 822024830477183337389646970892)) (.fork (leaf 53823291506) (leaf 4424081))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 1262776220732490710621275799678)) (leaf 141304358985919)) (.fork (leaf 4227373) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 139105067032699)) (leaf 464718308107)) (.fork (leaf 851768033450251791294590943256) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 46708883464) (leaf 35736342732825)) (leaf 4596271)) (.fork (leaf 70927023611969) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 103915728511021)) (leaf 448073278175)) (.fork (leaf 35737416622125) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4391269) (leaf 1228113899115955198962762645616)) (leaf 435857973953)) (.fork (leaf 1228113899115955198964373258352) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 61027123585067)) (leaf 69823350956063)) (.fork (leaf 127008828317795) (leaf 52346716252))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 53332555702301)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4276533) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136904835915945)) (leaf 66526426882133)) (.fork (leaf 29138736029701) (leaf 463107498759))) (.fork (.fork (.fork (leaf 57465681) (leaf 390218375877)) (leaf 4538755)) (.fork (leaf 68726792233005) (leaf 985452865374135659451705769998))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 26 9 (by decide)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 127004935774343)) (leaf 5014110)) (.fork (.fork (leaf 4325683) (leaf 4489665)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 460020114175) (leaf 649)) (leaf 85214231765019)) (.fork (leaf 129207986053219) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 50616333)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4243795) (leaf 42414448713))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 18144022454287)) (leaf 53582199)) (.fork (leaf 6425) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 50064736314)) (leaf 129208120270947)) (.fork (leaf 123709622509781) (leaf 4522493))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 88521357615247)) (leaf 452368769771)) (.fork (leaf 136901614297269) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 4292989)) (leaf 58384685)) (.fork (leaf 56187573) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4506083) (leaf 141303419248833)) (leaf 4391281)) (.fork (leaf 123709622493385) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(limitC h false),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 19 8 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 88521223397525)) (leaf 1183547452611514839355532492894)) (.fork (leaf 4243837) (leaf 53002939))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1247920940039705221737177874552)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4227417) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4374835)) (leaf 114912455172233)) (.fork (leaf 53332689936415) (leaf 133))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 34637770743847)) (leaf 4571535)) (.fork (leaf 61026049810471) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70926621089889)) (leaf 53332690001951)) (.fork (leaf 4571529) (leaf 4473289))) (.fork (.fork (.fork (leaf 435992208065) (leaf 61027123585063)) (leaf 671)) (.fork (leaf 935920755438411884356153589818) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4292891)) (leaf 123709622509769)) (.fork (leaf 31339638497305) (leaf 4522489))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 106115288703129)) (leaf 136904835915977)) (.fork (leaf 51138609226) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 95118293082253)) (leaf 4325759)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 841863304062557166928214392852)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4424189) (leaf 34636696870927)) (leaf 400957104865)) (.fork (leaf 413172409089) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 66524279136309)) (leaf 69827243532351)) (.fork (leaf 4522451) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 53926305) (leaf 4374849)) (leaf 1129071441495734758279361364040)) (.fork (leaf 136905372803273) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 109411541508227)) (leaf 4489643)) (.fork (leaf 141304358985951) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4325757) (leaf 4366867)) (leaf 4227333)) (.fork (leaf 4210975) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53328528744465)) (leaf 454248047345)) (.fork (leaf 4489725) (leaf 466194883345))) (.fork (.fork (.fork (leaf 57056031) (leaf 54499815)) (leaf 56351433)) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨(incC false 19 39 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(monoC true 10 4 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1049828770395719859609753681960)) (leaf 4407731)) (.fork (leaf 92918464454791) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 117110136348821)) (leaf 250)) (.fork (leaf 931005867408065628105368862776) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4538849)) (leaf 136904835801289)) (.fork (leaf 112707257344069) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 110512261243017)) (leaf 4325655)) (.fork (leaf 123710025162959) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 62127843434573)) (leaf 66526426865737)) (.fork (leaf 4530727) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4456857) (leaf 69827109511223)) (leaf 34637770743823)) (.fork (leaf 4243835) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 58219437)) (leaf 931005867666333555936184696888)) (.fork (leaf 99509359501333) (leaf 4276531))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 4243805)) (leaf 472369652513)) (.fork (leaf 114912724033613) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 417736368909)) (leaf 53331750395977)) (.fork (.fork (leaf 130307497500845) (leaf 4407779)) (leaf 172))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 577)) (leaf 101717107974313)) (.fork (leaf 130303739076653) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 127008828350631)) (leaf 4555181)) (.fork (leaf 44) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 464584073995)) (leaf 106114751766697)) (.fork (leaf 4432411) (leaf 130305886871629))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 134702859460661)) (leaf 48934106603603)) (.fork (leaf 70927023349823) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 58384681) (leaf 86322064891931)) (leaf 18144022437905)) (.fork (leaf 4211023) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 42334217674757)) (leaf 4358525)) (.fork (leaf 443643552467) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 132507057823917)) (leaf 35737416605713)) (.fork (leaf 132507057627309) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC false 22 45 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 55531042054213)) (leaf 4506061)) (.fork (leaf 453979579121) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4506097) (leaf 4342101)) (leaf 95111044505643)) (.fork (leaf 4260169) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 87421577420827)) (leaf 106114751766673)) (.fork (leaf 53330676293663) (leaf 405521064685))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 135805726941411)) (leaf 49682331)) (.fork (leaf 131407143526567) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 45099130993)) (leaf 35736342749201)) (.fork (leaf 136905641205941) (leaf 4555199))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 66524279119897)) (leaf 4456865)) (.fork (leaf 130) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 673482905652448238364382052364)) (leaf 461765157637)) (.fork (leaf 88521223381137) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4587999)) (leaf 85221614641283)) (.fork (leaf 615) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 39058595863)) (leaf 136905372803303)) (.fork (leaf 4276601) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 46734412161093)) (leaf 4596271)) (.fork (leaf 121509793800269) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4489713)) (leaf 4407783)) (.fork (leaf 50601672770) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 137997098901595)) (leaf 14844816416771)) (.fork (leaf 35738356211759) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 51730581) (leaf 112705378295821)) (leaf 70926889607285)) (.fork (leaf 457201197817) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4260135)) (leaf 132506789159081)) (.fork (leaf 4227429) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 141304224686305)) (leaf 53330676293649)) (.fork (leaf 66527500738601) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 53332287348761)) (leaf 476799378221)) (.fork (leaf 138004481663099) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 26 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 841863304062557166928214507588)) (leaf 4587977)) (.fork (leaf 469013799703) (leaf 4210983))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 121510330736797)) (leaf 95115071070253)) (.fork (leaf 140204578824383) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4325753)) (leaf 4260161)) (.fork (leaf 141304358969569) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4571585) (leaf 4292941)) (leaf 110510650499207)) (.fork (leaf 4342093) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 1257824460501553204927940493436)) (leaf 45501833335)) (.fork (leaf 64328477483107) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 57629541)) (leaf 455590388467)) (.fork (leaf 593) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4342041)) (leaf 4399639)) (.fork (leaf 464449839883) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 52631811)) (leaf 99513654550581)) (.fork (leaf 35737416605737) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 48934106603545)) (leaf 4407759)) (.fork (.fork (leaf 107211712913411) (leaf 49259331630)) (leaf 4309291))) (.fork (.fork (.fork (leaf 673) (leaf 30239724216359)) (leaf 55958169)) (.fork (leaf 4358441) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 66528037642341)) (leaf 4538785)) (.fork (leaf 1049843277800734667185862017064) (leaf 53401953))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 47055545)) (leaf 4456945)) (.fork (leaf 37934560485379) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 85222151577731)) (leaf 4210987)) (.fork (leaf 461496689413) (leaf 4235779))) (.fork (.fork (.fork (leaf 4260137) (leaf 141304358904033)) (leaf 4358453)) (.fork (leaf 112711552868493) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 114912724066501)) (leaf 4522491)) (.fork (leaf 45636067449) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 51129505521691)) (leaf 851768033450220264447797690392)) (.fork (leaf 1129071441495703231432567619656) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC false 1 3 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 47830836387863)) (leaf 53778831)) (.fork (leaf 51407077454) (leaf 4227441))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 58384737)) (leaf 42336097181701)) (.fork (leaf 76425118900227) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 107212249784323)) (leaf 4530727)) (.fork (leaf 4456839) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4374827) (leaf 70927023824991)) (leaf 732911280207620468745741565960)) (.fork (leaf 69827243729007) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 136904835670185)) (leaf 965653078595662189055595044870)) (.fork (leaf 55528894341157) (leaf 56711925))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4260167)) (leaf 53331750412365)) (.fork (leaf 4424105) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4424089)) (leaf 66527500640329)) (.fork (leaf 439213826761) (leaf 58384765))) (.fork (.fork (.fork (leaf 4440533) (leaf 657)) (leaf 4555191)) (.fork (leaf 24740152582149) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1030033819615609698665949691936)) (leaf 62129453998121)) (.fork (.fork (leaf 54663675) (leaf 4473257)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 47437449)) (leaf 861672762837928402911926845468)) (.fork (leaf 631) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 970595771292620742025836265480)) (leaf 127008023060679)) (.fork (leaf 411561599739) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 737863646672391243276268879882)) (leaf 87421577486363)) (.fork (leaf 871577492225609516479488393248) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 911196409186092210183895384112)) (leaf 95111849811981)) (.fork (leaf 4276505) (leaf 4424141))) (.fork (.fork (.fork (leaf 51809779796) (leaf 69823216607263)) (leaf 70926889394241)) (.fork (leaf 88521223397517) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 469148033815)) (leaf 4210999)) (.fork (leaf 693292364427837485998026178580) (leaf 4243813))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 931005867666333557036501762104)) (leaf 54335955)) (.fork (leaf 54532587) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC false 3 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(incC false 18 36 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 26)) (leaf 99509627953173)) (.fork (leaf 53330676293661) (leaf 4342113))) (.fork (.fork (.fork (leaf 51910827) (leaf 4440501)) (leaf 841863303177095435342177665044)) (.fork (leaf 58399683) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4227369)) (leaf 45631544647683)) (.fork (leaf 4374789) (leaf 55990941))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 112713163448397)) (leaf 55433817)) (.fork (leaf 121509793341517) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 57990033)) (leaf 56171187)) (.fork (leaf 464852542219) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 138005287166179)) (leaf 69827243728959)) (.fork (leaf 4473315) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 140204578889967)) (leaf 127005875314855)) (.fork (leaf 4432411) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 53565813) (leaf 4227381)) (leaf 68725718491165)) (.fork (leaf 66526426767385) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 27 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 101717107974297)) (leaf 58186665)) (.fork (.fork (leaf 56548065) (leaf 140204577906811)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4522401) (leaf 4563499)) (leaf 111610833232003)) (.fork (leaf 1158785629363652716749034520660) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 55630449)) (leaf 61026049810447)) (.fork (leaf 4276565) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4407775) (leaf 4571583)) (leaf 4358451)) (.fork (leaf 70926889525345) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4374837)) (leaf 58384717)) (.fork (leaf 44535388905489) (leaf 55777923))) (.fork (.fork (.fork (leaf 4374829) (leaf 812149115899509319876720754696)) (leaf 112707257376845)) (.fork (leaf 583) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 767577834835439091427274276902)) (leaf 131407277777123)) (.fork (leaf 58022805) (leaf 4587979))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 56515293)) (leaf 4243739)) (.fork (leaf 56531679) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 451026428647)) (leaf 123705863938193)) (.fork (leaf 4571573) (leaf 51370089))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 97318389293101)) (leaf 4456953)) (.fork (leaf 4538777) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1104300550529394713165380698174)) (leaf 136904298930377)) (.fork (leaf 911196409186092210184164016208) (leaf 478410187567))) (.fork (.fork (.fork (leaf 122) (leaf 135802505322663)) (leaf 4309293)) (.fork (leaf 635) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 443375084243)) (leaf 57088803)) (.fork (leaf 575) (leaf 4358465))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 53762445)) (leaf 74225826193411)) (.fork (leaf 140204713140347) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 445120127705)) (leaf 445254361817)) (.fork (leaf 132503030833297) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 55614063) (leaf 473711993635)) (leaf 136905641074869)) (.fork (leaf 139103053652125) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC false 24 11 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 52451565)) (leaf 668530540958600925356459376646)) (.fork (leaf 1252872095844639916863203786938) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 55040553)) (leaf 56892171)) (.fork (leaf 396393145045) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 97318390276241)) (leaf 639)) (.fork (leaf 14844279480323) (leaf 56498907))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 58384705)) (leaf 792339655980340863884071403552)) (.fork (leaf 1059748007188411278803332268172) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4243717)) (leaf 98416693764227)) (.fork (leaf 647) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4268551)) (leaf 136901614280857)) (.fork (leaf 46734143692805) (leaf 387130991293)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 136903762043093)) (leaf 469282267927)) (.fork (leaf 4473319) (leaf 451160662759))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 70926889590881)) (leaf 70927023808625)) (.fork (leaf 940910596906454227163330347068) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC false 8 17 5 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC false 2 5 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 688339999733990172990103502854)) (leaf 46732801122309)) (.fork (leaf 141304224751841) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260209)) (leaf 4555235)) (.fork (leaf 70926621089897) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4440571)) (leaf 4276521)) (.fork (leaf 4407767) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 49796268086) (leaf 57432909)) (leaf 35736342700049)) (.fork (leaf 57449295) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4522453)) (leaf 87420906365063)) (.fork (leaf 4292907) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4588033)) (leaf 31339772813337)) (.fork (leaf 138003407855771) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 457335431929)) (leaf 140204578889919)) (.fork (leaf 4522431) (leaf 4342033))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 112705378295877)) (leaf 52228882915351)) (.fork (leaf 812149115899509316028228730888) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30761dc8bb4983701345da4c1993722ed260bc68b1769305618e8bb498272ed401b828a951b2a345da4c11976a1afc1454c0f92d62ed2606c6531769302e1718bb498131f0c5da4c0789422ed2602c1271769300e4498bb4980315fc5da4bff83e62ed25fec3b117692fee5d986cb17692fe65d9835117692fde40e8bb497eb2ed428c8bb297e72ed42fd8bb297e32ed41388bb297df2ed43ab8bb297db2ecc21b8bb497d72ed405f8bb297d32ed44c08bb297cf2ed41798bb297cb2ed44e28bb297c72ed4133828a97c32ed43a5828a94c329845da4bdf976a09e45d94bdd887e2ed25edc98d17692f663348bb497af0bf45da4bd58d4607525e9c64f0a0e1574398824710d2055c40688a5083a01e25e7c7bb05352e9e5d3856d05b92f465a288890cce147c5e48b470b1210c45e88ba7168e2d045e28315087a0b741ac856d08de09b40968bce97a30b3c1ce82dc979f137c0f44bc990ba2d045e44bcd847607a25e5c85d1793235c0f44bc5974627645578aad04a205fc3578baa978f290c5e38a4115fa2c045e28602978f2bfc4c84bc597821b0c11a896f0b0626d25e1c5c50b1210c401d839d04da0b740968b3f09be07a25e0ca19143622c425c807f08d12ec65d189d904a205fc3578bae977f2eec5df851112de160c40a8bb1136a08d403f8b0109712efe5dd8815147e2ef657e8602977719540fb8bb9943a286c5dc82a90e3e1fb418c8235132201fc56a84b8977311a450c88b1159e2b4425c89910c460c6438f4bb7859e0e742184bb392722eca5dac61d17671ccc2014bb1976228f457f899097632bf43014baf96f22dfc5d6c41915561d0a5d5c41916ee1d0a5d4c2dd168622225d3c95d174b23cc5d1c9d9066d2e860618911103e0e0c4fd4b9f867614ca5cec4ff0a652e6e0c18532973323dc2994b978bba14ca5cac2530a652e4e39f8532972310442994b8f807a14ca5c6c9a10a652e2e33b85329713087c2994b878a660f6c0d74b858a6624b40d74b838a660a440d74b818a661ddc0d74b7f8a6611540d74b7d8a6620f40d74b7b8a6614e40d74b798a6606d40d74b778a660dbc0d74b758a6610b43b84b738a6602dc3b84b718a6625dc3b84b6f8a6619643b84b6d8b2a182a5b5c20b0c152da61e5860a96cf017c3054b659396182a5b1c7710d3614ca5b0c771065a14ca5afc7710fee14ca5aec77109d214ca5adc88b0ee12d662bc877096af07b43b84b5587561dc25a9c0470ee12d464d58770969f19fc3b84b4d8fce1dc25a5c4cf0ee12d2636d8770968f1dc44168450968b1dc40d0845096871dc448e845096831dc413e8450967f1dc43b38450967b1dc4221845096771dc4181845096731dc43ec8450966f14cc0e580da966b14cc1bf80da966714cc00f80da96631dc43be836a965f1dc422e836a965b1dc4073836a96571dc4420836a965325443054b2785de182a592c7cd0c152c8e255860a964304bc3054b1f913e182a58ec58b0c152c6e1cf860a9633182c185828a962f182c262828a962b182c0a6828a9627182c45e828a9623021c06d4b0f9286036a586c6d101b52c2e1ab80da9613208c06d4b0781b622ac41b4b0581b6165c41b4b0381b6083441b4b0181b60f3441b4aff81b6018441b4afd81b6273441b4afb81b61e041b54af981b6117c1b54af781b6211c1b54af58d82182a579c3470c152bc6409860a95df0dac28780da95db0dac0c880da95d70dac48280da95d30dac2f580da95cf03c41b54ae590a60daa571c1cd06d52b861c0836a95bf00841b54add93f20daa56dc6cd06d52b661b588a700012b5e1b5820700012b561b583c500012b4e1b5805900012b461b5869700012b3e1b5832700012b3624981ae9597045c0d74ac9910206ba563c577035d2b161d381ae958701040d74ac1934e06ba55fc67b035d2af618881ae95770a540d74ab98ef606ba55bc45b035d2ad60d78a0f0a652ace0d786e10a652ac61b181ae955f06bc1408532955b06bc4cd8532955706bc3f0853295530ff41454aa781260a2a552c94d05152a8e319828a95430b041454a9f8f360a2a54ec60108a12a6e13d845095331d8c2284a9788a216743b84a95835e04c441b4a93835e228441b4a91835e163441b4a8f835e07fc41b4a8d93d20a2a545c16f05152a2646e828a950f172c1454a8584820a2a541c72b05152a061fd828a94ff25241454a7d8c5a0a2a53dc2bd051529e63cb828a94ef0a2c03b860a94eb0a2c497860a94e718441454a718516115c3054a6f851603843054a6d851614ec3054a6b851606dc3054a6985160dc43054a67851600243054a65851614ac3054a638516034c3054a6188520a2a52fc51d106d29760cd883694b7244c41b4a598bfe20da52bc275106d29563ad883694a710e441b4a51818a20da527c983106d29364e3883694970ca441b4a49906e024406d4a47906e252c06d4a458c6220da521c8370202036a520c8370ab2036a51fc8370722036a51ec8370052036a51dc8370a06036a51cc837096e000251bc8370276000251ac837115a0002519c8370b360002518c15b051528be465828a945b08b41454a2b87ce0a2a514c00100f620da513c001126a20da512c0010c3220da511c001053e20da510c3870001287e000856f06d5287600083d906d5286e000807506d52866000892906d5) (q (ReplayFast.packedGroup 6 0x365e0bc89589a470d944184bcf862a34a41078175058600bc2f2888f179e1d1c5e88d22976f2ddc5bf8b8108322edc16e4d9587a2364e391830099e733cc4184d91968e0b72686c445097932862408ca10c0533fe67f8aab194d2e162d4828e9adb061c6b64b87970e22245c285891a1a10c2696c4451a5a0d726c7c38b015d34365c18d0d15561d0c16e8ca31b1b0e7412882ce9b1730745094bcd979a074a6c3c4f91b0d33d667a89709b1312242078d878bb620145d64d85968a22245a38b4103a60b744f781e912f6360e378823a9b031cc40814d7f85a2002c5584d6990ba147a67fcbaf08620efc2c4897b19fe22246b482dc9afb32245094d7b93de02ea6bcc51b037535de269877e9aeb2f2428f4d738ba61e7c1134d359a6a22226b8c8430f0614a26b7c0a908322e8c31f4d6d85b201726b5c57506ca02d26b4c9ef1702359e24487431acb20142074baf89f2094416786c5073a122416e840f0bb620145d74d4f994e171423783590cce10f428f831510ba353c3934d058a863412681c1a51a05340645a8d0097632ec40114ba7974e17ca5ddc24d177534a6694827697532ea426f4d6385ba1edc1ce8750995f198c1b28214975713e45d54d4b9a9621da689c97b13de0b7266bc1ef0b6e335c68987150b0615ec14d8cc7195e32ca6b0c003094e1b8a6afc29b1abb15ec38a4d5b96de2dcc1874d5998b22db4631887b19a60b4c6abc3650ae935563fc8d53894e000a68ec6b7095e3472560cc930d762b040ef4d51873a34d26a7cb7d170a2e1c20c82dd1112176c378848913de25ea6a6c80d0839352e3a188050e793526063814106d92bee6438afa99af335c5dd4d4786ca198a6a2c4891757103c2ed88051755350e4df823b03d134e664086fa994f329c16e8b7919fe162469c84189a831d443db4d3f85961b0a686cb851a1a0b7269ec4eb08ed336635b8d1c99bf2eec66f8bb919b21d9269dc273130934e62ed843109121b1269bc6f10e4d34d6218858899ab335448f4d3398b221ea66ccccd19b20d72666cc2d199934c61c582be9a5f01b42eb4d2d828a34ae03688ee976b31d45da4bb39316273a5dac3ed0e362ed40998bb29a5328045d8c2b502d22ea65d4826d174f00ec5d38bb1059d3466056880d1a3221a2693c6b70e8d349621383490596344668885d69a471adc1e78d218ba611da68fccf30cc52f2e5e588250089347612d8078974b0e745d280a89a37243c3e44d198ba623a423b81570d6e30fc12d829900f1345e28d869c987f269461f86789a2b1da43ed4d1392de144424088ef1a2301b442181450f0614a42224d0f888a05140364d0d96fa2e1c20c8bb791122e8c5db858899af335c1264b3598b22ca41004afb95f62cc459a8b730371342e39a80d10b4a274a5d4c1fd025a2ea42184d0987c60a5c5084d07993211b2682c6051a07265410b8d018d4a10145dd4cff9686222267ecca109021cd44e985a501a2247c075871503de15ec2db87830a5211140a2806d0bae0b2c361896f0b0628744c889b5046a331c14d4cfb82ae01e4474841d19f321a44064cf78a3606c267ac7ad05f133ce1b2889a99e3129c0954cc995e63322677cc2d035533b642181bf0f0620ba675ca19116211a45df84810e6a274c2d280d1123e03ac4214ce995660f7a673c85714da0aba672c53115b60a1a671ca2b18d20cd4527c177149e0922670ccaf1321337e4b785110902337639a884313a603ac2d2891f01a1336e56784b899b3093466bc9d30b4a034448f8cd581d6210a65accb5142d334e6448299114a30a40a84cc586da33140d14cd19986226a667c0af07160d9a666cc511065332e60882ab0f320f52664c6730345331e5698ad71781331648781c499870d9450b4cc18f5a25c265fc38b080d32f628d854099771ab41244cb98ce61f1a65bc7ad03cd32d61b2801699672b6450e8990996325bc2c14caf936a08d25ddc19d10de064c5dd4ba991122d0c5bd8b811752328c3a18aab19592ea612882cf073a2ea2656c41905ba2e8c655c2cf073932a66518742994f0944167839d08620efc2c4897b111227bc5bd8ca58912176c20c4ca393b21aba5d1cba302fd2e965d280a2994320545dd4bb991322ee264fc09f12a9327631c82c699371e8c23d4c99820e21aa64bc56303c132561cc80349927279c35e4c91868a2042647c50d0319323648185e89917097c3a44c89884202ca643c9690ca1321617087c09907127c0924c81875e012a63fc9b10d0531f618b87e898f713540ae4c79919a16e263bc2310e3131d61f5807c98e703bc4264c718a8a0722637c37b003531b64fa86c898d70d3c40d4c69921617e2633c26f0ea9319628a8bb298c706545d94c618bde2eca62fc26b176531763a68bb298b71a8c3894c59976610043054c579766026c3054b2996522eca62ac55f1765314e0ee8bb298a30e545d94c4f80622eca626c9e31765312e35c8bb298930d0c5d94c47901e2eca622c50b1765310e0c48bb298830a845d94c3f97661e145da4c3d976611845da4c3b9766212c5da4c399766071c5da4c3797660de45da4c35976600645da4c33976627c45da4c3197661b1c5da4c2f97661cec3054c2d976610343054c2b92662eca614c6151765309e14e8bb2984b1a8c44b4c238d461602610c6a309620daa60fc6eb1769) (ReplayFast.packedGroup 6 0x31fc6cd4b35993e2cd2666cc731999356e6448d5a987f322461f4dab993a36aa5eacbe117a933a66098ce89b8b31b46e24dfd991220ec5fa853699cf32646734ce39516338a6fdcc7f0816067c4a74df999122a3c549835f17ba14da6fbcc99064137d65308c0b13a937ce0ab88e910d137b663c80670496167a5decbc30b062ef4165819c9ac731d43df4def90da29ec6d34df1847e0aec5e64ca3899a21a437e87309aa31b74506838b0f5a20e42b88b1b15da298c29a4cdb95da14d26e0c6230552286c66d8dc09b2f1da43ed83d71b2d349601782c3175b05d46cec20f1a5334a406583591b3a0b3c5d6846f1a4a1712682cd05108532ce1ac843c9b871a7c67ec099179f15746d6c5070c9e35766ae83e51b592f260ac8ba397462f246f28bce9a4b379418a4ba3970e2f226aec0490e2a0eb46ae4ceb99d61c542bd8ad905352efe0ce8ad1177d33ae0ce8ad119d535766d8829a95af2b5c6ae8ba295af2b5c14d4d91833a2b3c5dfcdc109022efa5d1c19d159e33aa6c3ca7918e629844838bff0b4d361664e82849787331c11a8ad9136a28744c84bcd979a1d3c5e68db10e2a012432785070aba026434f8b0317860c5417d89191b0a12246c3899f168a22245d182cf1b22147c4c589cf0e6221a440680ad03de16dc57e8ad31b822efc663823515b2210c0ce84811a4a33f409486031b8632cc4da84a50b6e210c3c18529088a1cd44e984bd1b6223246a8877e9bd32b4c6e08bbf090206726a8c979085e1d943368a871aa2281a5e6cb0d1799361e6c3840e9bd70aac54383d514be37aa5e6cbcd1b621c54024864f0a0e157404c869f16062f0c18a82fb168a22245d182cf1b222094022851f1316273c3988869101a02b40f788c90b6e091c48c8d850c7e12245a38b890b5a0bdc1d28cc7046a2b646f48db103de23242db8d850912103c57e8cc7046a2b6465188050bb6087449384190cba155c4ef88430efe02a46f88c6f0172196c0ce8d2519fa04a43018dc3196619b44da88f1094a1d9407d8bd903be29643244de98e862aac47c833d083202a43bf85db1be213e4256892718de02e432d819d1a4a04a46e18cb30cda26d447884a5158203ec3b24bcd9b621c54024864f0a0e157404c869f16062f0c18a82fb168a22245d182cf1b222094022851f1316273c3988869101a02b412389191b0a12245a38b890b5a0bdc1d28657179a37a46f781ef0b6e36142448afd198e2b6455584191086176c27c8927033a349467e81290c06370c30d8deb0cda2bc465c4def8e86328c6f785db155210625e6cdb10e2a012432785070aba026434f8b0317860c5417d8b4511122e8c1678d91104a011428f898b139e1cc4434880d015a091c48c8d8509122d045e686f1168e2e242d682f7074a37a46b18ded0e8532e65978b2b1971358e5a38ca31bde176c20c8aa11ac537c65988b2b02ae30ac63084c89bdf103c5988b2b194620142ed86e70832304c6748bfb183a055c61584c89bdb36142448b4511122d045e686f115fa2d1c56c8aab08320b7442185db073a13e43a889270f6e17640ce8cfd0c06186c63780329bd71e2447880329bd336c438a80490c9e141c2ae80990d3e2c0c5e1831505f62d144448ba3059e364441280450a3e262c4e7873110d220340568247123236142448b47171216b417b83a515fa2cc45958ad90cba1fbc256841902ae176c61f84f91946323449387431086067467e86030c3631bc4f24bc395fa2ab420c8db10e2a012432785070aba026434f8aaf10861d0c5e18ca31232176c2448d8497872c0c57f87d105f6273c18a8731148206744348603101a02b467e4d9d88de36745e188889bcf185c1b04de5955e2ab46df4de3943a286c35082d1048a29126f0cc75119d374654b8be117de374266fcc11021229ec1094cd795a60a6c2bd871518da067466b8cdf11a20d726efc19d090214444b78bb90cb61d926eec3c908d9376e53d8c1110120f243c682131b27364c1fa4d0381d6340a6eccc9d17ea2fb44eb4dd795e62da4593867303460c8468d81c49bab2a545478aa30a4e13726e9c9b50b7937464148bed037a2f5427d82b69b9f257c3868a729b9b16a425f4dcb897e16a43eb4dc98fa2273a6e3c73110d136d65308218974b2e9416e4cf9815a1cc467c4bc78cce0f3c2e984770d6e1d1c5c18a1f053604840ce85b719d61c542bd80ad101a21a439889cf13160c545e38db51085371624a8bed0c9132e65b48cb89b87058c50e83b513212f262e2846f06b2032c1078175058600bc2f2888f0f761d1c14d86b7179211dc28f85d30cce0f3a6e0c469143222c26dfcca71b7b2edc6544dbb8e460f426dcc57b045536de4e9873497572a5c6398be113aa051c4af885f0dae2f545fa8828978b12245478a93155a2abc5e28bab0c7e0a240548c19036536d63c182cb0a52343e68785d695bb31fc4e48add0b2535464368da6977b25bc3618bbc9b2336446a88bc899572f1465582dc9b6707bc2db4db195a633ac0ce4bad97062df45d1c2511746328c5d64daf98d2048c3c487fa9b5b34144214cbb95161e2465d4dab889a30e44914da798f230446d34da98f62184c08c4da790aa301c2cf4da598da04626d1c8c90efd3686128863e9b3f061c40189249b3b11bc5d48b3d03d1366e5958b2d0411366617b8a0b1691))) (q (q (ReplayFast.packedGroup 6 0x3e2e5ba85f501793e265b1845319b5375639c8a2f1ba9331658f8c7318a62bcc6168c690d0a13044338cc5050d367e6168c7309b2367a6accab30c4235627c3ca6118e61c127c2ca6118e62752665ca8918f2332a512ca2518ce107a69cca951a713e0e5478c8f0a2d31f663e81ea9f0331f41d44a3598d628d441f4f7f98d628d40724f7d982231e43814f7b982231e40334f79982231e41ea4f7794c231cc4ea4f7594c231cc2d34f73982231e41094f71982231e42cf4f6f98e215927b6cc791652148a7b5cc7707a53da663b87009ecf325c5af83549667324459982609ecb324459984229ec730b4639883299df31cc6774f61985a31cc4924ce598e630b46724f5f98e630b41434b3798e630b42984cc9964e31a46644c81965e320459b875c990f321c51c899c98b731ec5958c5a9ebb03a435584089777004443885129b1719f44058414974326a4432862f11c2016c5d081369793210c0df8bc90c2e1b7a681c8431a0606fa6f3c8431792379a695ca0706ba362c6954d0d940e0d746868bba9a5f281c6c58d2e9b6f281c6868db69a03281c0688d009a2b0d7468a83d709dd3d6e1ae8bbb01a2169269fc19d1a7e180a650cca10339365e6cb819c9b73067416583489b03067424085109af70b746bd87b69b1b363416e4d3d85ba0d341764cfd862a133467e898b00c52ec618a8045176210f2659c31508de32ca5d9cbb30629370e6e182fb06292f3e5e7824702ad36760ab8d9d1a792eb65d68635044d36b61138d811b59349614d80791a4a23fc0904d0585361dfc6dc8d049a4f0a6c69381209eb300e43014f57883202a42ed87a89a97352c20c4d6581521d0c6b287a89b4336840544d299a5216642664f558dfa13326a6c0791a9a35726c1c8891b0607a25d3c8890f6e2e9c2c44d379a6e22227a9c88900a202227a8c8d703d12ea65d481e89e9f011423786d29747011442e88249aef2e8c6bb4a738e4616bc5394bd58e4611c45ea4f4d8e460c227a5c72307e93d2639187dc97ef16a41be8bf69e8f16a407c8bd49e8b16a410d4f438b5227027a0c5a90d313cfe2d482569e7b16a41124b49828214fc5a44b1b8282122c58d4f3b8282285279cc1410cd53cde0a085e69e6b129c0e18b489e67129c0888b1a9843129c3ac8c209e63129c07b4f2f894e010a796c4a708493cae253842a9e530d9416f811e9e4f0d941bb8b489e4b0d940608c209e470d943bc4f21819e213c5fb4f1f819e053c5394a45819e1fd45224f1d819e0adc5ea4f1b819e264a78cc0cf0ce13c5e06782109e2b254c2a38bf69e27254c4608a7299d3254c2658ce89e23254c11c4f0f92a619ba786c953060d310629e822f18813c2e29e87ab1635287e29e83f1143d3c2629e819918413c1e29e898e9e0b14f42d14f038a7a098a780c53d120137fe1c580251bfd3bfe1c5849b023d3bf61c581d09df70e2c0c74ef987162452704c64705aa3822708c64706a6384277bc647048a291277ac64706953bce32388a89de3191c3264eef8c8e0f82776c6470a113bae323876c9dd3191c26b4ee78c8e18ea558c5b106e62ac2772c5b1003a2fda771c5b10b9e2912770c5b1044633a276fc5b110be2f5276ec5b113e53b6e2d887749db316c41414ed78b621a3276ac5b102713b4e3b2826505cd3b463b2842709492ee63b2896f177137064c8866d076a058a6e9c9910cda374c6e04b898f5a22fc5c44ecf8f5a00545a44ecd8f5a24dc6204ecb8f5a15c458d4ec98f5a19846104ec78f5a1162762c2551c113b0e2098e089d831f946744ebf918633a275ec15319d13aee3878ce89d731b9c6744eb781c62ac275ac9f717ed3ace1108a729d630f745394eaf898629ca756c8e314893aae0b88a449d5313945224ea78f222f52752c55317a93a8e0398bd49d430c345c44e9f898e2e2274ec0ab023d3a6e4228b489d330fa46204e9790f22c6a74ac2a7143d3a4e2fe8c209d2320644bd4e8f937e1c9a746c1d312313a2e40680ac9d1321242944e87884e04a2742c0d50b55362e3b483049777274c5dd4bab9ba22eaa6facc731be936a66368da8949f31a45274c899912362a741cc8900093a0664c89bc9cff32643774e7d99321a3a73dcc99077939e664f82009cef324c0344c839906120a73acc6d12c939ce64280709ce332342e34e6f991a2362736cc8d047939ae646816a9cd331a43fd4c7598ea2242733cc7503e1399663a857c9cc731b43d84e61993a13ca72fcc890991397664e876e9cb732243f14e599912054272bcc89061d395663680969ca7322c1c64e51991603f2727cc8b03ad393663f83c69c9731fc4e44e4998fe0822723cc7f00b9391663f8592943f287c2334e43993a275a720cc7502bd38fe64e86089c7b327406b4e3b98de205a71ccc9313c938de63681189c6b31b416b4e339926077a718cc930ac138be64983969c5b32741994e2b993a1aa2714cc7f07fd389e63f894e9c4b326407a4e2399321532710cc930d75387e64980329c3b31a41244e1b98fe174270ccc7f0e5d385e64c878c9c2b2a5c4144e1398d223aa708ca491041383e63484ec9c1b31a42ea4e0b98d205da704cab50f5d381e64185ec9c0b31fc37b4e039932013a700cc69034537fe55a89dc9bdb30446f64aeb95d6319c3fe4cdf98f2337a5e2cc89178936d66398db49b37) (ReplayFast.packedGroup 6 0x267c3628ded1ef6327c73b81f5179a32a45b68da118ba3e3251ecd2115b22cc46638db9177a3a1c51e8dc120a63364648887f1a32004c7f95053945a41465eb9038992322e482750499b622e562db8b951b453eb66f9855519b1411e5818db117862ecc7f48dc71d1607bc2db8da3172a410c07d8ed11ca336e46b88d0e972b2f0c56c8b45198e34d46b88baf1a1e1c2c4cf8db9177a3a1c7688a3d1b822a1c5168da714b6384a6d9cb0b16122c343a7865b017236cc6f48b031bca2e547288b411766371c74581ef0b6e35c46878bbd1b723a1c5a28d35175e1c2c6638ad9147a37048238db69ca32d1469a8baf0e162c0c5e88c8d168e2b645988b2b198e25144ed808b174a394461f8c6110fe3eb47aa8dc71d1635340f7904f0b6e35c46878db9177a3a1c51e8dc109e2052451690489ca32d1469a80fb175e1c2c5818bd1079e37a456c8cc71be63a2c0f785b71ae2343c6dc8bbd1d0e28f46e090471b6d41268248daca097412c61f4b959bca2c0c5e18ed11b72343c6b885b703de3a2c6e38bb316822f0c7688db91a1e35c42db81ef1d16371c6f38d9715fa3d644f68ed3168a34d45818bd1079e34846468b4716622cac5ca8df3187e21fc8268cd9067218a47aa904b17492d065a08feea09b331c56c8a3d1b8241348274b95968e2d1469a8d8d17863b446dc8d0f1ae216dc0f78e8b1b8e331c6f38d9713da3b4c56c8afd1eb228f46e08baf124e2c0c5e883cf1a4232342aa80df11ea218466c8f55174a4134827808f0dc62e5462e8bcd195a21d43158e511b5632441c98e1f071e2e9a5cacc4f168a34d45d78927172a21d45e68ca90b92186c71e8e1f072614045d3504d9d1628b4826504f9a763cb45968b2b15a632ee6cd8c259c8a0b94612504d968a34d45d7870b09e205246b99049a0922e9a6d9cb0317a20f3c6908afd178635d48218db3168e40fc81a8d1316062f441e78d2115fa32346d88b31165630fc8268d111f923a2c4ed808b1b8e3f548258f54a09b32345958b31187e21fc5818bc31766371c74581ef0b6e35c46878db9177a3a1c768894513b6022c6a68cfd2096331c51e8ad91b823cac5a3903f206a344c5978b2b174a368427c870b145a413481f9035145a2da465d8d40a09b1f1c27881491b5a41246a04db39fd203ec7e48ed1176636e46e38d0f1d1636cc6b84fe997a20f3c6d88bcf1be63fa45d9504b98c23eb2824c49d1516384a823ca7d02463832822ca7d1633048c7094fad874a34c408a8f3b1aae124462b8ad9189e2e541668875179a17247c78b191f592e566278e511b0a2e542e48bcca08740fc5a08f511745410654284171c4540fe6d88dc91b86371c7f44f0b9e1640f65318b630a7a183466d503b96622cac6318e5ea073149c7514fad98822f947d6503790aa301c5ec8e36a06b3a345a08b451b0540ce73a90319e7e1f5a728cb31165a3942817c5490ffe39da816cb07160a3b22815cbb70b8940a66f285c4a04f2a145448d771a59409618d83f31ced3fee62e862111be3e847fd50238cba155c75c502198a62cda80fcb5d1a6a2db46564c2196022bfc610501d967e2ea25dfc39b1ee535de6bb8d709b2337a46c88bbf1d91406e71e8cf31bed406657e8ca0a02f20240ec8dbca02b08cc4688ed11ba5404e6a68dc716062eca808cd2119b1403e51589ff149d39b66be8e831cda112c1918eeb190d39b66be8e83089639b267dcafd194135766ae80130a4e33ea5e9cbd31ab940366028f74a017344c69b4fed983a3fb2804c7cf040a401e6f98d4ca00b186c7175003980e38da800cc051ee93ffe7d380851b9d3ff65518eae9ff714bc6c24ff998a633926e1cb031b853fde4438f969feb267c554865d09b63ae45f78f7a9fe728bc5ee8ea29fe30e3c75c4d8989f236227f7cba91e9d3fb67418c890896321a7f5ccd51a153fa67458d109fcf267c27c8f1b194a36840138c151d813f9657e8fc89d1f3a445578aad1d1e34dc69e8b7b1702352a748cfc3155e2ab47488d1316f22dfc6a54fe394823f727f0ced115fa3d627efca8f152238cc3748e309fbb2ee457e8d3e9fb72a545478aa309b93f665208afd194134460f78d5f0b6e34447e24fd797863b3a7e8cfd119593f267e58a411eb22ee47688d3f1786343c6938fc89fab2abc5568fd39b4235bc7e8cb7719513f3e23a8799174a35027e6cd771ae2343c5208cb115ab2bf469f4dd39ba62b54336868702c52b565688ad517813f2e6f38d969f9316dc6b84b3b96762dac6a84fc798963d8a7e2ca4117793f0e5578aad09f235126f5cc79192637aa7e0c5bf18d22a1c6d38d950ff53efe6088c790736167a6b6c4d918fe35b270acbe30e46003c70a4fbd94c61c8c30389969f772f8c2d48a051c293ee65f285a90de61a4a699cab3028225846994fb796c6129c3b98cda9f6b2f9406788a30d253ece53180cf034e265a7d8cbe512a6163c3494faf94c6254c49089969f5b2dd41c5843301793eae5b1838b1072336a7d4cbe50c8e01543494fa794c6191c22389969f4b2f8c2d886d71c293e8e5f285b107821a4a7d0cab30f5a12346994f9f96ea1eb43a980bc9f3b2d8c3d680dd19b53e6e5f181bd1c293e665f1835b1c293e5e5f181ad1c293e565f282030d253e4e531827f132d3e4655981131a653e3e55982d31a653e3655986431a65)) (q (ReplayFast.packedGroup 6 0x267c3858a87178636e45de8ed11b4e296c5168e689f5b405c7bd4b959bca2e1c5d9504d9bce365a5e6c501071e218c7e94e0f8df23892706ce0d14d6383a5bed03f206a2d145d78e911a6a35c46ba85b703de3a2c6e38bb316fa2e0c6c450679546341a837c435183a3ae2832d03f206a2a246a08af3210541865548eb8a0bf2f5c51783751d45415e69d839320f9366e6c6907ba0f632b26dfcd6f1b4241ee5558ca89beb29e46fa504794f621b47bc507f8aae0cf465dcca9194936ce81f9035168e2c0c57e8b0d161636cc65d842f05d641fc6878d7720da249c8238d0f1bce2c0c5e883cf168a379469a8d710b6e07bc7458dc717662d047e78a811a2a41ec54480b51b7d411e6ba90431a26411c5e883cf1a42323481f9035168e2cb45988b2b1d16371c5d98a91151e32ac7e48e1f01f6251404587991fd233647ea8d41187e11241c98d9b10fd411e0f785b71ae132ee6d98b03161a32346d88bc3168a32ec4bc90471bce365c57e8b03168e2d146dc8d0f1aee3d645208d7120ae16dc4cf892703de3a2c6e38bb31aea2d0469a905d20be29b45448a81174e34545b48c5120c23df45f78c0920464192823ce8715b2411c81f9035168e2a1c8378a2d20d141be8218d13145a41bc5de90671bd641ac3858e1ca08f368c6bb8fcd03de343c7458bbd1b8e2ecc6ba8d35175e1c2c8389074997736cc57e8cbb1b662c2c5868b031b62411c5e68d751766371c74581ef0b6e368c6488ad91ca23a1a823cdb316062f441e78b0d15fa32346d88b31165638ec087856b196e30fc8238d751682413407d89451a3207bc5ca504d9bce365c4f68b0317a20f3c6908afd191a2f0c7688ed31b723d646878d710b6e07bc745904d1f59366e69d8e449b7f32e45d3507b9d1634846468b4716622cac6a38d57187e37cc2aa886119b241ec5d24fcf960637946b885b703de3a2c6e38bb316824174836899f1bce365c57e8bc31ef6301c768905f1eb141fe6468db1178637a45a28fc51b722ef4768907f1f8a2f441e78d21191a36c45a280fb128a022c7e78b2f202633646ba81ef1a6a368c5d78c0720ba267c49390611ef93f3e81f90351b6237a45a38b3116563f3c6f48db1168a34d45d7899f1b7e2d1469a8baf02962f441e78d211bd22cb45988b2b1d1633646e38df3176630fc43f8d3b1b36128c3428e45192a37d4696905f1aed366e2608d9a9b7f07bc2db8da31ae237bc6db4fcf9aea2ecc7f490131a26371c61f8e8b10fe07bc69d85b71b4635c4603907920fa32546fa8d2d10ce156c6d08fcf09f2267c7bd507fa0862d0469a8bb3175e371c0a58e8b03de16dc6d18d71180e41fc80984c11b7e2e9c84180b51a8e41f464a855b1a5a2a046fa4dbf968a410c69a8baf133e2a246f68f7b03b236fa83fcb451a6a2ebc4cf8c071766371c74581ef0b6e1b146468de91a162cc459583f70f260e247f48cfd187e21fc08a8f2b1e7632e45d38a891b4e37b47bd81e3193e07646768fd318920b346308d84965f2f441e78db1168e2d145988b2f165641fc6ba8d35174a421483e82f9198232dc61f8df31d1607bc6d18a89174e1304840507f9f8a36c46f48b2d16622cac5d98fe91b8e30fc745887f03de34ec2db8da31ae22a0469684c120fd42166f48b4510ce0e4c8138ba6a1072cbc595908196d21f1a83fc6851c9141f65968b2b1c9a128c722507b965a2cac34288671c9941e60a58dcd20d61f5c7bd507795461be46835075945a293a838cde914fa36da6f5ca3f145a2a1c6088deb147e28b45438c1114b629747bc813f06023c3c5f08fa714e618dc8384deb9c261a8437f89d11e2e3c3c04e8f7b1bd62fac839c9411ffd41c64a08e1ea0df2a1c687906d0e163872836d03f206a3a4482b5067968e40fc81a8d13150e2ef4833812310da41ac7bc83011b763832835c4f90aae0cf46a25069968a34d45d7870b150e3872833c70b150e048c7065065995a2e943948c5d03b6418e7d0852f1c79418682e8d7508fa297c70f865d1b7d417e82e8d75124e267c7bc847d14be387c32e8dbea0bb35d42ab833d1b7d416e4f68de71b2d416657e8def1eb2379c6cb505796062d145d78d351ae235d42db8cf9976633e40f74cbba07e40d45e18a411f963f347488f590e163a1c56c8a87145a3872648cc9115fa2f0c6588d3f1ae2343a648ca87178637a46b88d0f1b723b4464886ff1e1e37bc6db4c91945a293a5e6cb0317a20f3c6908afd18ae32345e18b4516622cac69a8de7175e365c385899f13da41240f78e8b1b8e2f3482481ef1d162d1469a8baf133e2c0c5e883cf191a2cc45958a3d1a1e35dc6038cf50f2637cc61f887f1e56331c5d38a891bda3dec0ec8dbe979b3b447698db91eb22b646878d77150e2f3456c8b451a6a2ebc3858f2b1922331c66c8ce3174d2f3643f85a1187e37cc5e68cd908e606046718f55174e2da43ef8cc720aa09a46028d15185a2c847854bcd965a2cac56988b9179a09a405a8f031a8e32ea5e6ca8716062f441e78b2f16561f1c5b68a2d179a384c52d849d1ef235cc64f88951ced331e5978b2b16d21f7c3e34cf5980e3a2c6e38de7168a34d45818bd1079e34846468b2d16622cbc5958cd91172324443f8d190572201c7aa905515122a045d38d1516d2156c3e38cf51c892b6656c8cc7143a370282ac5a1175e) (ReplayFast.packedGroup 6 0x2fd471a4da59b4a38da843cdc7168a35d469a8baf124e2d1c6c68b8717a2421a829cbd7209f28bc81c4da5981e2e92843d0870c36118c6548f55176e1a5432e8ba513be3882843cb451aea34d45d78927170e2f441e78b471b1a38cc71c865d095a2edc6f98ca90b2223e45d24e0d9da2383452a8dc4966312cc1928df6a093421482490571b622f0c5868b0b12f21d3c6d18d7703de343c6dc8e871da22b647458c851aea2e1c5e883cf1a422d1469a8baf168e2cc4595824f210e33645d28c0f1b4a37cc1e18c3f209e21fa824d0851aea2e1c5e883cf1a422d1469a8baf043a415c5e18b47161a25e43a790491aee07bc6878e8b1b722ef46e38e871da22b648298a3d198e33626d2c21d17b23692663c3c309c612bc6f98f55174a2f644138c0f1c69421657e9085168241745a28d751a6a2ebc4cf8de720ae413466388f115b23a1c6dc8f59208e34ba663cb4120ba2d146ba8d35175e249c5a38d8d209a388471c8cc715b23a1c7ac861b20b332a432e8bb6998f41745a28d751a6a2ebc4cf8b471b1a2a1c7bc8acd19523fd45db50859aea2d1469a8baf133e379c82b8b0d161625e48428d0f1ae216dc0f78cc720b225e45858b0d1aea2d1469a8baf133e2d1c6c68a871f5a421c5d2505995b241646974cc79aea343c6b885b703de3a2c6638dc7168a34d45d7821d0e162e1c5e883cf209a27b45698e871da63d6481b8df304863d544138dc4998f343c6b885b703de3a2c5a28d751a6a2ebc4cf821d0e162e1c5e883cf168e363482689ed16622cac5698e871da63d6460390371be630fc43f8f2b198d421e6428b8717a20f3c690817b049e33642578c25210d3eb66048ded1ef632a40138bb6a0b341344f68e8720b23b4a663ccc7174e2a247d64ad395b22a1c5168e1ca10b36e48428ad29b672ecc6b8905b9b8e16dc74581ee95a73a1c56c4c25965a2cac5698c24a0af2c0c6d88bc320ae35d482d90571aea2d1c81f90351a262c2c5868afd160636cc642908d085e0bac82188e5031641f45e883cf1a42323481f9035168e2cc45958cab1d223f244cf8c0701f63dec8328fe8a0fb2ecc8098dc71d1607bc2db907d1ae2343a82dd05b202e02e46d18fcd19f141f60c58e8b03de16dc83e8baf133e35c46878b2ea0fb323481f903517862cc45958db9165e3b444cf80fb011613e47f48da1187e21fc69d907d0bb20e4c6a05065a0ca35ac61f505796062f441e78d21161a36cc6468db117862d1c5a28b311656379469a9057168a34d45d7899f16162c3457e8b031b662f0c6f4908d085e0bac67a81ef0b6e35c46878db9177a3b446f78db6a0af416c80b842f05d602e46d18d7703de343c7458db91b8e3b445d98b4111ca03ec0458cd91be62e942ec8c3f174e415c43f4cf5968a34d45d7899f1bca2f441e78d211bce3a2c6e38bb3168223940c58cd9165e062c5a28d35175e267c8268bc319ea2ebc4cf8c071ef629ec6974cf59da23d648238d2e965f31e46468bc31b723b4460380fb01162cbc7bd505b9d0e36e46878c8d168e2d145818afd161a2c2482d8de71aee365c3a7865b1eb23b4c5208d710b6e07bc7458dc7176635d45a08d3501f6276c045904b1749405e6d9908d15b2405c5868b031b622f0c67a8b451a6a37945818e8b1b8e2ecc7458dc716062f441e78d21161a32146468bc3168e2cc4595824f11e2042c66c8b411ae625e43a7904f1aee21fc2d08d0f187e36e46f98ed10572201c5d28df11ea933d60f785b71b4635c43a7865b1a1e36e467a8ed0a02f36c480b8d7516062f0c7458dc717663f343a788f12085405e0f78da30e9e23c48214c2584d2309405a4dbd9a8e3912825cb0317a20f3c5988b2b1b8e37cc8258f5499eb2d1469a8de5190a32345a38b2d16622cac0bd824f11e22e9c5a08b952026413c43f86e3187e2f3c15c8807174a33f46278325072639146d58e3d05f221d462e8b88a11b42347438db91bce33d453d8d2e99eb2d1c5a28b03209a3a1c57e8f59148236e46878d710b6e07bc7458dc7176635d469a8d8d20da267c6d98cf51682062c0588f791ef6153c23e8bef1d7236f267acb47168a2c0c8268e8715fa3d645208db91a1e35c42db81ef1d16371c5d98d751a6a3634836899f17a22c2c58689ed1b66321464689791da6301c7bd8cf5202e0e241fb8ba71eaa420c7959054984b3c0c6a38c251c91423656c8b47207e40d46898db1211a3a2c6e38b0317a20f3c6908b0d15b22a1c81f90351b6632146468b3116563f9456c8db31aea423c5a28d35175e3a2c5818bd1079e34845858b0d15fa2b64543904d1b6632146468bc316622cac4bc90852102093c67a50819da23d641278cd9209e21fc61f90811be5423e4788b409fcb2e545d98e91133e3f947458dc7172a36cc4bc88f120853f967f28c071ef6327c0c59043049e3364827887f0b4230fc73b8fe9100e3d541d9810b1ae542360f78d110b6e42346d98b451aea34d46b88baf1a1e42144bc88f1168142368468b451a6a35c45d78d0f21162ef2846cd711a1e36e45de8b0317662c3456c8db3190a32345e18b311656093c478810b2116404c8218dad09f225e4768904f10fe168461f8bcf0572201c6d08cfd1be337c41d98e76a117267c3858a87145a39a452d8f71201e42265f68ea2a10f2d148418ba6a1031c2c8078ff2a10b)))) (q (q (q (ReplayFast.packedGroup 6 0x3dd26d8ca85014e3dda52fc08b1c6d4176280838f1afd2f460a4855b1bed35d628083c91c492b6631488f91c7141661fc84e11b113e462328f909beb0ba46fb507199a237da595caa91d8128f66038f7094af251c46d8d88a087251c46d8cba996b32d47b14d4589f207644048d44997313e45448f7b1bda07646a2504b8fae3cfc71a505f95523f9a7e8cd8d067a155c7e84cc1950230146f650839b1a05b4046907a965b363431585c920f541e62c88e44a0db2d9c6d9cc5d1f41404e32e8eb8977b1ef47094fc58cba2aa44ef8c151d712f0e60a8bc29bd337a46c64b47968e33b26f4c8db128e41ea5e1c6b31d712c2e48d8c889f9b28b41278e1ca07f34ec7244b479b0e34b25a2ca7d20af048c7344dc59b8a31ac732504d8a020e3c65d5049811a05b41928dbe96832d0482482eb209a415c6428b45081617645a3903f206a344c5a0904901723f341758b0b161a2f0c6f48fc51b722ef48098ed11b6641b46f48db7180e37bc53d87d720f23cfc59682f91982420a836cd41175e267c6f78db6a09b2f0c8268afd1a1e36cc7ac8ed120be41b282bcb4516822c0c82b904b1a1e41b44938a3f1766371c74581ef0b6e35c2825cb47207e40d46898b451682412405c8fcd05d6415c5de904b1b8e3a2c0f785b71972410c8354cb9978636e47688c07177a3f145ca8cb91ef63df471c8a6d08fa295c08286370f4235fc79f865d147a33a25cac13f1e1e18dc71c8e210c3619746bf5043a09237a46b88bc305d6343c6dc8ed1133e02e47e68def1b6d2d165a0904901723f34175842f178637a45a290431a6a2e545d78dc7133e3a2c0f785b71ae2343c6dc8bbd1da237bc6db4b2d9bd22cb459590711c0a32542ad8df51a592d06824842f168202e457e905915b235d45a28d35175e249c4cf8de720ae41345e187ef17a235dc82e8e2f1972297c7ac8ed1180e3dec53d8d2e97a335d45a29059209210bc5a085d9174e102c6428ad9170e2f441e78d211a6a2ebc4cf814b043a2f0c6878db9177a3b446f48db720922c9c05c8b0b161a315c6d88de9165a2cac6f78da303de3364838908316d209a405a8f0b1a8e30b47028d2d192a37d252fc7ef168a34d45d789271c5e267c5a38d8d200a297c6548f7d0a9e2edc5f7902299732f0c6dc8bbd1da2297c6038f7ca0e3412482b8de90d0a34b45eb90709f9f29ec6038f7aa0b3412405c8ad9168a35d469a8baf124e2e1c5e883cf2092415c5a38b0d16122c2c2178b4120b235c46bb85b71f9e41740f78a891c423a2c5d3865d095a32e46568df31bd602d282cd049085e2d045848b0d15b22d146ba8d35175e249c10e8b471b1a415c6d88bc31a1e36e45de8ed120b241746d181ef1d1640ec7198a591b8940ee64f8d75170e2f441e78b47168a34d46c6865d095a2edc6568df31952318c81d8501022a2e9c5b38d3295b30bac82450599c72388430d9058a0932bf48245085895a35f2824d049210a2b648348c912092421456c906911e2383482d9043168e40fc81a8d1316fa087482b904d178625e46d98f591da22f5c8014e0d950e28b482b8bc3168a343c6dc8bbd1c1a343c8458bbc9c1b2ebc69a904312f23b447068c0714b629547b890311b8938367348fc100ca295c79f8dc499233f344788a2d17862d143a7865b208634d45ca8baf1b8e3a2c0f785b71ae2343c6dc8ed117ae27fc7514db3960636ca834d0691d1607bc2db8d712092421456c8c911c1a28b482b8bc31a1e36e45de865b1da229744e880651e2e3cfc04e8dc514b238cc5eb878f1dbd29766f490451b6d37ae6ab903aa0d341248428ad91922383482b903f206a2d1c6e3904b1a1e344c5be8927147e2c0c5d94a3f95222a3c7194e0d9c1a2e543a790429c1b371c74581ef0b6e38343a790429c1b415c5e18b451a6a2ebc385821d1ae2343c6dc8bbd0cb63832648d049210a2b645169057207e40d46d88b471f9a2a1c6488a3f207e40d45a38d132096343c5be89271fbe2c0c5d94a3f9b8e3a2c6888d13147e343c5be870b1c393246824908515b228b4824908515b22a1c81f9035168e32446878d1316fa1c2c70e4c91a092421456c8fc516062ecc6e38e8b03de16dc648906915b132468218979192128fe5a3903f206a344c5168bbd147e41ac6f590451b2a411a51fca3f150e3044516870b124e384c8228a5d1bd638cc5f0833d0aae250475b8fb31d5d412e7e28b0317653f366d88bc31b463f340f78e8b1b8e2c0c5d9505b972a416c6b85085a09a3a1c6dc8b0315fa343c7ac8db3948236ca838cc0b1c6d412657e9049168241c44788b09161a421482b904d13da2b647438db91eb2343c6bb865b1da635d456c8e871b72343c6b885b703de2e1c5e883cf1a42102c66c8d7515b23a1c6dc8d0f1ae216dc0f78e8b1b8e2d1469a8baf043a2e1c5e88b471b8a209c7aa8bd7145e38dc7518c0f00262e9434a904aa0e32c2458690491682421482b904d13da41c47438db91eb2343c6bb865b1da635d46878d710b6e07bc7458b8717a20f3c6908b451a6a2ebc8298cd9210e2d146ba8d35175e249c10e8b471b8a29644138e33095a2f5c8258da4a0e32b648428d75168a34d45d7870b1bce28b48388e1d14fa34ba838cb451a6a2ebc10e870b20ae2f0c6dc8bbd1c1a196c6bb8b451a6a2ebc385907120e935266a48e04947b) (ReplayFast.packedGroup 6 0x3bb663789791c3a23c45d14e0d945e382c6b9811b02c229f46138a8f1526383477690f11be6229414c893b1c9210ec17c8d171d8e32dc8588c391cb143c65178bdd17aa183c60f8e829ddb28bc4ff8c6f1c393f7e7458dc70cce0f3c6908d270b6e429c8518cd91b9235c484d8fd921321bfc4e880651e2e3c3c7a1809d20aa34b432d8da31bc631446908cd902c229f46138fd91a162a3c5488e8b1b8e37246f988a518de2c344bc8a5d174633b44788fdf1c3e1a0423a8e551ce205cc6458ec7196e2bec68c505593a23b5c37f8f0d02c229f461385b71fb2342c54a8a8f145e361c6f18ced1be6311c34088a51caa1fe469d865b1b4630147bb8c95154e0dd426e8c85202d43b633383cf1a42349c2db8d711fb236dc7458dc71b92426c52090ed18de199c1e78a2f14fa2f5c6e38d211a4e286484c8dc91c3a23c45d189ff1dbe12ec3a087110e9e368c6039054944b28bc50c8e691c3a042c4ff8a251dda3a9282aca5d20a943be6c39054a1db2f5c51789d106ea3b7a773c33d0aae35fa52ac54b18222a1c5278e690a9e296c86e8da6a1d743ac52a8ee71ba62b5c6758a5519c2357c5818fe117662f0432d8d0521ae40dc79b90d8a1d7357c86d50e98876391c6b690e780563a6a872c8f11c25438e6a98d9f19ca00ac79a50238a4e28bc5539022a1c3357c86d50df94b6309286ec13f06023e9c53950db99aa34025e9cc7f0dfe27447878de317a63954637868114ba340a6f1ca2f00262f7476f4e0b94fa042c70550d99fc2436451786ff13a23c3c76f8bed1ed2378a86ccd63194233546854d6388d6415a7b4ca7d10da3ce62358f709e6f23446288a7d184e28bc63d89ff0a4e004c5e98bcf127631bc70e86ff1e1e2974681868102fa39540b9832f196e3cdc79c8e591ed230c46b150d7a1aa328466a8d0aa1ab301453e886d08d63dc46ca905694ab357c8464ee79dce43446af8feb1ba6357c52a8cd51a1529566508bd7145e42544e883751dbd403e5178be114360acc80786ff1f5e3c4a869c52717a93b9e6af8cd51a01397e72c8e5f0b9a2bea861ca8318162f5c517854b2186152c5418c0b17ae286435086ff00ca3b9c7868f3f21a63dd2861ce69218629545ea85e11ce9434e67a8f6ea1a3357c84650cf85663b7a866c6e51986354c7d6907d17122db476590cb94c63e22864ca2d049e293a860c6dd167636625c3c10b093a384a6f2cde5170e2ecc6e38e8b1abe33548608d0099ff39a452d8f70a1832bf46f28b871766371c7458d5f19aa342c6c08cb1218233fc1758dd299ff37945c38bb31b8e3a2c6af8cff19aa342c650870b145e31bc5a250c788d64112860d0c11bca2e1c5d98dc71d16357c66a8d00a1872a0c80750c19bca2e1c5d98dc71d1643046af8cd51a1636045dc8afd1bca2e1c5d98dc71d16357c66a8d0b170234d48618baea18337945c38bb31b8e3a2c86090c71b12357c66a8d0b1b022ee457e8dc71d1636046588ca71ba6267c6508def01723412863c3bf0d8a34d45a18d12a18b312c67250c39b8e3a2c6c08cb1194e374c4cf8ca11bde02e46824ca78e16329a860cde5170e2ecc6e38e8b1abe33546858d8121822ee2653d09515fa3282860cde5170e2ecc6e38e8b1abe33546858d8119622acc8608ca70e16425457e8ca0a183374c653899f15fa32846f780b91a0942fe53f8d89106a413427a8a9f1c4542ee5ff90baa17b161c6fb5043955e2ab482150bb920e36d285ccf1b013942de3c487211dc5365e6f38d969c1b29f464284f11c1942d65f88ede98b71bd462d50b39c6e24c473a4b7d87362df47df50b198520a6472a89ad15f62c3461f4d659d2235945978d3ca15f2bec72b50ad991a371c1e783390aaa3d546f990ab935a30a472a50a994f23dda7abcf731e363e6a6a1cd4b1a85359627c8aaf155a35945bb8f56a14f2c0c5d98a411ae2343c56a50a597ae29e46058e3711f63c343258f76a1472c0457f8ce11781428653d86a10dfe3bbc7878fbf1469427e4008e1d1c66427678b809c95ab2b546584a71981629e45eb8be1143a286410e814b1cea38dc7bb8d87126228d446287111f623f9454e8ee514e23a8a84dce911d1e2cbe5a18b2ea1333f845818bb2a12f061c767509594fa28ac091854b1cd1415e53e8a2b20ad424e57984c10d0a32d665a8e00a11f312c84750919f463b92653c4f9194d33fe27c8cfea11f423c7e350819ec6423e1728b369fcb2a6c7bb50559c6e39d44988a349be331ec5d98c8d03822f3c72c8c3f18622bec4468d6299eb30042908e749ad7048c4368fc0a06721542908c0720663dc2597cb3f1b063a326e5cc0514f2361c6e58fbe99f332940138da0a02f229414c8adca0cb357c7f5cfeb17713fa651d8d5f1849331e5ee8cc69f3f2f947cf507d96de2dd474c4bd196d22f42846ccb11fd73fac6c04ccd91a23332612ccdd194140de66a8f5a95a70d7c7514fad96c62d747654cc786be3b7a6d2cb69066237da843c1851acd29765fe8fbe9a8734f46a15031830a32a2845cb691bed2df63748f7299c328746704dd3943a374a7f0ccdd1fb13f2e7e58a411fc12d066378b409fe7004c7f9505b94fa32143838e0d9ae6382e3de8e0a99231ed47dbcaa71f2d3cce7998a631f6d41a63f58f5ea077197460a89df1dc137ae4ab8e10a047192c5d54bb79816)) (q (ReplayFast.packedGroup 6 0x4c5e98bcf0ff205cc473893b1aa632dc6cf8cd318ca3662778cca119aa342a6b5cdc71d16357c6b58cd51a1535ae5eb8dc71d162b5c67590cd21a233845e08d5f1fc228bc5e38b7f17022e0c650854b19aa34046b590951a0a1a8437f89d100ca3bc47868de31dbe3cfc5e7876119ea30ac49d8d0311da310c6e28a7d0a9631fc5c18c0b176e42cc73a8e3718e233f463e8c6b14b2323405087b31c0e39946d68f010f8a1cb47294dc5a06e2c740be90e304ba0034149887f1eda2e446f88dc49cd32db462c8af3185a2c7c87d8e00a143304453e8a2f17c228645eb8c070b7e42847348e1d13fe153c7a387d71d6615cc7b85111945e3c743768fdaa21f05b46a0510d9fe637ca885ca2f13a20dd476f50cf945e2f8450d90ce944b30445178be114362f5c51290cf8d421bfc4e88fa7219e3c4a884c8f109b63872512cbd70b7e2892883c7df1bed3bd65178eed1d220dd47514e0782161ef47058e071dea1a82850cc0700ca3cfc85990a11ce93cf65eb8a2f11a623c479e80651c393bb67768d3717452eee6198ce49ebb305c7cd4e8597ae3a8a7e6ca2f1f99433657e90cc974328bc5d04bcb954e3aba874c8d51a7f059c7654a5d94f62972866d0cd1a7e199c1e78d211a4e43a2597c4c1165d43a68748b03176543a62db8fd91ae236da876c9e111fa3b3a866d0cd05d643b250fca79180a21b47b850ed9a7e42646af8667079e348469385b7214e28bc876870b1ba629f450f90cd1a7e199c1e78d2121da349c2db90a7214634246e94a1f99b2093c6378e1c9a13199c1e78d211a4e16dc5818bb31ae23f6453e90991abe3a2c6e48a2f133e1c2c637865b12f234245de8da30d0235cc08d84f1201a34b40be8161145e1c2c6f28667079e3fcc7348e1d1be6319c47888a5143e3bb45e590e8a01b29f44cf814b0e1640346028e690c8a3dc2684cc6f213216dc581865b1766368c7ec8a5d1f8f33b468550cd9a7e42646af8667079e348469385b7214e428c8768d5116062ecc5208fd91f92414c66c8af118ae342c2db8d71133e31bc58480b91b46301c53d8fbf19da29c46968c2d163e43d462290cca20730b42608af30b762ca459191031c022b8c5708fc706ce33dc661843b21963a5c5b586891b32362e0c38e049e6f0b647264e0f954629fc70750df887616ec224855b21d205547024e578b22318472b4d518cce0f3c6908d270b6e429c6e98a7d0cce0f3c6908a2f0e162c0c5d98fc917ae3a8c4ff8c6f1c3934fe69f8dc71d1635441759064984b21b46124d3f9b8e3a2c6af90db1b8e3a2c8688dd31abe35448328ad719d633845e090ed0cb634143858a2f18de267c53e8d3f206e3cdc86f4ba1849e387286fc99f0e1639a475190df1ecb2fb47b84bbd94fa042c5de4d3f980a39a486f8f709aa3371c7458d5f21b6371c74590d121da354469f8dd295bf357c05c8cdd1a0935466e38e8b1abe436c6e38e8b1abe1c2c84a8ca119aa342a877ca7f20453cf66e68f3f1e7a286460590eea0832a8c39c9040a14b43cc6c34d4b846616ec6968cd921d729e481150eda1da3a2c6e38667079e348469385b7214e428c8758d4b0b6e3f646b88db69a972c0c5d94d3d99c22f026aacd552159441675b8d438cba2caa597ce0121cf005c65e8cc319de061c87350d397ae28bc869509186023d246c390909acb2f5c51785e106ea2f52875cc6f21da3a2c6e390991b923a3433383cf1a42349c2db90eb1aca3f647488fc321360bac05c8d71165e2c34584842f1f92368c5d18c11180e29ec6a18f53220a2c7c5938d2d1af61e646e590911f9d441633383cf1a4243ac7458dc71b92426c5d1910514f6304462b8e91165e349c2db8d711fb22abc5568a95151e29045488af3159e3a345178be11ea634f46a58b6d214a34b461682331aa23c2c70086cf04d227ac56f82c91eca35cc6408ba10ace1f1c6c58c7b1a1216d444183129a1334247428f5d1776441c4ba8584a20f441c292831f0e49441e53d8c0717ae28648838bd5221216cc2f0830121662df451a5109888203344fe82b110b1441e09e87d5122e1d7c4c34d65a1da3a2c6e38b031765350e7488b2f155e2ab47468b3d16f6350a852ca7b180e30447458dc71b923a445978fc3214a372c66c90911f9e327c3cc84751af635948368393217944165eb8a2f190a130466c8527128a3c7404e8a3ea207312c5948c2d0dba005c59d8cc31b32200c7b150a5928a4292876d0ed1abe436a880cc0715023dd287fc741200543b687582eb21d943f655185d91c4943ee5068fad1aa143e62ec8e229f131b946618f891d9543de67e87b321d12f2e59f8bca9ddb2cf45e550eda1da419287ac17d188a4202876d0eb1a7f357c5eb8a2f0172341466e830106ea2f5266ecdef19ba3282848cbd717c2287418084bb1e923f9484850eb948e43aa7e6c5271f9a3d1c03250f39dbe051a875d0eb1d16371c33383cf1a42349c2db90a71ba643cc7ec8d711b6e199c1e78d2114823a2c69385b71ae2343c69f90ed177243d41278a2f14fa371c6e4909b21e2274477650f594823a2c6e38667079e348469385b71ae2343c69f90ed1772429c8518fdf079e348466c8e0d1d1543ce8758e8b1b8e2c0c5d950b1950628bc5f08a1b0d421bfc4e88fa706ea3b7c5f88aa71e2543c62938a95151e28bc76b8aa709b9) (ReplayFast.packedGroup 6 0x406a56fc7a70bc636aa870cbd71d45288660f8a9f10563bb608e8f96a01b0dd45ee84ad183e35f2850cc511ebd42165ee8013183221848424f3d98a6367a7e6c5df0792385a6f2cd2d1b972c7c6724b4d9b0a2d3471e4fd7950a3dda84dc19f1f6d2cbe0b28fce9fef2a7c60b8ff69c1f21cc7074d1196ce3a0261fcf231aae2bec61f4dc399622f1c6858d80a06b32cc69a85c49b933d3c59f8ba89a6f0efc69b8b3d1b9240d48668f511ad134de6e49035219a34dc6b44dc79b2e27b26e4cdc91b8e3a2c6e18fe19a223f82828cef70d41426616c84d9211e061c6a44bc799aa349c6d14e8d9c9a231c72350a78f4a39027a9cc471a0541be554906e9aa32aa455b8fa4a10f13e467c8da116ee421a5d9cda11832329467c8435165535ae60e8b2a97070cac7134b0f89822bcc5878e00977f2ff45df4a55936e3b2a512c7951b1133fe6048ded1ef6009c6bf4deb8c3637aa844c1f515f5403e4cf870b150e3044517900f21122a1c2358cfea19f30445eb8a2f17c2286c54390cf14aa2892866c667079e34848668b831ad62ecc7ec8d270b6e35c46db8d511ea643345c18d6b1766199c1e78d211a4e16dc6b88d0f214e428c7468dd31fb22f1c69681fb1fc611fc84c8d5f1b922dfc5c09051165e3362828cbd7145e4144869909b0bc23f5a5e3d0cd178e2e0c6b58bb30cce0f3c6908d270b6e35c46878d51214e3a346e98f531486290463781fb1b963f8a7a9cd6b0cce0f3c6908d270b6e429c7468dd3213202e46d14e8da19a2e0c6b58bb30cce0f3c6908d270b6e35c47ec8db714fa354433383cf1a4243345c18d6b1766349c2db8d711a1e429c85190991abe3a2c5178fd91a162e046e48e8d1ea62a3c5208a9116fe37946378fcd18de29f45178a95151e290479e8da3214240347f18e91113a3bb4478910913a2442c76b8a21154e13727e6cd2d1f9a368c8508fe3113a234462890e116422b7c66c824f17423c3c3858f1707363a4404e8ced1dda38cc0be8d54a1c332ac5478a9121c238743858f171d223f0c04e8eed1af61e6470f4fcd9aa22c446378667079e34848668b831ad62ecc69385b71ae2343c85390a32132357c5178b7f19562a3c5488dc91702379432d8c4b0f962c747f18bd71f9a33648718adf001a43847b68c251c393cf653e8a410cb61f2c7f18bd71e7a3bd25becbfd16f935466b58667079e34848668b831766349c2db8d711fb236dc6b58667079e34848668b831766354486582eb1f91432e33383cf1a4243345c18d6b17662f5c5788c572132357c6938a2f1b92379463780b9085e368c86590cd170635ac5d98fd90cce0f3c6908d270b6e35c45e38a411486372c6968b1f180e29ec84c8d5f214e428c6a58bd7145e342c5bf8b81098243045718ae121fe267c7518fbf18f633b484b90f4a1ff43346b590990cce0f3c5c18bb31abe3a2c6e48e8d16fe2e046f28e911dda43fc6c150cb99b241448698e910bc23bb4801c9452005360e6f98299212e33bc0c38d82a12f330c8659096a1ff2f5c6f180fb21fd372e6038a7b18222f5c5f08d651b9639d48598a35118a3bbc7868fb11fca3ad26a8cd6b0cce0f3c69090cd17062ecc69385b71ae23f646db8d6b0cce0f3c69090cd17062ecc69385b71aa23f248538dd32132357c53e8e0d1bca35ac6e490cd16fe2e0c5d98cab0cce0f3c6908d270b6e429c6b890a31fb241546968c5112f22b7c8708c7f14fa42646af8a2f18de34247ef8e1c9c1b33641278e0d21e22742706cc6f174135566aa8ccca0ab43346b58667079e34845c18bb31a4e42646af85b7214e428c74590551c1935468668b831ad62ecc33383cf1a42349c2db8d711fb235446db4c25993e1c2c78b8e91013a387c7764d518cce0f3c69090cd170635ac5d98c6d1a4e16dc8538dd3148242646e48d511f86426c61290cd170635ac5d98fd90cce0f3c6908d270b6e35c46e490991abe429c8518ba31a5a29f45eb8c4b19ba2e047468f5316fe2b7c6bd817b06ea444266eccd918de3f32612d0a11b452e8e53e8a411e7a2e8c3a790a11b453f5e63784a9200625145d14d6b95fa35aa597cb1f0b762bcc2608b2f1c02200c5068a971fad40de6258fe895bf2da40a4855b1642339467b82e917a22e4c7014fe999aa3d6a84bcc2d0dca33dc765843b16d6425c7024ef1886a3fb2860c4c1163e30b45978e01100643026b5cdc71d16357c86d8dc71d1643446b58dd31de235347f48dc71d16434c1808ade9fd30bac8324ef19b8e3a2c8688d6b1ba63bc42608ad719d643348688ce117823fa46af8b7f170240dc6af8a79181633546858ca10172341460890911bdd40de81b8b1f220634146378c07219a309453d8bd71fc2287450d8b7f17022e0c66e813f0fae3cfc87b8cf721ea3bdc8198d02a1ef136471b90b3191a43da778c2eb20c94386478817b21c13d9678582e89e1f149c5178ba10dfe27447878f651dbd35ae6e38e8b1abe436c6e38e8b1ad641947788d4d0a4e357c7f4865b21b23412870cd411dd935ae6e38ef11a9a149c7458d5f145e2f5c8698edf13a2436c7f48d5f1fc2287450d90951d553bc66e38e8b1abe3bc48668dc71d163fa46b5906521c229f46af8c2715ae33ac8688ce1178205845bf8b8117a6371c7458d6b20ca43846af90d70cb634125e9d03718a2196c68290d91ac6))) (q (q (ReplayFast.packedGroup 6 0x33940868d530dc638fc6d58c61191a12bc6ae8c8a954335046a28aa11d7937166c08c3f9962374a645cd7d1be52f4e8788baf083634d2632ced11ba53f1e7e38d809f2b2c8467250d78fbe39fa537cbef156e3dca67fd0d914f6052c5d78e91116e35fc6898dcd0fae13e478c81471822421c6d08bbf1812305467f8fa91ee629448888a4b149a3b945378ec0a223052c7488a1b116e287477b50d9a19a28dc0a58baf1d2222dc6bf8d131fbe43c480f83cf1eaa286c6e684f91e3230447c98aa921b23a2c88890cd21b23a2c0a58baf1d2222dc6bf90f1203e0f3c6908f55028e3b6c77590d71f2a3b9c7a784af0dea33646f9891b17ba3bc27cacb41219a052c5d78e91116e35fc86c8e8b21ae3e546468a3721e2407c1e78d211a4e16dc6b88d0f1eaa37343d08f191ad637cc37a859111be3d3c66c8ca30816197471884631fb944468438da11766302460a8df322222cac7a78c8f0f1e02146328bd309ce3e6a5e9d0cd02962ebc74890f1203e0f3c7458df31eaa3d3c6328bd31a423d2445d805319b239ac45c82991916190461f8e43113632540a58baf1a2637345f188871d66350453a8b6914ae37da632cbd302962ebc74890f1203e0f3c6908d131e9222ec6e68e611a6a32543da888717c633646a08eb302920a645b48a5714ea37dc44d8c5f9a8e30fc24b8e4497a7052c5d78e9121e2407c1e78d211e9222ec64683c31cc21ed466c4f95a19a052c8788baf1eaa3a4480f83cf1a263c6417a81351e9e37cc8358d6aa1af2d040a58baf1d2243c480f83cf1a42349c2db8d7121ae32c46db8d80a1af2d040a58baf1d2243c480f83cf1a42349c2db8d71145e052c74888b71afe2aa46e68a1b1f26051c60890d714ea2f846e750d7946e435c5a08f9502962ebc6848a3714662f4c6a081db1a26359c3ca8b691d2222dc6bf8aa91b9a286c7c98b7f21e230445f08eb3150e374c339906918be337476786e4a1af2ee46db8d8097a7052c74888b71afe2aa46e68a1b1f26051c6088a8917c6373a7cacd091a1928ce62a8c5314cf2ee46968d80a1b32d046af90da946f052c74888b71afe28dc60d8a47029637343eb8c071d2222dc50d8147182243647b88a6714663bdc5eb814714663d242f08ee519ea3e5251bc14b14363a447a48855127a28747554a33946628dc77250d99822051c60390f70296286c7488f49116e28dc7ca81e31ded43de5f08bd71dc94446554814b175e344c78c906b0cba3b0266ec41b1f7d2e8e11f8c5d18aa0bd45a64b39a1e22ebc59c8d34a1e32ebc6898b7b17023622684cd0914362a04530814b1b9a3a4445b8c111f2628bc7598aa91afe30145408dcd0fae31bc6f64d0982963a4450e8a1b1e9234246e687d718de287a684ca471d55344e6848d129fbf2ddc5bc8d671a2534265a18b3f1a6941566d78dd29c1b1d1426c880316422f4475accd119dd3c365568fc5175e407a54aca8f152a137251acb0321672ab45578cba974f32344308add05323672577cb6702da32065928df69f3f1b8c00682ff189e2c947b68e3f16221e9c7b54e5f90fe0a4c72f500b95222a3c71850c1a1822cf459f900b174a3f5480f4f8b9a5634b466f8d76a0f30a6483c4dd78662032473f50af9b5638f42428c37215d361e6c38cec9fcb2fbc7f24b9594822e526edcc791932376a778caad1de142664018b1d2131424653c8c0b21212cee6178b3a9fdb2ab47f64c6998d232646eb4ddd94fe32646ee5109950e28b48844ff5950e155c7fa4c91982e067c6484b7d94f62df2834cc51163e41a25f2cbe51f153e765318f9c9f7328dc7dc4fa9946e3ea257ccaf91f3d2d865b08aef1901321e5498c869ea343045d38f509a6b430469a8f509b072e9c2e24f559a6a17125e7cf55179d406e394901a98bf141462f4b31964a2cc27fdcb6d1ff5424e58f9092970f28b45c3503383c640ca6baca7f1ae936be53e8daea12f105c7eb4e33951638ca7e1c5bf1f85382e5168e0a977b28b45de4bd196422f427f8caa11fe12efe53d8bbe9ad710d46b550398c9640e2847cb1d211d3a165158e84a0db1ca48365001950240025cccb691682197c5bf8b811f7e2e6454b8d9897331e540fc81a91cfe2e646d54fbf8f2a26242b48e7f19e636aa6cbcd971d0d407677a85c5203a2ea46568b3d1a6943fe1e78df2a18335a4866cb4121993f266118f5ea197156c81a4cdf9812061466f4de79da2365e57e8f58961710d45854fab94c63eaa6e3c2c51c6134de6048f72a06b26cc8504bcb97c62f2a6cdc4ad1c6132ce0bd8e229447289c5118eaea0f736343ca872920f53c3e5538f0ea03731745b3901a96072c0c659901d17522cf46cd9034a03f2c0c81a4a77960632cc2e2901d14ee2d7469a8baf033e407c60d8f97023a2da45d34bb1960629041558bb0a0532c0c3338bb120523d3a6a0cd411a6d3a467488d369da7371c7694f599b2e3d6268acde71a293a7e5818e9e9d432c0c7504b8996062e2277acb03196534ae6f38d2a9a5f379c6974d139a2634da612cc0515023dda887cd37175e443c6c44d7b9a6e344c8248d41165a2e926d8cc0d1b613f0e5438a2b0e163a144ff8e1c9aab2da473d4e3394560cd470e510796d2441a5e1caa11785297e60788d314bd3c3e60b82db06ea3e5a85dca79217540e6517903917ea426a62fcc5f16ca) (ReplayFast.packedGroup 6 0x3d6c6c08cb1143a44e46828cd90e72377431380830b863d045258dd320d2354c37190e71c7944ee63e83cf1a42349c2db8d711a5a44e2873cc8d21cd292e78b8a2f14363a448648e331dee292c78e513998da377a873cc7d079e34847138cd8a19b0dd462a8c5d18fa0f3c71e852f226a18846f98c1f1f49376e0848dda9b9337248664b419682439a6e1cb411b852f1e5a08bc6a1db2d0487650df9682437a868cb4121a1440e5a09102a1c72d04871506596824192816cb41205930865a08c209e4b2d047924f4f9e9e4332693cb411a4d3a6e5a08e9a9b332d046cc4ecf96823b3a5a4cb4116913a4e5a08e929a4b2d046924ec996823b226afcb411abd34165a08d04a26f31f41e7865f026a3572557cfdf07922a8c64f8e170106170c51783751f762fd478e50f3a1e6020c6e68f76a1e743346398baf1fbe0f2455190f11eaa344c6838e170bb205ec4ff885b1a8a3d3c8798909155d43ce2178b4118fa0f3c6908d270b6e35c46878db91ba63b445eb90f3223d2abe63e83cf1a4217c4557511b9a16446a89acb6d1f4144ce66a8d0b19f541665d790591a252be657c8ecca263192c891512f8e3a374a896c5e31a6944ae8788baf0e8a34d26c9cbaf1a26351460488871ee6364c70b5127968231f41e78d211a4e16dc6b88d2d224e448a894cb4118fa0f3c6908d270b6e301c5fe8fc79f8e2ee2512cbaf144a344a893cb4118fa0f3c6908d270b6e35c46858d2d19aa192c66c8d5ea24b2d0463e83cf1a42349c2db8d71196243446c08cd90c9634b2891ca6f180a3dda890c08b11f2305c730511f981629e47bb511d975e344c31585c91b113d5e8788baf11fa34d2552caa5183630145d78d131a8a12647ab4b0596822c1288dcd811962428a784cb4115fe2c047845119a1e22ebc0c38d34a22f096469a51159a6a444e2b48d889be30aac8234e539f4a1c2269ecb4115ae33ac8688d3c9b5b2a7c7114b0596022bfc7844b0796822c1c5828f08944b1ca4512510f99322ebc689808d221d3c9e3c48cfa9c0f29bc6124c7da1e231f2635cb3f16863d4263ecbaf1d22407a67ec8b7028e2ede7d38dce947b34b46c08cb1214532ee76890a29e6b327c5bc8b7716f6178c35a8d351b1a32a42808fef168231745bc8b7b16da119479a8f8c9fdf3fbc8664cab9682349a557cb4115462f1c7ad8a851a0e05ec6e18dd2955b1b145568aaf19562de45bf8cba95871b145d48ef519562de45bf8a349dcf35046c18cab1de928c655a8a27975e36246894d1196821f7c5b48b7b16f2236c2328f8d19e23cd46fb8b4b1a212fae7bc8acb18222fac4cf8301175e286c7a58d411546389442d8be121b92fae565847d182237b45f58a47145e2abc5e58a271f5e28747544beb97d62abc5d78a1b1a822a8c5238a1d148a3aac75485c31f7a389442d8f129e93287450d8aaf055608dc7544d099a823e4c6c14cb995aa428a550cb07160a34f27c9caab16f62d0c6564eb39f263aca537cc110296051c6e68baf0fae344c50d8a6f15423e4c6378cb916824334637814b175e344c5378ab51b122a845b68e9121e2407c1e78d211a4e16dc6b88d091eaa37343eb88b71e9228c464f8ee7210e2b0c7a78c5d08ca28dc3ef8fa1147a161c5db4a3198de052c5d78d1314de37343eb84f9146243347a48c6f14de052c8788baf1eaa37343eb8cfd1e9e31f45fc8c6b1682052c5d78d13156a36243948c5d16da2de48788a751c0e17048368f8f0b0e14bc54b8e7b1c7e2d447934e0794ea052c5d78d13156a36243948c5d1b9a1e846fb901b0b0e32347d08c8f200a291c8884c6b9ef211f4523911098fb29bc6378dcd0fae3df423e8a47222128c66d08c091efa11f45239110997335045448d45154632e47bc8beb08fa373c518911099fb2d040a58baf1a2629bc55a8d890e523d246378aa116da3a44878901f079e348469385b71ae234246e687d708ca28dc3ef906d180e161c7bd8bb794ea37da7a4cc6f02962ebc6898a6f1e9222ec6e687d709f232545e990871b4230247be8ac7182e390a645cb211a1928de5198c5d16da08fc2328db30a5e38f417a8bb91b6e3602550cc6f219a2d040a58baf1a1213e46898a6f1b9a1f5c66f8da11d2243c480f83cf1a42349c2db8d71148e44446f78a331a1e2a846a28d4117a63d5445b8ee71e9e327c55a8d8918ba36e40328a37219a052c5d78d1314de2ad46c48aa11a8a35045b390f11eaa22dc7488ee71e9e327c27c8dcd0fae337c6d08c5d0a5e11947d04a379c7a0bd476890bd19ff10bc6e950bd96ce2ee45178d81054a41146968db3190a2c8485e50d99a1e36e47688bb91ba633846c08b270ed62f046969071a0e23392550ca6f1b9a1f5c0848a7b18de3de26f2cd0f1b723b445dc8dd31b0237948514a6f82963a4445b8d7f14de2a8486c8dcd0fae052c74888b71afe29bc55d8c6f208d2a862fb911094df436453d814b175e3a4445b8d7f1a2637343eb8f49148e44444368a6f154231bc8668b41029633fc5e98baf1a26359c3ca8dcd0fae3a4445b8d7f21b229ec523911110da29bc6848a3721e2407c1e78d211a4e16dc6b88a331a1e36e47aa81471db629748238f711dce2fb47a78c8b219a052c8788baf1eaa22dc7488dcd0fae43648238ee712f23d3a645ced1177241946c090a31d16342c6968ced1642)) (q (ReplayFast.packedGroup 6 0x24fc67f91131a822a8c6a2914d1a9624fc5d78d13222635046a28e0f1546291c50e84bb14f6286c7488df10bb235d45228e231d6e28bc3768665153a197469c84dc9a973d3c8828d4b192a44b47ab8e1719b20f246af8fdf1fd20dd46528c051b6a258c5524d4b89762ebc68991131a8235146a58c6f208d352e25d8baf1a26444c6a08d45177e24fc8a68e0f19fe31f41e78d211a4e16dc6b88d0f21e23d5456a8cfb1972342c66a8ced1abe3a2c66c8d730236352c49f8baf222635048a68c7d079e348467d8d0b19aa357c66c8d270b6e35c46878cb91a2635147078e8b1ae6046c25d8bbf19da33fc0b0865f15bd352e7ee8b2f1f9e3d3c2df84af1ba6352c56f5105975e344c15d823f1b112e8e8788baf174634d256fd0f1175e13c47238d35018e3cec56f511399fe28945e98baf148e287453d8a6f1822344c50d8e9109f2444c5308c05220a04244368fdf1d5232945178aa91e26268c7ba5105a226301425d8a7b18de3dc267fcbaf097629ec68984f91b42421c6048c6f1ef5449e63e83cf1a42449a7e3cc7d079e348469385b718aa31247e35127a24e33648325113a22631f41e78d211a4e16dc6b88d0f148e287425d8a1b1d2233fc6f78cfb19723aac6858d2d21a633546768c45164233946af8cf719b20ba45e84cff99fe43c45d78f5518de44144bc8f4e99ff33fc8788baf1eaa31bc8828f4f13a212ec53d8c7d079e348469385b71ae2343c6dc8d1319763f745dc8feb10da3da48648d811abe3c848948cd91a5a42f42578f371b1204346d54cffa1e22ebc7aa8c6f220a3d3c63e83cf1a42349c2db8d711a1e36e44bc8ed119fd45462178dd2a20b2ebc5238a1d097629ec6898a1b1d2241ac6f88f7b1ef229145f7810922093c865d78d1309f236848438d36a22712ec6378a5c97470bd45d78d131746444c6d54fb596563ed4790514f9a5a37128a6ca7b175e344c39c811d1a8a36b26e8ca7920453df65d7852709f2344c5638fdf194a305455487b51c29448e54091229bf713e45d78d13158e3f7c6528c1515521ed44ef865d1c2a3af2563c7b5158e371c3844ac7975e43c47aa8ac7182e1ed43148aa7033e3e941958dfa958f3d3c5638f7d0f6a305c6e88abc9efb31f41e78d211a4e0fdc3a78da312f23faa563cc17175e1ed464e8d13210e30247218ac7154e067c7d284bb18de3df28a5c341164237da6ecc7390bbe2a8c3da8c17033e3e947cd8709127e388c6738a6b158a376478e51479b463faa7d5ca31154e3eac3da9146a2932cdc69fc6e506ce33dc1748d3e9f9b29fc7e64fab9fbe1ed47d587b51b8e1c227d5cdd1182e2af26e8c527145e1ed45538dd09a7f09645908c2d1bee3eac69f4dc7954e371a88dcc7d079e34845e3911a957b398455e8e2ca28f2ebc8788f550c523d3c1fb8fdf18fa0f3c690897917723604685874f178e337c6e384baa24f31fc63e83cf1a42349c5dc8feb1b02449c6d1514598c621447d04c4398fa0f3c6908d270b6e31346218fc6a1cf2ebc7ef8aa3079213e46898ddb1b42177c70b893f182e0dd47d24dc7982e44f60cf8fa4949728742938a4aa287305c557c3751f4943ce5518baf1fbe0f2427c8d131bb636842ef8e17127e305c1ba8fa49bb72ebc7ef8aa31bb643cc1e48c7d079e348469390f11eaa317455790cd2286327c88e823f1c2e34145e38da31b863d3c31380831d16342c7ad8feb0bb23d0489e8cd91b8e45028a1d0f31fbe2a8c6ed90cd155e450c8798fdf1546376c5578375225a31745518baf1fbe2ddc8788f5521ce314c6c88e3d095e371c7a78e8b0bb235d46af893f1fd628bc5eb8edea1cf31747ef8c7d079e348469385b71ae234b47ad8d81178e2ee45d78f5b19aa357c7458c7d079e348469385b71ae228f41e48aa321e23d5469a82d921ce323425785911e9e37cc2ec8d75201a3b6c49f51439b363a9a8a0cf5719f6428c4ab861b1e6e382464d8e5ca27f38e430d8cfa9c9b286c74880f31c9944f629389451c4d366e62e8f571b3638f46468fdf227a44fc7ef8aa318fa0f3c6908cd90e72149c6ee80831e82389a89fcd05163a33943728b0d226944f65518c7d079e348469e8cd90e72149c6ee80831e82389a6cdc6e318421b8c6a9852f1eae31746728b1707de3e82753caa318fa0f3c6908d270b6e35c46968f5b1b0233545178bb91abe2f5c66c87390a4e37747888ea6a19b31f41e78d21189e314c5e38f5a9c9b020477b4d9198a631f41e78d21175e43c437180070a5e354c6bc8f071e6e2c1c6c88d0b178e2c748478f6d1ed613dc69a4f378dc6354c8788baf1e7a34d26e3caa318fa0f3c8788baf1eaa323425785910d2a3d3c6f98ca30a0217646ba84ad01da3d2c6e350e798fa0f3c6908d270b6e35c451e8bd7189e34b46c08cb1145e44b45518e3d0dc634ec78e85c31a0e32140bd8e470b76374a896d0f1175e44b2557cfdf1546376c8798c7d079e34845578f571eb644ec5e34aafa1e62abc1ba8c5518ba3f7c5518ddb18fa0f3c69090e716da315462e865f1c7a1b8c69d8d530a5e3e845d790f11a6a0c6c63e83cf1a42349c2db8d711e6e26cc7b08b5b1c993cde51e81611e6d439e8738aa3175e3f7c63e83cf1a4243c47aa8cd51abe3a2c66c87391bba24fc7a582c5219a323417a8057026a3d3c6518df30a0203b46cd50e79a16) (ReplayFast.packedGroup 6 0x3d2c6a08aa30bb235d47118ab11536350a524cbaf1a2645348358cff143a286c7488df1148e3b8a699cf21144a2f4c5d78d13229a41ac6498cff18f2287450d8e9109f2323c32e87ef12fa32945588ee316ce3174699906d0212186c5248df105562e5424385870a5e04fc6468e3d1b56315464d8e09192e39ec5938e3a9e432ebc689914d20d633fc53d8c11143a286c74884f91b423c84604813f1dd23bbc5238ee310da0aac50c8be1145e38bc6f0865d0fde2ac45ca861b0d623e926f0d14d175e344c83584f91b4228747908c09055638bc5178be1143221b478d809d027e3bbc7748cff14f6304482f90050c361ac47d2caa7182e0dd47d28dcf1dbe18f45f38e090746123c6f08f7f1bd5417e5d78d131d22417a717cf1b013a1f5c79f8bd7011638d45ca8a590fde38ba82fcfdf20be2ac28a6ca4721e22ebc7aa8f4f19fe287463e8d1314363a44771914d193e421c6a28d41222625e450d8a1d19fe3a4477190d518fa0f3c6908d270b6e35c44368a2d02463f045198bd31a1e36e465d906517723a2c6c08d2d164233946a986e31ad638f437a904b198e37ca889c9792226412c8948def21a60c02889cbaf1a26421c6a28d4112f22f4c64f84f922262ebc68990871a8a35044bc8ab31b1237146f291289b8b33fc6e28b1718a63a2c6b587df1fcd2c5e868842f1ba5444e6528b6718ba444c6f29128a227444c58b8def1892314c6ca4b179c7a14bc1528db2a29b286c50e8cff1d223b8c43690f1175e3d547a78a7b18fa0f3c6908d270b6e35c468984f9229a2c5c6a08a2517a628bc898909121aa11ac7bc83011b76431c84a8c85146625e48259065217a3a2c6c48ca51fce2aa45fd5091a2622ebc8a68d411436287467f8e911dc621b453d8c1118fa25e48258c6f1ef244a48488dc522a2314c5908bd318fa0f3c6908baf1a2613e47458cd913323dd480d8aa91949454686891509bcb30448488dee9ad73b6476d8c7d079e2ebc68984f918c231746f98ca515a3004c5ee8ef09b8b31f41e78d211a4e16dc6b88d2d085e3712894cc7d079e348469385b71ae2343c6dc8ed122a1365653d8c1118fa0f3c6908d270b6e42445eb8f5b206633b2825c3cf1a42323425786f50fe633646a68df3194641945ec8827180e37bc42a904aa2632ebc8a68d411436287467f8e911dc629ec8988d9522520c045688bd3144a2ebc63e83cf1a42349c2db8d711a2613e41808f1b21a628cc8898ca5155235ac5fd8df30dea38f43718d5312f23792568d0d31d1625e48325129943a31bc8945113a2262b445678c7d079e348469385b71ae228cc5e98a2516ce43645d1852f054a36ca889cc7d079e348469385b71ae228f48898d929b2b21b453d8a2d049e11ac8638d951ef13f9e5e98a2521e22ebc71e86e319e239f44c48d34962f2a9c79083011e3613e45d78d131b4243c47aa8f4f229a350467f8e91162e3f9c51d8cff1dba2aac6578f4d1f06378c67f4f4d975e43c47aa8f4f229a3eac518886d06023d346dd813f1dd230245d78d4121e23d547a78cff1dae3b5453d8c11143634d45f18c1720f228bc1ba8dcf1f4a32545d98855212a43dc7d489730a422ed401f8e110e2e34e473984dc97672d9c62c8c7d079e348469385b71ae22ecc5d78d1314ae31f41e78d211642200c75a8cd920ca34fc66b4bb39a5a36044bc8bb8a0f343c45d78c171a6a2d9c6898a5718fa0f3c6908d270b6e35c469e8a3d1d1633645908259133237dc2c391451be628245ee90789fcf3f7c6b38ab11fce2ecc60a8f7d145e323c1808dbb211231f41e78d211d1633646f983c319fe26648958baf1a26295c8788d3506ea26247d282db1a3239f416c889b19e2351c2d08e471cee2b6c5cd8f28a11343440e790c7085e374a58bccff14363a445238ee29cfb39f458b8e7e9adb2f4468f8d6c9a332ebc6898a5718fa0f3c6908d270b6e35c451e8bd1160a0ba2657cc0914f629bc16d8f769d6b2c844cc84d91d6a37da83cced91db635f427e8c871d05452e5b38baf1a26295c8a58a4d96423442790c4f9175e344c6d08c0919fe29ec50d8e911e42337c7bd886d15623b8c5548c15149a3b82894ccff14363a44894514da29a170c78d8cff14363a4450e8c6f2253411c5238ee29b2731f41e78d211a4e16dc6b88d0f1b7232ea889cf57220a2e8c7848006a29b45345518a7b175e31f41e78d211a4e16dc6b88d1309f2444c51881090792364c70b8e251b42325424c817b18ba2b7c6968d81196210bc6e9511386ea33fc7488ab1229a383c53d9113175e344c7488ab11ace2a8c8788d3515363b846478435225213e45d78d13110e36842b491050932325463e83cf1a42325c83c8caf220a31f41e784af117236ac2978f3b1e6e3b1c65b88b31a7a34648448e76995f33646a68d3d1ae637cc40187ff112a029437a8f29042a39da83cd10518fa0f3c6908d270b6e35c451e8fe91abe3a2c66c8d731be612bc45c82d9112a40bc6579078a253073c7124f7597f62a92789ca6f180a12647c24bfb98fa0f3c5d78d1309f22fec6308c5d1be6329421a8ee095bf31f41e78d21154a3364868842f1ba52a966299105095e38f40038f371e11352e63e83cf1a42349c2db8d711a5a3604658842f1ba5444e5518cff18363e9267fca7b14de31f41e78d21175e43c47aa8d1309f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ac2b48d349fdb35cc43986f91a0e3fb43a7913c9dd734146af8cd51a1628bc86887cb032e32846e9817b149d33a67a7838f15623aec6748eeb12562a745ee8ef09fdb44148788baf1b2236aa7ccc4f9175e344c6528ef3183a10d4551811d12363e6470a8eeb0c1e2f747f64ef389f22ebc6898ca51b12292449f8a7f154643c47aa8a1b1de6327c1c78ab715761acc7a78da1169a327c63e83cf21e22ebc64a811d200e3d1467f874f22792d365a687391a0e1be40cf8fbb137612d469c8a2f09b92d36524893f14fe2a8c67f8b4d1a0e05ec7388a7f149224fc5518b4d1a0e21cc0bd8c7d079e401c0a38cff1a42447c85d8fc71cd63a2c66c8df31ae644b463088951c7a3cec459902e9ce339c46a590e718fa0f3c6908e8b19b237cc6308aa4a1cf1d3c6824ef389f22ebc6898ca51562292449f8e0f09f22ebc6898ca5154633fc8788f5514363bcc24c84f9175e344c4438da1219a31f41e7874f1a0a44f47458d1d18c237ca779cf4f0bb2197460d8a9d1d7633a477983bb1a7228bc26e4e6b9a0a43440cb8dd2969b31f41e790071492051c67f90f1175e1be469a8569169a3cec4598e6b1d1637cc6b98895205d39ae3a78d04969b33fc63e83cf1a4236ac8968e711a9a336488f90bb1be634146218c6116993d166d58d918ad234d2558ca49127e29fc5518e2318363b0c75f89ff1f7529265d790f11eaa29247a7874f156135ae60a8ee095632ac45248a7f154633fc63e83cf1a422ebc68984f9178e35ac6d088871b223d1427c8baf1a2635ac6d0888714fe2a8c7358bf921ce329460a8aae9cd733fc6828c7d079e34846c88cd909f22ebc6898d6b1b42221c88d8d271b4643c47aa8a491e9e29fc5518e6b223213646078c031fd6340c34087cf02fa3d846a987f9156939ae8738ca5182a2aba7a2cf5b181a439c6528c151dc210d476180831b9a3d0c7a2911f1c8639843208e6a9d8729fc55181cf1c452ad66138e549b2313e45d78d131ad636844438dc69ad733fc6828e8b18fa0f3c6908baf178e43c47aa8a491e9e344c8828d6b1b2233fc6828c7d079e348455a8ec3156a2ebc8788f5514923d3c8828cff18fa0f3c6908d051a4e368c53f90e71936336479b8c0b12f23faa6c8cd891b222ebc67f8c7d079e348488d8d051a4e368c55890f11eaa29247a786e31a7644f46cd8cff227a1b8c6a9911b18fa0f3c6908dc3178e29fc39c8dad0c4e170c5258dd31ba243347ad8f571b95366e66c84af225a3cdc6cd8a2f156229fc551911f17ae373476f808318f6388c6428adc9b3725e47f54d919b2243c45d78f5514923d3c88284af225a36ac2b48d349b2333646e890cd1eb63d5c71f85691a6944f66828c7d079e3484761c499023a3b0a55acddb175e33fc6828e8b1ad643c47aa8a491e9e441463e83cf1a42347464d8cd9095e44b471e4d1da20a31f41e78d21192a047468e8e3c9bb729fc67f8bf9219a12646ed4ab1a1e22ebc7aa8a491e9e33fc63e83cf1a42344c27c8c9f15622ad451885df1b42317489e8c9509320474866874f178e34147ad8cd9095e364471e513d89f22ebc6898ab10bbe36845188c9f227a31fc64d8d9b21de3a9a89ecab1146229fc87384f9175e344c2ef8da1193e43c47aa8a491e9e33fc63e83cf1a42354489e874f1d863412753d13b1d4d366e63f8a7f21ce2fe467f8d9a993731fc53f90e717f233fc63e83cf1a422f1c8778d9b1eb53b0e79b8cd8a27b39c45188a7f21ce2fe462e8cff174638f42578d9b1d4d35466058ee398fa0f3c6908d270e9e368c4bc8fea9563327c8788baf1eaa29247a78cff1a263a4427c8d6715622aec3598da11dc635448788baf1a6a15a476c8edb192a126454e913d219a31f41e78d5f1a7a341466a8fe91a162c7489c8ce51fd6354c5eb86e31fda401c6d54d5186ea354289ed0f1175e34d42b48c7d079e348466c84af1b561d3c79bcc7d079e348488d8bc71e6e3d6a738cc7d079e34847385007895e1bd48034ee39d222ac408e819f1aa129267488a490a020e3c5584a4994fe2a8c5d78d1309f2292432e8ca51dc604748738bef22793b8e53f85d914923a445d7865d1562286c50e897d1dc60f245518d750c4e186c7a589571d86326c16284f91a2632942568cff18fa0f3c6908f1701e638e4646808b13b6368462e90f31d22176432e8ab1154635d404285c317da1e3c78e50f3a1e6325424c90cd1cba350c6f98ca31ff644745e38dc31a0a342c7ad914119b1350e7458d4d1abe34f479b8fe89e2f29fc2ec8a1b143a3a44524897d1dc62a8c32e8ab11aea170c78b80851a86287450d8e91216e2c626a1ccff18fa0f3c6908d270b6e35c46878db91a86374c768865b1b85350e63e83cf1a42349c05c8da305d63faa524cc6f0bb22a8c7488a49156235d47a582c5143a286c70f861b148e3b8a524caa318363b82738d12d1eae39d666c8f5b1abe335252cca531c3e118c52c8e751ce1294e7108a531c61453671e8b911cb933fe5d78d131d2229ec67f914d20d629241808f1b1a8633fc50e8a1b1d222e5478d8d33175e344c8a6906b19fe3a44595914d055621b404e8d331e4228945e98baf1a2641ac51890050c36323470f8ec5190a3c845188a2517a6325c73e858707de41b2762cec5193636ac29783ef20d92cae5588c1b16552e565238ee29a87) (ReplayFast.packedGroup 6 0x16dc6b8911b14ce2ebc6898d8909f23684779910f17a22c141744ef39a7a31f41e78d2119b2312c8878b2521e22ebc7aa8d35131209640cf8dfb1e9e2da473d82e919ee3c0c7af81971de5299e51e82db1672450c0a34b3985b6303453c8f769de724246114fab9fbe3eac63e83cf1a423bcc16d914919b22ce45d790f11a6a3bcc16d8a6713a232545248d4116ce2de462c8cff18fa0f3c6908f551a262d0484e8baf21e234d453389d11de60b6c64a8a491a8233fc63e83cf1a423c245d78a491a8233dc526910f188529366318baf21e234d45bc8a491a8233fc63e83cf1a423d5488d8bc71b860b647ad90df149a374c56f8f4e9e133c245d78ef3192a29246a0910f18853c2688d8bc71eb62c8426c8c4ca13b31f41e78ef305b645247458df321e22ebc54e8d3514ce348469385b71ae242745d78a491a82443c5928ef3192a2d9c6258e0d1a7e2cdc5aa8e7b1e120ba284ecd2d1b0232c405c8dd3213a44e45dc4b41a2362f1c6e18f5b185a2c8426c880319de2d043728d3f14ae3d3c56f8dd31992050c7ce8ecaa13b2f7460782b921c728bc3a089d1143a286c74890951d4a38dc81bc6251ded34fe5b38c591a7d452667f8d5f1a0a40dc8a44c4d900633ba533cef305b632545d78fdf1f5629246a08b7919fe31f41e78d2121e23d5476d8a671e9e23e462691491d16336487190f1175e3d545248d411de631347ef8fab18fa0f3c69082db229233648878e8b14ce3d3c76d8c95188642146f950e3a2362f1c6e18d0b1eb642146c08b2119ca438c26c8df319ee1fe469a82d921be374c84e8c8d0d62022c65190ab177131365d78fdf21e23d545338f4f1db63bcc16d8c951f5629246a08c7d079e3484626910f18963d6c66a8d5f210a3a2c66c8c431be531365d78fdf21e23d545338f4f11f23b6c77982db192a3eac5248d4119fe31f41e78d2122362f1c6e18d051a163d6c7458cd9210a36046288df31772022c84e8dd30892313284eccff18fa0f3c6908bc71a16287450d8e91216e23c456f909d227d313626c8b2116ce2de45bb90f11ea633bc1b38cf71dfa0ba486f8e0305b2046c7b34f5395c239a2533cef305b633fc63e83cf1a42299c7a98c7d079e348469385b71ae2312c6268d2d1b022ee45eb91209ea72f1c6858f5b1b0231447a98bb894cf2ebc6898a491a82295c77982db192a3f7c7d58b6718fa0f3c690914919b226643a790709de72a9c7794c4398c62d9c0a4862115de33c47c64ef3a2863bca7a9cbd7224328bc1ba8ede9de72ebc7ef8cff18fa0f3c6908d2721e23d540a387091de63d3c8908f5318862f1c6d18feb188e314468190bb1eb53d4e5d78fdf0e1243c47aa8ef31e9e44844e881471f563d4c53c8c0d1eed310e63e83cf1a42349c2db8d711886312c62690bb14cd3d4e5d78a491a8233fc63e83cf1a42349c8a48cd91ea6443c6d18dc31fd62b7c1758dd29ea72ebc5248d41225633fc63e83cf1a42349c2db8d711a1e36e47a98cb11b863b446c0914b1a593d4e5d78a491a8244ac8a48e8b16ce33fc63e83cf1a423d4c5d78a491a8244ac5b38c5918fa0f3c6908d270b6e35c48788b25227a2ee46c98d811a5a339469f8d349ea72f1c8388d0b1ea52b7e67f8a2f18fa0f3c6908bc71a1629f44788f271c39376e5d78a491a8231f41e78f52a27b2ebc5248d41225631f41e78d211a4e16dc6b8914b1a5a44e27a9c44900de374c6b98f271779452e592903519ee0ba45e8511f99aa3fac6859138a243303c8905149975e29246a08b6718b233fc8788d5f1a7a3414592910f22913bce0a38baf149235045b38c5919fe344c8788a571de6357c69e8d05164a447c8a4814714f230347bb51499fd234d440182592291447e6af8cd519fe34146258c4d1eb6447c7f54ef38e12051c7ef8fab19fe31f41e78d211a4e3a2c66c8ef32296447c85d8c431b463d4c7f54ef3975e29246a08fdf1f5631f41e78d2119b226648958d1314ae2d9c779874f20e1452e61c8baf149235044cc912b1a26295c5b38cff18fa0f3c690914b17f22ebc6898a5716ce3f7c63e83cf1a42349c2db8d7115de312c62685871a5a45146c08df317720ae460c8abca2972f1c7ad914b0b0e11947d05071975e29246a08cff18fa0f3c690911b178e3d6c59090709de7051c53c8c0d1eed29265d78d1309f22a8c524893f1de63f7c89e8baf1de63f7c1e48a49127e051c53f8aa319fe31f41e78d2121e23d5462e8ddb15be377470b85d90e72327c7a78e6b19b23cd42578e3d1e6e447c7714f3799fe1d3c79b4e6ba1e22ebc7aa8ef31fbe2a8c524893f15be37742ec8f4f02f633fc735513d9b42221c7e64adf9de6376c62e8baf1fbe29244e88a7f19fe43c47aa8adf0a020e147a78a2f227a347468290d1032e374c6378e1c95bf047424c8c951de6376c62e8baf1fbe0f24524893f14fe2a8c8788f551c4a43f40bd8f4f227a34746af8adf1fd144f667f874f22793bce5518baf21e23d5468984f9194a3bcc21a8c1d19d21acc4438ab099d336846748a4913a229fc67f8eeb1f3231f41e78d2119b222e463e83cf1a423e6466c912d095e3a2c5d78d131b12292449f8a7f154633fc7f68c7d079e34847cc8cd9225a12bc8828baf1a2636248788ef1175e344c6c48895225a12bc88290f10dc63cec69d88b3204a34d44428e449de3)) (q (ReplayFast.packedGroup 6 0x37da838cfab19fe43345d78a491a8228945e99071175e344c0068b671b123eac67f90cd0dc6445481e8a491a8228945e98c7d079e348469385b71ae22c947b68b9f1bbe39f469682e919ee33947af879d1b2541c65b4907096cf3eac67f90cd175e29246a08a2517a62d9c57790709e632ebc5248d41164a3eac5b38a2517a633c47988e7b1a7b31745bb85c1066241b47b3852f16a238fa624cb9f1aa93e567d58cff219a2ebc5248d4117a631f41e78d2122362f1c7ca8f5aa14b2ebc52481491a8140f65d78a491a823eac5128bd319fe31f41e78d211a4e43c481e911b1b4642946248d3d175e29246a090a51aca3eac5128bd318922d9c6fb8cff207a2f5c63e83cf1a422f1c6858dc320763a2c8788f5521d633648858ddb13323d3a69ed0cd1fd2339469f8d34a14b33fc81e8bd7175e31f41e78d21178e342c6e18a491a822c9c6e9910b212a33ea624cbaf1a2636246b28baf149235047d58a2517a643c469a898916d239ea6b2ccff207a2f5c5178c7d079e34846938da31f56359462490cd1a060dd48524d659136348c1748cf719fe40f488d8bd7175e31f41e78d21178e342c6938da3149235047d58bd319ca44547f48c8d181635946d48cfaa07b2ebc5248d411f5628945e98d1316522c94627903d1f56313c5d78a491a822c945128bd321e200345018cf11a4634f45b38c5d1cf638fc5a88d349a7b3eac0068cf1175e29246a08b25144a2f4c8788d131b1234d44c48b691cf540f67b68aef1b122e745cf8b691cf60ba42c3889b207a348c71f8c3d15ea3b2a577cfab189e2ebc5248d41144a2f4c62e8aef175e43c469a8fab18ba29246a08b6716ee2c945128bd316a239ec6788f9e95df38fc371852f19e241b42e08aeea22b2ebc5248d411f5628945e98d1321e2445281dcbaf149235047d58a2517a633fc68990f11abe34148688cd5145e2f5c6278d0b20763eac67f8d05189e2ebc5248d41164a34f46af8a2517a6344c6058c0122923fa46818d8919ca23b4533503ba07632348858b391406348c88a4b399f56313c5d78a491a822c9451290f11eaa3db45888ca10e9e02e482a8f4ea0772f5c6b28c6f1c6d445671e8dab18ba4452533cd53001a3db27d5cbaf1492350467f90f11eaa344c27c8da11f5636246528aa9182a299c81d84791672388481d87410e122f8427c8baf1a2636847d58ca5182a2aa46098a1d2012303c5eb91470cba277c0458ebf1d7638ac7da8bf71c9a187c71a5147975e13e46898da11f56329481d832b20122f5c60789670e821c2450c8c1521e23d547a78375228e3a9482d87b503ca38b47148e6307423e0282dd03b175e29246a08a6709f2344c6d08fab194a0cac23c900920b643c47aa8f4f06ea2f5c6078ea521c62ce43a08be1182a304c6c48a1d18fa0f3c6908a1b1d2233648a78d1f086a35f44958b851e2a3df47d84e219abe3414592910f1fd235b46258ce5223e1d3c67b8f4f05d219744ef8e211d7a3214568514f98fa0f3c6908d270b6e35c426c85bb229d3a965d78a491a82299c27c8d131b423eac652903b065611e4804905b06ea2f5c59c89d1145e362450e8c7d079e348469385b71ae2286c74882b907ee347c66c84d90b763a946968d811962374c84a8a471ded451e5d78a491a82299c27c8d131b423eac652903b065611e4804905b06ea2f5c59c89d1145e362450e8c7d079e348469385b71ae2286c748914705720fdc68f8cd909b216ec7528d2d1b0232c46e98a7d212a40dc70e5147975e344c27c8da120764024607874117ae31bc71b4f7d98de38d452385211d59347e63e83cf1a4233648958baf1a26295c74590f11be60f0c69a898905b239f468f8e46a0b731f41e78d2121e22ebc7aa8c851c423d3c4cc8cd90f6a149c1fb8e269c4330545548a1d0cba277c0458ebb1c9a3882804c4f9175e344c6d08fab194a30545548a491a8231f41e78d2121e23d548048b3919fe31f41e78d2120b63d6c3a78bc6a0133d3c32e89df1d7a40247be814919b1402659c8a67175e344c27c8da11f5636245248d4119fe31f41e78d211a4e16dc6b890091b02342c6968bc7164235b48a3910f19ca354c67b800d05d23db45cf8e7ca0132ee4658903b13a2196c56f82eb1ba52b468788baf06ea34d470a8989192a39f259cd03b028e13e45d78d131672368282dcbaf1a2629246a084f91b423eac6c48cff21e2451c82d89891a69416e5d78a491a8235b45908d1314ae3a2c81d89d114ce28bc67f8c7d079e34846728cf705d21d3c73e8dc320b5451e63e83cf1a42349c6288c4b228d416e3b5905b1ba535b68788baf222d40ee53384f9175e344c6d08fab194a2aa45248d4118fa0f3c6908d270b6e35c48788f5520763d3c52b8d6d15a240245eb8a2f06ea3b7a804cbb91fd636046af8d2d18fa0f3c69090f1175e34d48a187b51c1a336276dcbd7145e149c76f4ad189f22ebc6898da11f56329455482db22853b6676c8edb15a135b627c8baf1a2636847d58ca5155235b416d91429adb2ebc27c8d131b4235b45ee90090f6a371a6b6ca2f1bc63b7c2939009975e344c5248d4121e23d5427c8da11f56329481d8f4f14ae299c67f8c7d079e34848048d350e9e2f1c6828f5b19b226646b6503b955240ea533c4f9175e344c6d08fab194a2aa45248d4119fe31f41e78d211a4e) (ReplayFast.packedGroup 6 0x37245e78dbf18aa2d9c2058b43079e34846938b7516de357c7458df3185228f45bc8b7f179e36fc62a8a27106a2dc45b78c29026a339c5b98d85193e025456f4a3d99ce28f40ed8c2d18d641446d18b2918423a626add08d21452dce5b78b730a5e32dc6ad831b1cb528f65a183cf1a42349c2db8d71147931b66368b7916fe2f3c6df8d9316ce2d0c1e78c9515923d6c66a8d5f1c9e3a2a636cb7916fe25e46e48bcf1b7e364c5a183cf1a42349c2db8d7118da289c385903b1aca3d6c6968cd51b02357c6588e8b215a1c746e991091bbe2f1a856cc8d16f22dfc4bc8dc9179e36fc62a8b6716860f3c5b78b731be642b461490bf02e540ee5bc8b7f12f23724293840b144e03647134e4f9be634c66148ce695932de45bf9039144d339e62a8b7116de2dcc09a8e5d217e14ba6b2cb7916fe40e451350bf996e356c18d8e5a979f2de45bf8c91144d364e4bc8dc91b2623446288b7916fe2d0c5b88b73179e32540ed8c6b217e3594673833915923a2c65190ad135a1fe44738d531a623d8c5738e4e9593357c86d4ce792f237245e78c9516f22dfc0ed8c6b209a289c41a8aa30816339c29389271f2e306c6528ca9159231bc71c4d6592f237246468d64979f25e46e48d9311a231445b3840b16f22dfc513892716860f3c5b88b6f1ebe354c3718e5d1c7e323402b8135193e2f3c6f98e8b1abe33546858d65023a31ac1928d0519f6118c1558e389acb149c2058b7916fe289c06c8e269b27102c5bc8b7f144e20d453a8b2118d62a8c826811d1c452d9e5bc8b7f1fe6289a56fd04118d541465bc8b7f144e20d45518a8920ce388c55f903183b2382a67ccb7916fe36fc8188cf8a13f23e44ef8e0aa16f2dec5c08e0b9952329289ac31b2269447e81e899f1b1a2e9466f8ca8a14b349c2db4e8f96ee2dfc6565077a07a20d483b4d1396d219cc6fb4fb999b2357a5fbc99f18222a8c5448ded1ef63abc0ec8fb31d6d369e6f78c07182243747598da717ee078c7dc4bc5978a344a859d0b31a2528d651a8d129ad335a480e844f152935a65bf86671ad213e47478d4e99f333e46895087a10e344a821d0431a2542fe85f8d129b7f36fc6894a5794ae344a5e6cbcd1a2541ae8358d12a0ff41fc689504da09a344a824d0491a2535be6b78d12994b32946894d679ace344a7e9cfd31a2536866d08d129cdb2a9c7364f8d98ba2db42328f8c9db330245438f7aa00b186c80287ef1c713b961fb8e60a0c330548304fe595ea3b2a736c5d91ae943066bb8d0f15a944be50e8c7d1d462f5c8978d15202a2bf47ac512f95aa44bc7ee4fd59a263f548608ba91de9425681e870b1b023284658909517713a5e6168b1d1d2d43fe8148e6d21fd3e8e6898a2f17c2286c4cf84f9194a2aa486e4f6fa07a28bc1ba90e09a271b146894a19945e28647b7895b06ea3b7a880cc0b17ae2f8450e8a19182229bc6f78a8122023dbc4ad8fa31fca3b92872ca2d21c9312651688f11c393e5627e8ca2970733dc81a513794ba33b2528ca511ef53aa67d78ea89ecb315409a8e3c94a329447b94aef8e521e545c451159b822f02798cb111ed9408e6728d01163e425684a8dd2a0e30fbc89a5075950623c483a50cd9b0232c48514d89945a1e248724cff8ad20aec6d54ae998ae2bcc5b490fb199137be81e899f1bdd2d1e685903d029635c45a34aed95da2ba47654b4396862cfc524cac31a692f165ee8bc49f5731f464890c115862ea46898fd51de92e8e6c0842f187d3ce62f18ac31a2634d45bd8b81146942ee6b8903d0296342c69690bb19d9297681e899f14b92ff65fe81e31e7140f681e8ba30a5e3eac5d78a491a82344c67f8d8907de41b267fccff207a34148668cf120e229e45d78a491a823eac5128bd318fa0f3c6909023175e29246a090f1131234d2811ce7d0292408c66c503d975e344c81e8d8921e22ebc7d58a491a822c948668cf1144a2f4c69a898916d239ea81ecfab189e40f479890cca07b2ebc5248d41164a43346788fab144a2f4c5b48df6a19b2ebc5248d411f5628945e98d13001a1b8c86686e320e240f47d58cff18fa0f3c6908d27190a4454371800d175e29246a08fab144a2f4c6898b29164a313c7b68aef1b122e7c5ce8e3f16d2059c61e8f651cf544566d18d051fd63a2c62a9115191a44dc32f813519b237cc3258b82a19b2e8c5948b25189e3db45778d89173e2e7473e8e3f16d20ba461e8af51e152e8e838903d175e29246a08fab144a2f4c67f8c7d079e348469390f11eaa368c6828feb1d1631545d191151e9e323489b865f026a33646f9864b08162e0e6f18b82a0e340f467f8c7d079e348469385b71ae2343c6dc9071219a370c32d8ed0a19b3eac67f8baf149235045128c7d079e348487890cd15de2f1c7ca8f5b1a7e34d2866cfab19fe43345d78a491a8228945e98d131b12312427c8baf1a26329481e8fab1492350467f8c7d079e348469390f11eaa3b6464684f9175e344c65290a5207a29246a08a1d18fa0f3c69090f11eaa286c748911f1abe3a2c66c87df0ce60cc47a78dd31ae619745168a7d1c16274485b909f0546291c8284ed99b4634147f58e8b05ea04d47a78df31db2274456f86731ba5312688a86e3000e354c6788d791f2a2c946248f6ca0e32ebc5248d411f5628945e990711aa633c47ca8b2516d2))) (q (q (ReplayFast.packedGroup 6 0x349c2db8d711a1e2d1c7ee8b7916fe289c4cf8b451b4631bc50f4adb96f22dfc5138bd7145e0dd47514b75968e36045dc8bd716f22dfc5138a2f06ea3a8a601cb7916fe289c4cf8c6f1ee12d168268b4716860f3c6908d270b6e35c46878db91da202e46e9504d968e2d0c1e78d211a4e16dc6b8904d177236046db8b43079e348469385b71ae2343c5a3904d1fba28ac5bc8b7f144e1c2c6378b44a09b2de45bf8a2706ea3a125feca8717f92b4e5ee8a2b15a52d1e5bc8b7f144e1c2c5a38d811962428c8268dbf18aa300c5ba88d10e3a2b6c7f48dd318ea2d1c6c08cb121462dd438e8dd3180623447f48a8316ce05846a68b7916fe41346df8a2702962d0c1e78bff1eee3254698910c98eb340c63a8d8f03522dc417a8dc920ea33ea5bacc2716f22dfc8268dbf16ea0bd46e48c0319aa31545a38d811962428c8188c6b144e1c2c62b8cfb05d631047ad8c2d1642076c83e8d531ff1310683a8dd296eb300c5bc8b7f209a36fc62a8b471b0232c48518a270e162dd45b78b71000e345c72a84d11942315c17589791882374c6e48c2d20ea3fa25b8cb7916fe41346df8c55206231ac5b88b6f1cba02546c24c0396f22dfc8268dbf18aa2d1c6c08cb1214640c46358b6716860f3c6908b7116de357c66c865f02c20e4c72e86e3000e34ec68b8c271caa2b940a48e46a09b2d1c6c08cb1209a300c16d8f5b193a2d0c1e78d2116f22dfc513899f18de44e41758bc71ba633e476c504d96ce2d0c1e78d21209a33645a38d811962428c468903118d62c846288c03192a3d7c6a9913919ee0ba41788c9d16fe2de45e889791cf141365a38d811962428c468903118d62c846288c03192a3d7c89c83671b1e31cc64e8b7916fe289c4cf8d5f209a341467c8bbf21b5300e5a3913918062d1c6c08cb121463b34468903118d62c8484f8b6716860f3c6908e8b19b2156c8658cf708763582601cc03168e3e545768d049f2b2d1c6c08cb121463b34468903118d62c8484f8c8d16ce2d0c1e78d2121b6357c7458cd90ab6432c0a48cf708763e526b0cc8d079e05247cad0171c8e37cc3d98f949d9b3b34601cc09180630346b04ecd9d9a2d1c89c4ecd968e2d0c1e78d211a4e3b345bc8b7f1e1e289a766cfe91b462bb45a183cf1a42349c2db8d711a192bb664e8cf916f22dfc513899f14f6294467d509f96f22dfc513836912f2372484f8c1715da39846018c0d1ac32d1c5b38b43079e34846b08b471b0232c4851903118d62d0c1e78d211a4e3b345908ccf1a0644e46d14ecd968e2d0c1e78d211a4e3fa489c8da29ac3336489c8d04a09b2d1c6c08cb12146340c7f4817d18e92bb664e8b7916fe289c1b48c0919f23982818cb7916fe40c46df8b7916fe289c1ba8ff699672a2c5518cb2a06340c45bc8b7f12f237248268aeca06340c44bc8dc8a0632de45bf904d20622d0c1e78d211a4e16dc6b88a27106a2a8c2ec8e2314ea29fc6b08d0ca0632d9c5bc8b7f144e0a245a183cf110e36fc8188c8d0cbe04d417a8d4d1b9240346f9503196f22dfc4438dbf2062315424c8c95168e36046588b43079e3484513899f0e162dd45b88b6f1cba14bc57e8ca118ae309c4bc82eb1d9a31bc89c8dc91ba630b43568a2b1eb6384c5e38a5b199540c624c8b4716860f3c6908a7514fe2a246b08f5b22722f1a6b0cb6716860f3c6908d6119b2357c86d4b4796860f3c6908d270b6e35c45a38db695db2a145518b7916fe289c41a85d90932388a5a3cd0b168e2de45bf8b6716860f3c6908cd51abe336469385b715da33b48188d611b7e382c5a183cf1a42349c2db8aed19da2d9c66a8d5f19b240c46b08b13178e2ca45bc8b7f1b7e26cc6288c2d167e05242ad8b691ebe452c372836719ee270c7ce8ecb1dfa10ec1748dc9136e380c7b38e6c968f2d0c1e78d211a16349c2db8d711a5a2d1c32d90f916860f3c6908bc716f22dfc6388a2702964002705cc6b1c1641827b3ce0502363d9a830cb7916fe289c41a8a7f1546221c60b8fb713fe388a589cb7916fe289c4cf8cf9177d40c65a183cf1a422de45bf8a27133e2c745908bc718d640c45df4aed96ce2d0c1e78d2119aa357c66c8c51185a2dd45b88b6f15da197c4338d611cba2c4c0038c2718812bb65b38b43079e348466a8d5f19b226cc6288b7916fe36fc5768b7916fe36fc5a183cf1a42289c41a899f163a2c845e38c6b19f2337c6548ca520c2221c7614aed999e25e46e48e6d985a2d0c1e78d2116f22dfc513899f16ea2dbc7e28ca51952337c5e38b291cda156c5b48f5f0dca3b345768af71d9139b65bc8b7f144e20d47368c6a999f31440be90f5199e31d26b0c9b318a22dc45b7865f10ce39746b08f5ea1f329e45bc8b7f144e052c87c8c4714f22d9c5a183cf1a4233546af8cd916e22dbc32f8db5188e1b8c0038f0118ea30826dacd851cba327c04a8c9518d636d48248bc6a1f336fc60682db1f0941265b88b6f1cba361404a8c6b154641226daca7916f22dfc5138835133e052c6028f731b6a258c5538e16a0932de45bf8a27106a2dc45b78c9d1b0a397464f8691209232546e490f918d531d65ba8b710d0231d2818cb7f16f220248184e0b96fe2de42ef86b31c15427e5bf8b79213d2d9e5a183cf16fe2de45b38bcf1b7e31b46ad8d5f18523a2c64a8e4e985331b45bc8b7f12f2) (ReplayFast.packedGroup 6 0x189c5db893e9bf7067c6fd4a9998fa0f3c6908d270b6e35c481e90f1175e3d5427c8b6915320ba482f8c8b14ae3d3c5378a251b4241cc8878bdb158e380c5c98d66a21f443c63e83cf1a42349c2db8d71207a36da887d07314de443c51290f1175e3d5452b8f4f18fa0f3c6908d270b6e35c481e905f19162a644bf82e916d236048668cb1184a357c6d18cd92256380c6868b93185a13646b38a27166a3c9c6e98af31ea631bc67790dd14ca3e22612d03d21b53c9e7938a8721b941ce27c8a6f144a36848878c9f21e22ebc7aa8a571e9e31f41e78d21029219cc839814914de28948788baf1eaa295c7a78c7d079e34846af8cd90a4e37ea839d08d19aa374c6858f2717c241cc5378a2521e22ebc7aa8a571e9e149c6fd507399b234146088c09150e41cc7bd4a6fa09a43c45d78f5514ae3d3c63e83cf1a42349c2db8d71207a417c6458a9905d22da45378c2521e22ebc7aa8a571e9e417c63e83cf1a4235b45ed8e74984b37dc73d85c11b6e340468690cd19aa357c66c85271bf63fe454b86e51d3641b44c48a2694af31f41e78d211a4e16dc6b8903d20be322c54c82e916d2295c3ef8df71ada343282fca99087631f41e78d211a4e16dc6b8903d21e22ebc7aa8c7320be3d3c52b87df1b6e34046c090cd19aa32c46af8e8b184a31f41e78d211a4e40f48788baf1eaa417c7a787df1a02335452b8a9905d22da43258e071b462c946fb8e81169634d2612ccd9225629bc5938b251ba62f1c61290cf17ba2ee480b8df2a0bf417c54c82e9207a2da463e83cf1a42349c2db8d711b6e34046c08cd51962357c5e98c7d079e348469385b71ae240f46db8d811962340453a8b27164a374c5e384db21612f4e5378cd90a4e37ec5e98df70ce632f46e94bdb97a6067c6fd4cbd95063c9c8584a6f95320ba45b4912b029237da858d0b11891417e63e83cf1a4240f427c8a25221e368416d8d011c0e2f1a54ccc7d079e348469385b71ae240f454c8db7219941ce25d907321ba417a839c4bb027e40f450d9072953331f41e78d211a4e16dc6b8903d153229bc63e83cf1a42349c2db8d71207a32f46458cf71a1a35b46288ce494df2ee46db8d80997b2a6465e8a6f17da2f6c89382eb0cb631cc63e83cf1a42449463e83cf1a4240f454190b12246336432590c922223dda891d03d216243c45d78f551a0a44244bc8f4ea24b374c6e191252245449e6398c7d079e348469385b71ae2343c6dc8bb91da23f746c08d0b224e43c45d78f5501721d3c6208f4ea24f2f1c540912694df2a6465e8c7d079e348469385b71ae240f4537865b177236dc6c04a6f94de28bc63e83cf1a42349c81e8d051b46370c66c8feb0a4e192c76f814705d6374c5418f771f0e2ffc50c4a9997ae2a646398c2506ea28bc65e8bd71532302c5ea85e118fa0f3c69090f1175e3d5450e8a1b1d2231bc71b8a4701721d3c7558f4f128a310466c90d0953333dc65e8bd7145e0dd478e8c7d079e348469385b71ae240f46458a99197a31f41e78d21207a3c4481e90cf18fa0f3c6908d270b6e35c46458cf717ae28bc1ba8bd5117617848788baf1eaa421c5e98ff91a5a36046588dd3085e31bc8018f4ea10f301c27c8da1210e305c3da8ee49e2333646af90da95332a646868c4b1ada339254ccc7d079e348469385b71ae240f46458375154e13e46828bc719b23d6c6b68ff91b42305c3da8f9a984b31f41e78d211a4e16dc6b8903d1a0234345378bc6997b40f463e83cf1a42349c2db8d71197a32c46db8d8094df28bc5f0903d143630445378a81184a2a641ba8f10997b32f4861906b17322f5c81e8b6918fa0f3c6908d270b6e35c46e98af3164e16ec5878db721b602e46508c571b4641748808a8120652e6681e8c7d079e348469385b71ae22ee46db8d80a0d7430c81e8c7d079e348469385b71ae20bac6e98cb11b6e3602861d03d029244ac63e83cf1a42349c2db8d7121e22ebc7aa84f9218636dc6808d81178e30448678a87177225e47a78f2720d643746b38fdf17323e8c76c8da09e233d1c75950b5a07a153c4ff8a2f17c2286c0a390b519f9430e8958cf7164a43145928b291af240f45b48c7d079e348469385b71ae234346db90c3186a2bd478550c39b022c94887903d1eda44e45888bb92186328282ecc7d079e348469385b71ae240f46868c2d1e1536ee5458aa311e21e245178be1207a286c7488a4f0d421bfc4e880651b763e9c82e8f111bc63cfc7a182c51b9e388c5f88be9110e047476f878f14b1310681e8c412162374a758c2ab21bb287450d8e9120d643744a0854f148e3ac477b861b08fa387c85c8f78a1bb41ac6088a2f17c240f450d90dd1ef211f45238fbc9d6304fc0828e1f159a3de27deca2f17c240f450e8a1b1d223bdc7558fbd1d6137ee27c8dfb1b412d1e81e870b20ae3a147ee4c0f981e022c0798e34a09b41345a38b43079e348469385b71ae2343c6dc8b751a162b6c7688dd318ea2d1c5a183cf1a42349c2db8d711a1e36e456d8ed116ea36dc6858cd51abe3a2c5bc8b7f144e3fcc6f98b451a5a32ec6158fdd10da29ec601904d1ba624ec5a183cf1a42349c2db8b6f0532397c6a98c6f085e44dc81e870b188a05f487a8d9f163e423c53a8dd3178e11ac09190e51fdd300e66c904f17da300a63ac0b9178d2d165a183cf1a42)) (q (ReplayFast.packedGroup 6 0x36445104af9a09a314c6168b3d1c7e15a43d38b8918b22be257bcaf716023b22803cad719d63b2261fcc7d06ea28bc5538a1b05ea2f8c7f08d5f203e3fac61f83cf20a62f5c0cb90071a0a307c53d8da7226536466ce8bdd1b2130fe63e908d1fd63a146e94a2198fa3b847458cd9144237546f9901f079d36468788d211b3a0f3c60f8ef5151e35f2513cc7d1b022ee45eb8ea2a2870da463e5105906a31f25d7c92718f943c61448c7c9dc3113c63e4da181b231f27aec99f18f92a6633a8c7c9eaf052c63e4fa7843a31f281ec70b18fb31f481e83cf1a423e9c7ab8a9909f23d746d08ee118fa0f3c6908d270b6e35c481e90f1175e12bc8828d531a6a3cf46db90cc9eaf33646af90daa20b13e47ae8da1153244147708f5721e22ebc37191431b5636445134a99a1e22ebc7aa8f4f1532350463e83cf1a4240f427c8c3f158e32947ef8e151b763ac488d8bc71a012b1e61f8ac718263c7c760511b9dc231f41e78d211a4e16dc6b8903d223636dc881511b98fa0f3c6908d270b6e35c481e8db7219930fe61f8baf153235045448ee118fa0f3c6908bc72236342c7dc4e1598fa0f3c6908d270b6e35c481e8db719f53b865d78a991a822a8c8788f551dc22a1424c8e15175e2a646a08ee109322a145308aa3207a286c27c8a2f158a33f47ef8abf175e2a646a08499150a3f5c7898d509faf3f5c6e690b50106419a67ecca5182633f47bb8f8717da2ffc50c4ac5975e2a646a08ee109322b145f98be91f363c647eb4f9b975e2a646a08499150a2a8c2e18e2313fe3e6a562cbaf153235047708499150a2a8c78f85c31c4627fc5178baf153235047708499150a2a8c5d54e159e9e17645638e230106170c6e68e1517d23f5a70acbaf153235045428f1e9e272ebc54c8d41150a3c4a770cc7d079e348469385b71ae240f46864ec1975e2a646a08aa30cba306c760514389f23d746d091051f193d765d78a991a8231f41e78d211a4e16dc6b8903d1eba2a146868f5d18fa0f3c6908d270b6e35c481e91431b6e3ee28a1cc7d079e348469385b71ae240f46db90cc9ebb2ebc54c8d41110e2a8c7ae9143127d3d767ae8f1f17d22fcc7708e15175e2a646a088871546388c70b89ff158a394c7214f5d9c2a2ebc54c8d41110e2a8c2e18e2313fe3d72770c4f91fbe32947708c1518263c7a60acee109f23f7c6528c151c2a2ebc54c8d41110e2a8c2e18ec1039e388a78fca2f17c22ebc54c8d41154640f450d8fb31e3d3b867708db118fa0f3c6908d270b6e35c481e8db71f713b8663e83cf1a42349c2db8d71207a36dc8664fb9975e2a646a08a89151631f41e78d211a4e40f48818da321b5440e8268d811962374c7d38c7d079e348481e90f121b6440c7dc4db189f23f7c6528db118fa0f3c6908d270b6e35c481e8d0c9b63305470a8baf153235046d88baf153235045428a6118262a8c81e8a1b116e3b840a34e15975e2a646a084f91c293e9e5d78a991a8213e47d38e911b4238562ef86b31c293a4663e83cf1a42349c2db8d71207a36dc64e8fa7158e2ebc54c8d410e720474551903d143a286c7488be1145e149c5d18a8b1e812e8e8788baf1eaa3e9c5638ba31e9d3d067a080651d66338c5468eac9e833d047a18f471c4e38645ee8bd70f7239ba563cbaf1532350427c8501071e38567ef8ca49f4f2ebc54c8d411f4e2a1427c8e15158e3684518903d14ea37ec63e83cf1a42349c2db8d711d7a35fc6db90cc9aff3d5c62e8ff920e21b9275ed03d18fa0f3c6908d270b6e35c46864e159f4e13e47ef8ca5175e2a646a08a8b023a2a8c63e83cf1a42349c2db8d71207a43c47aa819f1836385475e865d1e9e36dc5d14c3f975e2a646a08a8b18fa0f3c6908d270b6e35c481e8db71b0202e461f4fa7975e2a646a08739023a2a8c81e8a1b1d22388c313893f1f4e35fc5d78a991a822a8c08e87391c4624fc76d84f9158e36845d78a991a822a8c08e87391c46425c81e8a3118fa0f3c6908d270b6e35c48788f55146e13e45638da1175e2a646a08aa3023a1ce47118f1d18fa0f3c6908d270b6e35c47a58f571a5a360489c8bb89e9713e45638da1175e2a646a08aa3023a1ce47118f1d189e28c45b68f4b058a286c3138dfb143a3a446379063148e3bda51bcf4f146e3d5c6864d7f9afe304c6e7506398ba186c8028e1f191a323c8314dcf975e2a646a08aa317c228bc6e74ee19ffe3b826fdcbaf1532350439c811d154643c47aa8a1d14363a4427c8c9f1bf63d3c8828da11bb23f7c652905915123024711893f0b863d2c6b58f1b0bee2944755505998fa0f3c8788baf1eaa37ec7a790591a422f1c81e8d009bf7327c5d78a991a821ce408e8aa318fa0f3c69084f91bf628c45638c5916da368488e8f1d2082388c6598a6514d229d45448bb71b86446c6168f571ba63fe45798f889bf7327c27c8fdf194a37ec88e865d175e2a646a08aa320be24fc60d8ee0a0bf2ebc54c8d410e7204745518c7d079e3484693903d1c462a246d190da9e3b2ebc54c8d4118fa0f3c690903d1e3a2a245e38d009e3b286c81e86271f4e24fc5d78a991a822a8c63e83cf1a422f845178dcf18222f1c6805097810637342e18baf153235045178527212e2fb478e4bb7975e2a646a08739023a2a8c63e83cf1a4240f450d8f5b178e2f845178a891c46) (ReplayFast.packedGroup 6 0x31f2653cca718f93a167428c7ca0af40f482b4bbda07a2ef250fcf5d143d2e8681e8ba096c73e9c67a4fd1a09a3f42827d04f18f9414e8298c7c9aeb44146ba4b2da09a2cb2660cf5d1981411e7ae9046a08b40f48224fc59f8a31f26f4d04d1bd1387681e8e1c947f2ebc51f4fcf9eba3f3a531ca6316c605041468cdaa0033d5c8004cada09a32b2751cea318f93fce7f98c7c9f2f3e5c63e4ff59fea31f27f8cff118f937ce6f98e8a9bdb3d746f64e9fa09a3a7a750d04d1d412e268268b889d37413474d4d99a09a3662767d04d1d9d2d268268b489ae735cc7454d5f99b2357a6c6d04d1b193f6e7708fda9b533e9c6d44eb99d7231f25d2d04d174936be81e8dae949f40f45274ddda20a37726eacee11ba932268788c8895832ebc5604e83a1e23a0a7c2cf571f093dee7ae8f7a9ef33d747bc4f779eae3dda730d1431cc13dce7ae8f729ee33d747b84e419dc2137254cca991c8135f68788d7c9c732ebc71c4e379f4e38da71acfa71c6938c65d78e309bfb43c46fe4e25a20a3892711d1051c45387e5d78e1e9b4340f470e4e1b9b42386a70bd1051c2d37e68788d271a4a36746fc8bdd06be407455d8c88965f3d7488b8b2e9a0b2e2c8514ad786ea28bc54a4b65a09a2d745b28ece9a0f34845d683cf0ace40a252acf9d14a9404663e8d5f1e9e40a46b783cf19224042573c4d915cd2afe8828e23157e341a7f5d0f117de2fb46be4d89a07a3622745ce8b1abf357c8468feb1ba62b5c682865b1b1d2b5e7ae8ad719d6357c8468ce1178231bc6848a5d1a063fac6e98a7d22663dc46028fe902fa363c616897915de23c40bd8f4f1b062c847f286e519ad3fae7f58d5f17753fae05c8d0497772eec60382eb1fd52eee7ae8d0914f631bc8998f70a22f41347e887991a81330e00b8cc3185a35045b49117177643ea577d03d15fa34246af8a2f218e328466a8d0a9b1f31f46848d5f1fd6329c66a8d0a9a13357c86d4ffd98fa30445448ffc9f67413485b8fb31ea9360e6c18b81209a35046848ca91b1944ce43691329fa73d747b88f79181235bc7a7833d0aae3f4a7f0cf4f1adf41345d28d6f209a2e945598fe11b7d35be6b78b7b1ea92e2e5208ad49d134134809901f164209647449013203e32745c58d8f21be374c82682592026407c5908aef209a327456a82591006404c80f8b2118e628bc7868375225e40747478cef1a7e420c860911f1a5d2bbe7ea907b1ff21b946a98cf715dd2e2e814904d1bd209644018b2118e628bc1ba912f19de33dc17491069d133f5483d8ff90dca354c67b8aef85d234fc74f898915dd437e878904d1faa349c12c88031642404c1198cef19ee42147d58d9d1a4a0b6486f4d8fa09a3d7412c88032026407c5908cfb1a1633542db8d711a1e2b546e9823319de0d9c67b8d8f1d12327c83d90831716368c5c98b9717222e345df8e9d19da2b946228e649d13200c12c8b210b6e35c46878ad51ba608cc6778d530dc60d9c6c79013203e33ec6858cd50172368c7448b8d18a641347ae8a7b1ae2343c67d8d0b18de10bc52e902919da3f443d38f791f9e36ac71f8c771fba00b46188e669d13200c12c8b210b6e35c46878ad51ba608cc6778cf705d2404c80f8b8b131219cc73e4ae799de2b9c7024b8ba09a33ec6858cd50b6e368c6b8911f171b36dc67d501396f62e0451a4d69a09a31f45538c9f146a2e0415d8ee7205217646b48c1b20252e3e4788a2b171e0dd45538a94971f31f464f8fc5144e23c477a901d20562dec5c78b8d17163a246a78a83151632a45f2816d14be35dc5d390f1175e42144788789200a186c56c8c8d0d6235746938d251a4236740b081490532334c694887f0f6640fa6aecda31aba3fa25d3cdb719f5297e878904d175e3a245418a8717162e3c5bb8b7b193e23c40b687291aee3f54687908514be3f747f18feb17721e2480f8da31b0236346938d2d19523674802861b15b230ac69281490532397c2ad8d3b174d2f965f28d831de9297e7d38bd714bd3a261ba8c7d1d12291c4788a2b143a286c7518bf1154e2f2c54a8ea89d1340f44788a2b149d30fe7fb8c7c944f3d7426d8ed897cb41347708a2f1dce0dd47ed4d5d95ea315c74c8a21164235746c14e9998a223446168c2715fe315c3fc8e991caa1a045f24a21985a3cca6aeca2f1d6d3f865c08f549d6f40f4545817b149d3f9662b8f9d16d23f927d9cd8d1d5f3a3c6544aefa09a2da45778e7a97e731f455385d9152a2f8c7db8bf3183631f488285d91d5e388c7d985011d6d3b265808aff1d912a567708a94958f2b1c59e8f55191a1bd417a8fe118fa0bd437a8c8d167a3d546ae8b1f163a2c846a08a211abe34148468feb1f86374a6aec2f50dea24346468b3d1eaa1b8c6ae8ff9145e0dd467b82e9220e289c6a08a211abe30fc7448db69abb1bd44868c8d167a35746298c2d05ea1bd44868c8d167a401c57b8f9d15f230ec5108d4116d2441c76582e915e633dc7818fc89abb161c8838d4114422b5c6758d5f178242346704fe198fa2cf47f08e8b06ea35746c88cd9207234547f1901f079e3fcc6f94ac7a09a1b8c67f8b3d158e08fc74f4ac7a09a1b8c67f8b3d1f1a3a7a776cc7d153e1b647764da798ba08fc71e4d5d98fa0dd48298d9119b13f8663e8fe11abe407c7f583cf1aba28bc8704a2186ea)))) (q (q (q (ReplayFast.packedGroup 6 0x23444bc8f4f15fa32841758dd3168e1e246808bc7150e3d746c48ba1170e33b46338a5b1abe35cc340817d1ef2046c88b8e9516423f92822cd81208a2fdc6938d811962329c2179044994f374c6538fc31b46436a5fbc97917712d1e51788f1168e33ea822d04517ed3fd63c48a871fea36247d98a5b067a3de2822d10115fa32845178d270b6e3604658904522022bf457a8c571942349c2db8d81219a0bac5dc8bd720a6357c7008c4518a635bc607852119da340c68090571b4541166e9878911e241146808bc71f863fd45dc8c27219e3ecc646833d200938062608b1f046630b47008ae315c23d8c372836719ee3e747d6843b1d962dac3448d8b1b3138062608b1f046630b47009093141a071459d88031f5a2d225fbd10117ee2f1c57e8af12192357c68090cd1b0232c46e98a2b194242546628b211d6e360a662cc51145630b46628fe51b0605ec6379044998b1b946cf8feea1932bc46c08cb11ba632848648a7d1a012bc66508d8105d62ee45788b1f219a08cc81483cf20a6357c2608cc515c62b841648d732032340462b8c2d1b0232c48668fe51f3a360c7658a7f20661a2483b8c9518a6352481150198dca33bc0c38fee998b2c7c6168ae9198a360c6b783751fed2fde8808bf72202349c2db8d81196240646c08cb11b52404480782eb1ba536a66468da8a033406457e8ca1184e433c1758dd297ef2bf46c08cb117ee323458d8c8d1b52403c8084b1b9ba60bac6d44bf79942360465890cd20320bac6e9900f150e28ac68090c9218e411c6af817b193e360c7068feea19f43344688c511eba33b4340817d1caa1fe46a98f631ec22c8464a8d8317fa32ca80ccc2d1b0232c48668be114363f645dc9019180e415c8678a2f20a6374c5fb8d5f0d0a2c7c6c1855b09822ba47f28ae305f2391a82bcd8117722bf46f78ca0a01f11ac67d5011991a40a41e790111be6004c6448d81196233ec1758dd3150e2b4c6af8fb30cbe11f47e950199b022ee442a90189b5336045dc8c0717ae36a480c5011914a04d4808510195fa360465891011ba632848078c6f20ad403e6508d81196244046e98d27201e368c86d4c2f985e2dac58d507790e641dc707833f179a3f8269eca7f20ed407e809901ea06721cc83b510185d644027b7d1171e9e2ff46c14f5b9b0635047a78ba51f8a32b2880cca11b02349c2db8d71177244047ad8bc71bde3432880cd271b022ee465091011b463dbc86d510197ae2a04819910095df2bbc61f8abd19b231fc8098a491617312c5928b6916162da46258c2d164a2ca417485871a7a33dc7818f0b18e63d7c579879d18452c2e6c78e7b0dca2d5459b4d91964a2ca41db85c11bee0ba47cf8c3d1e1530fe61f8c4f19223f5261fcaef19b22c948098a491f563a845b48c3f191a34f473d8d8f16a214bc6d54d3d913633c47cf8d2318ba36ac2b48e9e987f2bbc7d58ea12026292461f90391a5a35c42db8d2719b22c945b48d3d1f56404c52486d915de33646788f9f18c231746ce8d911d3e2f74585902a9a7b39ec6fb8d8f1312154469e8a34a25f40a48068d9ca22b2c0457f911498e743b486250fb9a5a16dc6b84bbb871e3eca66bc62b0b9242ca577d0131dce413c5fa8eeca137306c84d4c3f9b02414c89c8bb8a107404c80f9083187e3b9a644cbdd19113fa6569905318c944ce2db8d711a1d322621a8c889f7f1f7c5b487f11d423efc6d58a350a5e11948364ea1a026106c5244da79aa61b8c67b90131b4e3a8467f8a489a131ca43ca8a3499c3404c520901f1fa237c26d0d02911e228ac53e8c6f1b4133ae69e8b029b1f106c5b48df71cf617044c4906d17113e7e627841b113633c46918f9f0ad238fa55dca2b11a636827f8c65d1fe12af68098abc9dc3404c3a28a4899b3404c841816d011a42cc80f4cdb86ea3eda853cc0d05b642a2850d01311a2428455ec25914912d1e3c49044a11b404c0c38a48a02b136469285b71ae2343c6dc8233143a40546e9908d1b4637bc56a4f579eae28bc5a38ea29eaf136469285b71ae223445178ea317ae2ee46db8d80a07b374c6f78ad4968f136469285b71ae2343c6dc88d1143a2f5c80a8c6f168d43c65b481491e7237da87fc64b1a2941367ea911f004e3a3a882d01314923e342b48a3498fb096459b4bfd83b220247d94fe39fc62e2c7428dd29f4f2b546e94c0f9f4e303a7aecf5d17f92b4e5698c7c99674414659511fa09a447a802cbaf2009294e5d78a529db33d7476c4e8b9d1643c487f4bf797ee31f2528cf5d14a13b0e8828ec2a18f40f48634d379eba34da872d03d21c9408e81e9022a1533d5c8545143a2862af2624d03d18913f368828fcc977f3d745df4d879eae361a651cca31d153b9e8268ee6a0ab40f482a4bc3978631f27c5cf5d1f15337e7ae8cde97d73d745f5500b975e402a6f8cf5d1be1288e5118c7ca0f7413483d506fa0de31f2870d0e118f94036878900ca10b43c48425039a07231f27dbcfb718f93c3e7878c7c9923324463e4ff79fee31f287ed10521f92c2e8788b0a99eb31f42908c01043a19d467a8be7214d35ee8268d7aa137426c63e4e33a07a38ca841d04d21053f0e7e18c7ca01f403c63e50eda09a43b2707d1051c1d2df67ae8b7ca21340f48844f699eba3da25c3d03d170d358e81e8d62a19340f48644a7194e2) (ReplayFast.packedGroup 6 0x411266ccaa30bb2388a684cd091faa336464f8da11aee30248218a7b18de3dea7e5cfcb19762a865508f58a08734bc7ae8da11ae216dc8219029193e33646bb8a27193a41ec8098d051716374c5248f0f21be34aa6d0cf5d1b6e3d7483d8d0f17163414556904319b22afc6d08dd3215234b480a90b3157a30b4593907b1a0a19cc7348ae119de3f9437250b3a1662e4c55e8b271932404c5b4867315e6380c66182e9199233dc5708ceea153303416d90a897b32f6471b4cdf9eba337c7c28d771a5941ee7ae8ef52026407c83d8fd5208640a47868fb319b2425484d8f5d203e404c83d8fd5208640a47868e8f212a447c6db8d710b6e327c5138cd91dea3ecc6f4901d16da316452490cd200a3a2465c50cd957e34947708db9219a2c846168149219543367428ed12199426e7c58c6f198142566858f5d19b2407c83d8fd51dea404c82190291e1a3ecc6f4901d16da316455f8cd51aee368c6db8d251dc205247c28d2d185a2c8452490952136432e4d990cb0dca33dc21d82e91c062d4c52a8e04a13736e48148e851da23684866d0df1ba5425677a9029200a32e46d08e889f0b303453c82db1f0937a66878d2f19be35da821d0431bd2407a55fd013157e3b9c84a840b20524334821909aa19b404c55f8ee7219a3a846aa50cda19a35c42db8d27212a07945d68c8520262afc7738dd520262afc7738b6919e216842c38c3f219a35c42db8d27212a07945d6840b2052404c8a28e9f112a40bc37a8faa9bab39f40648a48987f43346b885b71a4e3fcc6ce5095a19a425461f8d771ae216dc6938dd51dea31fc6fc8fb31f223fac6ea8d551bf2407462e8f911dea3ecc63f9013157e3b9c750909b14ee433484a8c3f1aee35c42db8d271a423e3c29786211f413e3e7b2862120da3e3c2c38f231aae29240cf8dd7215e2eb464688df0f0e34a471c8229055605947ee90ff1c353fae6ce891b0aaa12b47f58dfd158238c45298a39046e2b340768f73190e29b4535852d1c8228a45224df998fe37e48668d710b6e349c63f906f1b3a37545598b0320262afc7738d551d42426c53b86f51492262467f8cf321ad37e66c4902898ff375480f90cd212a30fc6bb8fd11f222acc581901f219a425461f8d771fa240a48098abf1dce3554750909b14ee3bd46b885b718fe2ea44c490d71136348c67f8c8d1bf13e468148dd51dea40745d48a971aaa31748098abf1dce3a8484d8a7718fe1f7c7c884651a223e3477c8b151e5633c47978dd721ae2d845a887c718b63efa6aacc911fa9426e80f9013157e3b9c83d8c911fa937565178527154e2a5255fcf5d219a425461f8d77023a2a8c39c9027157e388c0ec8fb31baa3bd284ad0cd202642545538d7721363eac8098a49164234246aa8fab1a122c846299013149223f484a8c2d18fe33dc7818f051e0e3fe48108b4f160e13dc5aa8b5b16b22da465f8c77115d32fe73d889b03f2348c65f8efb1c7e36ac61d8c5d1e1628d45798167055a37fc5758c2319060bd402b8b329aab0ba46aa8d8f0dc9426e773811d0e722a2455f909b1f66375477a4d55964223f48108b551aa9413e5518a8901fe388a866d013219a3b9c7768bf5209d43367ae90cd207234b459090131492342467d86e519ee0ba46c74cfb9eba342c8668d092026292467d90391a5a2c8455e9053146628745778d0f1b723a1c7fc8f5f1fea2c8459b8b5516d23fcc8278e7b1b3a2f7c2c3889b18c2348c57c4ff59d0a1fac5e391151ac632e267dcdb71eb943366488fd49d0b36e465d4bb996fa2f226fcc6f51bf1307e37a8da69afb2f740e08c1f1af92d3e7af8b4f1ec5361e4768d8698873fcc6ce508386ea34841e7901321063c3484290451fee40746ce8c9518863b9a84acaef1f5544e6433855b174a35026c0cea1202638f4371852f19e2363c5244d0b9a163d767ae91391b0132260098c88996336746af4d819b0232c484a8d8117720dd47425095a12a374a802c0f32009425605c8f5c977714045dd4f5d86ea3d746c08bb917ae28bc7514f5d85d63d727ecc499150a2fca7aecf5d1a420f3c7ec8ef512f240a484a90cd1a4a36046588dd31b4233ec7fa8da321b535d655185d91ae943366c08cb1219a0bac6e950cd9fb23d7469083cf14ee43345178ad3049e33ec6ce8a4f18ae29d45438a8314fa35dc57a8fab1a1a318409a8a211d3142567ae8d81196242546e990cd1a420f3c8098a4905b23f6477a8d8106ea3a145dc8161171e35bc2f18c550cbe345c6c083751d0a25e45dc4d17a052309c746843b05f2345c7638cb71caa2c344d68d2915f6395c6ce88f520192e3e6c083751d0a2ee44bc8d21079e404c8668fd9205236847869085171e35626c4caa71836197475c5005a0263c340458fb311f2401284ac3751b020bac5dc8a2f21c144be69083cf191a12bc2c8912e9ab340746ac8d9ca20336846e95045982e336a7aecd811eba2ee482291011e9e349c6588afd085e374c84a8d88a20344048668d811eba2ee48298d5f09b22f5c7ec90451dea349c2db8cb115fa32840798c5715ea30dc5a38d88986f374c2608e01186e30e45fc8c451c6a0f3c64689db01f6328c6f987b3053224ec7248d3b1cbd38d671a85211a0633b46d18def1a0136267e18da321b53d767ec90451dea0f3c8808c2d1a4e16dc6c08cb1219a)) (q (ReplayFast.packedGroup 6 0x351c8148bcd1e162fcc7af8d7720522f347858f5f0bb22a8c64c879915122c447118a9d17d61e6454490fd192e404c5f98bcd14922afc6b885b71a4a349c8458c530bb2288c6ba8bb91c1e3bd427b87a7175a402c4428c8d1dfe06a48524beb9a5e2cbc77a8fb317d62ec426d8fa69a8f3b9c5b48b211a8e2c845118c2d157e35c42db8d2517a23f942c34d479a1e36dc62c8d471a1636e47438a1d16422afc5be8ce51b723a1c5908a2317a23f8c5c182e899cb34942db8ced188a339488491149a8f368c6928bd1029240d42c3889b1a8e29f46728ae71866295253ecdb91d0e287488a8e8514fa23c455d4c5996422da45118c2d20261b9467b8f9d05d239ec6fb81671d96292462c898917113f8e7f190131eaa3f445118a1d1b122b0c7d98e0d222a3a1454384db180e37b27f1cef506ea3f8a597ca2f1fb53d7e7ae90291a1e36dc834d1011aea3bd25e6cbf320262af469f908b1dcd3c2e58f8a23185a404c7858d0b1eba2f348348b1f17e6335455f8c992116314c7fc8f5f0d0a34942db8da31ae2343c6db8b2f1d093c2e7738b6918ae3c2a845cf5d0bb2422a5e6cf5d163e288c5f990130dca33dc1748bcd1a162fcc66a8abf2026325455e908d21da29fa5e6cc851a262f347738c5321152f367ae8cf705d22c7c5118bf3202632146898ee715462f347ae901314462c7c67b82e91a263b9c6428d530dc62afc8528c8d166e31bc51f4b379dea35d46db8d710b6e349c8978d24a1172a8c5e64a7f9dce34947ea85d9209e368a5e6cfd5179a221c711904f14fe35dc6db4c859446404c64285d921163b9a5f9cc2d20262ca466b8b1d18962fcc69f8b370dca354c7ce86e318de2c2c57981971d9640a45b68b69214a3b9c5888c8d0bb228fc80e4b0b99ae312c59b8d5318de33dc17486e30dca2fcc69f90130e9e40a45858bd11dce42942ec8b11191a28fc80e8b0d16da36ca585cf5d17e634fc3a7902919ae2afc8098d250b6e35c46878db722023bd46ba8ee716162922880cb8b220135d66ba8df4966f2fcc69f8c4b163a335c5948c2d157e404c7fc8b371ebe3f2c8168c77032e3dac0068a031e5a348c85282f5095e308a7b5cf6d12123dac74f90131e5a34ec7998c2302ce26dc2578e4516b6292274fc6e31d3e2e7471f8dab18c232342578a491abe2b1c6ce8c89195931de7e58c7717e634fc58e8cd7165230b4809902914863bd46d78f0b1b4936be6d78a431dea40a466b8b1d18962fcc69f8ff9205a3d7c59b90131eb22fcc69f8b1d1ff23b227acc6d51eb23db47738f6b1776362480e4da59dce35d46facbbb1b123eca6d7d029163a312c5f98d3f1ff231dc7af8abf136641a450e8d250b6e35c47288d0f1d0e44545168daf19713c2e57986731e1637d27acc96d0b0e2f446114a43a052335c58e8c4b17e634fc7fc902d18ee3d7c55f9013148634146878d710b6e349481a86851eb234146878d710b6e349c81490130bb2341c7738f311b493d667ac8a7f1dce3cc45e84f599482365c7ac8cbb222a28b44698e1c9e633b242c3502da05a1b547984fcb97e634fc58e8ff9157e404c5b68b691dce3f2c63b901316d23b9c53f8bf31a7e2c745b68ff91fe2312c5f98d3f163a2cdc8098a4909ee2d6c5b68a350d12235466b8abf1ae22f242db8c011a4e34945ec8d3b225e39125ecc6e3214a2f64630859122992f666378c8d17b236727f8cd0f1a0a293c80e8c1b1fe2065c8144fcb8e9e40a4588901d148234146878d710b6e349481a8fca9623306c7f84a4f943a36e47438a4e98ef3d745f98d3f163a3fe46978abf1b6e35c42db8d25206a3a146258d27166e335c63b8a031a4644bc8524c779a0a31c466b8f6d18ee31bc5888f6b160623b45e48cb9180214845b18be715313dae5bb8c5d1d921f4c2978f6b135e38fa69fd01311fa29225f9cfd5182e404c5f98ee7110e336a5f9cbf316da2ddc8098a4918962c7466b8abd1a7e2cdc67284f716aa39ec1748d791e0e2c1c7b58f6c97e728d48098a49163a335c6168bf31dce2da455e89891cf63f942c34bf39faa305c4438cda9b4f12bc6d34a4fa22a05ec5168a4f197142968098a491b5638f42b48c5d146942ee8098a490f4e42ec6be90a4a1773d746b88d2d06ea286c5428499217628bc5f94bc397861acc7614a8f951e2a4c5ee80131d052f5e55f8f571d462f5c7424b57a026292479c8a2316d2052466e8a3518ba2d5c0a486e30a5e33c469d91351cfa2d4c7224b579b562d5c5a88e7d0b0e226c89a8dbc9b03288c8098b2118a629245b48d8117a2052466e8c5d19e23a7a5dccbb91aed42966ce90a49a6f03fc69b4a919b3a385c80e4d698f3243f270bc1d920dd288e53590291eba404c6848ee7193e2a8c2ec8a231c4629fc5448da11c2e407c5968d771b6d29ae6d0823f057628d266bcda1165a335c80f4a239eba404c6848ee71b422a745118a6b14fe2a246b485c91aee36da511cf5d202634247738c9f1b1217645518da11c4a288c548901f1dea2cb47d98d77079236da511cc9f2026342477385d9154638946c48be31822288c5178e171ffa3bd47d983c917d63ebc7a44a91a026342477385d9193e2a445478c6f1c3d385e5178da12026342477383751fb635a42ec823f205134de5518a891a6e413c70b81cf15962f0c7d94da19faa404c6848ee7110e) (ReplayFast.packedGroup 6 0x33547ea908d205233547ea908d19263c3c68a4c939eba2a9c6498ee119aa36847ea908d1f0a34b46b885b71a4e28bc1ba8fc51a0a440454a85bb18d20b246835029a0520f0c6068ef5178a367469385b71ae2429c6964c0d981a3a3c66a8fd5182e0b6c8a18e611f662ae41ba8f969d1f3d748098f5519aa42346968d710b6e349c6ce874f1aee447c826906f1d1d30367ae8cd51faa42346048c0d1a5a1d3c6bb4fc59eba423466a8fd51f0a34b46b885b71a4e3f1477a908319be3eca66acd0b19aa2afc8098c07196240a479c8da31aee2f1c6928aa31dce2d5c2c88d9d095a32346be4aa39eba42346968a85093217645518cd917762b5c77a4f39957e3ce469285b71ae232c481490131d423d745538db71aea176456b8ef49d433b9c7508f5d1a16404c5248abf1e7234942db8d711b6e42346968c4f19ae2da45928d911a26363c83682e9146a35e46c38f6c9a273d745928b69157e3ce469285b71ae236dc6878c4f19ae32c436a85510b0e3db46fb8d131cf644045cf8cea9e73335c658902920263ce45988e3f0b0e3f6c7738b690292320271fcb31196240a48098e3f187a3f6c7734e3f9e722cc46278cd7196240a48098e3f20263ce452490a50b22323466b8cb1205242342b48a3516da36cc6478d9121763b9a71fce3f1a463f6c7738b25113643c27edcd750bb23bd451783751fb52cc68528cd720262cc48528f5d196240a48468a1b145e0dd48978fd91a4e43ea598cee716d205245988a491f3e30f659290a516d205245988587187a3f92852cf39189e335c658902920264294371852f1a7629246788e8d05b234bc6828b571dce2c4480e8b6d18ba36cc89a85c11c9534be8098f3919ae313c8528a490dc634ec6788e8d110a42346878d151a5e35c42db8d27175a32c48098b571a0e3b9c24c8d3c99e342348098cf11a2a2d5c54f8ee699e33ce466b8c4f214a1b8c6788cb12052404c5358b230b7643c46828ee718de3bd45dd8c85162232e480e8fb316da2ebc8314a6b94d632c48098b5720d23b9a535cf5d211a404c5ab8ee7153e34aa834d069205132c67ae8c07211a32c4696874f1aed32c66858cb1180e335455f901314d634946d18c4f14922a7c7738b691d421f7c66e8b25203628d2535cf391962404c5248a6b153e3b9c5b48fbe953f0dd45428499153e28bc5d54cb1957e3fcc6584c07980e2afc7118ff31961388e60390131c463b9c7508b691a1229247dfcfbf220a2d4467890d699631bd42578cb0980f2afc6038d0f1ae216dc6928d272026388c773912f16ad301e8148c071fa2404c7118ee7164e34247508d131136348c2c38fe5161a30d461e906d149238fc2b4907e9fa340a46038fd1203e2e2c3748dd3150e3122603cc07205229046708bb11dea2ff46c48fb2980f301c6378f5d211a3dec5408a7b1a55301e7ae90131c463b9c55f908d180a34b46b885b71a4a301c7ee865f16ad2ff67ae908d198234aa711ca2f1c462ff477a8375165e0e147db8bf51d45388e7ae908d1c4631e48138e251eba42346028d2b1a2a301c4368be30bb240a44bc8fdc9c4b31bc7bc4e239eba31e4846902718de3dea5f1cf5d17c62a8c63c908d204e388c7128499153a2a6c5658d2b165e21f477a8ffd1f66021475c508d9eba2afc8468d250b6e35c46db8db91a16404c55e8ee717e6335455f908d1a4a368c6af8bcd14460dd45248ff71eae200c7ea8c531a7e3d846a98c1f1f1a2b1c6ce8e17195936e66dc8d3f14a136e66858db91aa62afc8468d250b6e2fcc66a8da320262af47738d711a1e341477a8bfd177e33b46228d5f179a288c5288c1f1f1a2a426dccd0b157e423469285b717e633546d19013157a3b9c6b88d0f1a0a3bd45fe8bbf19da407c6dc8e87143a294456184f720422c7c88a8a2d02f6431c65c4abd96422af46848bcd220e0ba467b8abf211a34942db8d711a1e404c66890a116422af46848bcd220e226c6918abf211a357c62990a50dea3fcc6ce50a194a24284517837517ae31345244a519a162fcc66a8abf211a34946d18fd5181229ec2db8d711a1e341480f904d14a232e2668cf5d157e423469285b71ae236da846cbcd202642345118cd11b02369c7ea8887209e27fc7fb4cd19dce2c848838cd11b02369c7ea8cbb202633bc6978d051dea34dc511908d179a441c58282e89a6f3b9c4438d369b033d7465d8bf31aee36da6d3cf5d1976288c5e688b9211a2fcc8098c53095e369c6c090a514923b9c3718db71a5e3cf469d8d771c8e2a243428a4e99772f348469013144632ec62984af1b4e429452486e31e7a308265dd08d20263f5465d8c591dce221c8224e479ec22d6c7234cbb99763f546f3908d1faa404c77a8fcd1dce2c845118bcd220e2c141744fcd9546221c7e68bc31f65379e8098cef16423b9c443904499df1364846901319dd32ee7ea908d202632ec26c8de719dd32ee7ea908d17e6404c6828d0f1aee32ec81a8b211dce221c7fb89ff209d33be67788031491379e8098b211dce221c8224cbb9a0a343c5208cbb1ae216dc6938bf31aee3f546f38bcd117242348098299078615245e88c5f14912f46809889b17a231bc77380ff1f9d379e6ce82b9178932ee65d8de71541369e8468bcd18a6369a5e8cd0917a12f366858f5d20522fcc6168cd5157e404c5118bcd1e16))) (q (q (ReplayFast.packedGroup 5 0x2bf657e8bc70cb640e462780b91a4e16dc5178e5119aa35c46878f0f21c235bc7688fdd20aa1d3c7a75039a072357a627cc4f193a33547f98df3185624ec63082990b22396408a8f3b1c7a325453c4c9d993a35ec64e8a85193e2cb43488d2519b23fba57ecafd18ae2bfc5808ec91a4e16dc5828e93178e2c746258b6b1abe2d744018c9120a63192648cc91163a349c2db8e51193a23f46bd90c501722c2432d86e51aa63fa43718df318c22be2648cc91185a3f943728c7c992335046488ba496bb2dac6af8b1d185a2d747a88aa70e723bb408e8c1b1bba42dc6c68d349ea33d447f281db1d353a4e6b88db6960b349c2db8d711eb93b267648b0517823a4c792896d00d61b9439b8b3d1b86312c58e8a6315ea30bc74b8b4f0f16235463780b90cb62bac611908118e213dc5ad8b55190635cc50e8aff177a37046558d971da616dc67a8cec9b87370c8514c659a4e16dc7288c6f0172196c7198c6496d7315c6258b1d185a2bd45b58d9f0dca3e7452a8ecb11aa42625b5cb6b15ea2ea41ba8fad1fee2ca43a78f4e9f5b2c747d68b7b1d9e219c74dc6e521892d766488b7b96f62e9469a4c2f98ae2bd458e8c2f1d2e2d7474d4b6b98ae2bd46168b1d16d600ac86286e51f3a3b2a7d6cc57185a2dec7d688670dca3fe2594cc911abe2c745948c2d208a421464a8df3218a0a643728cf71f3a0ba454b90e921312a5e54b8f511d9e2d940a48b5f1c0536367578d8c9ad32a246b45115a22a093c51690c7197129e653c8f7717de336a50ecd270b6e35c46db50e1945e0dd48705115943a4452655cd211955370e6908dc2978f34845e38d0a9be72afc6f94dc1943a3702693cd211a4d3d766968f5c9ae72afc6b94d5f9a42357a676cced1a1536de6db8f5c9437286c50e8eaa967b34847ae8d270b6e35c46964f519a823e4c7a84fef9fde3d3c59e8f5496f72dec5c08dbe9d0b348469385b71d0a35c46874cd59a423d7469385b719a93e4e6c68b811f2632a2692c4991af53d966308f6494ab1a2452a4cd59ae236da690cd21157f0f3c7ae8abf19aa34942db8d71211a3e146964cd599aa3f548098a8f1dce221c8224a8fa11a2a3c68a8d051eba42345478d2d1ae216dc693901314923234770814916d233546d08add05f2031c68d8df71cfe34ac59289891aee28d460c907118c6367256ecadd0532310a682cd05160a407c1748d8d1eba2a3c8098a491dc205245b48cd51b423f548468df71cfe2c944c48f8b19512a3e66a8f0f1fa93e167ae8cd51faa3e146db4c1999aa3f5460c8a8f203e3bd488f904d20de40aa646cf5d211a32346958cd51e1e3f52646cf5d191a) (ReplayFast.packedGroup 4 0x2f0457f8d97145a11ac7b48123218e357c7bc90e51fa62fbc5f68c0902f627fc0e79139193e3d947454f5d9a4e16dc7ae8c5715fa3f0c1758d270b6e2bd46b88d0f1b6e30b458f8d83177e30b47e1842f1edd2efe5df8ced188a38042178d5f1e9e414c6f88fdc9ebb35c47ae4b1f95fa30b469385b71ae236dc7e18233163e2bd4707842f1edd383e5df8e0f19da35cc622817d05921a9c65a4c2d95fa349c2db8d711b6e3f0c1198b1f185a2ba47f28ae10dca3d8c6378c4514ba33b27e1cd270b6e35c46878db71f862bf45f08f931a4e16dc6b88db714f6343c62888d11642411c4bc8f6ea08f2efc676817d12f2411c56a8dd3184e1fe46a98f61192a32cc88f90ed02e5447e57e911f16ee3d6a613cafd0d02309c72a8c6f17423b646af865f17492f8669385b71ae2343c6db8fc315fa28bc5f08d270b6e35c46db8a7b1a1e2c846a08ffd1da225e47b74ed192f23fbc7688d6915aa21f46e984db1ef12c8657e8d270b6e35c46db8c2d16423f943728ccd02fa33b46378a5c9973349c8998cb89b2f2c0457e8bc115fe093c51690c71b2e4454693913295ff2bfc6558dc10b6e39447434f6f9ede2bf2823cafd18de3dbc8234ed195fa3fbc6a087991be13f0e57e8d270b6e39447e18ed11fba358c6e94fc395fa3f0c81e4c119822)) (q (ReplayFast.packedGroup 2 0x304457e8f5d145e2ab46378cc1143e3dc46c68a1b155229cc4d190009a1f3d7457e8d270b6e35c46878c6f143e29c456a8fdd05d625e46e991091fdd2a067ae8a8115f930167ae8c0515f929865308f5d95fa3d7450e8cb91bde3a141758b0115fa3d7450e8cb91bde3a144bc8b3d10da290453d8c210dc6) (ReplayFast.packedGroup 0 0x6878d270b6e35c46db4d0f9a1e30145238a8114c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040062000000000040460000020040400000400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040062000000000040460000020040400000400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  exact peel_all [5,8,34,58,66,77,101,102,106,114,157,161,162,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b38,b50,b51,b53,b57,b78,b80,b81,b87,b93,b102]) rfl
