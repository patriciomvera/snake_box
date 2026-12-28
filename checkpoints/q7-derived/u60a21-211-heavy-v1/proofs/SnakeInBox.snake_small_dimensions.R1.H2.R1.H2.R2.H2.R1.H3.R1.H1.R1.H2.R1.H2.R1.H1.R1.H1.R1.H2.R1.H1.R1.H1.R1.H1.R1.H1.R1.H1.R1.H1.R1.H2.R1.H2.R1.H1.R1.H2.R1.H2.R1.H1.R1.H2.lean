import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 136903762043093)) (leaf 62129454227497)) (.fork (leaf 141304224751841) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4407779)) (leaf 4522389)) (.fork (leaf 48856629288) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53762445)) (leaf 4571547)) (.fork (leaf 4235779) (leaf 55810695))) (.fork (.fork (leaf 122) (leaf 681)) (.fork (leaf 141304358772929) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 72018481422339)) (leaf 822024830477183337389646970892)) (.fork (leaf 64328477483107) (leaf 4505999))) (.fork (.fork (leaf 4325659) (leaf 472369652513)) (.fork (leaf 455456154355) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 87421711769627)) (leaf 4456865)) (.fork (leaf 631) (leaf 134702322327605))) (.fork (.fork (leaf 140202833862871) (leaf 42414448713)) (.fork (leaf 129208120270947) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 85221748859011)) (leaf 120407194820635)) (.fork (leaf 4522423) (leaf 4456873))) (.fork (.fork (leaf 4489723) (leaf 56351433)) (.fork (leaf 593) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 141304224768237)) (leaf 599)) (.fork (leaf 136904298930329) (leaf 112705109844037))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 106113677893785)) (.fork (leaf 70925010313305) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4473303)) (leaf 58383297)) (.fork (leaf 53008689) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 53926305) (leaf 4424117)) (.fork (leaf 732911281978543928618877485064) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 871577492225609516479219892256)) (leaf 136903762026697)) (.fork (leaf 70927023611969) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 130303739125805) (leaf 114912858316945)) (.fork (leaf 4309253) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 58219437)) (leaf 4530727)) (.fork (leaf 444985893593) (leaf 4456897))) (.fork (.fork (leaf 470893077275) (leaf 39033669476355)) (.fork (leaf 4555177) (leaf 88520417992841)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 120406926254107)) (leaf 1049843277800734667185996464168)) (.fork (leaf 31339638497305) (leaf 472235418401))) (.fork (.fork (leaf 4506083) (leaf 693292364427729395758477246472)) (.fork (leaf 53331750395977) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 5021876)) (leaf 673482905652376172523805573128)) (.fork (leaf 140204578660475) (leaf 4555189))) (.fork (.fork (leaf 476933612333) (leaf 55024167)) (.fork (leaf 1267728283084202655529647472768) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 127005338427527)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4260169) (leaf 70926084087873))) (.fork (.fork (leaf 130307497500845) (leaf 80823165411331)) (.fork (leaf 134705812644067) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4522395)) (leaf 121510330736837)) (.fork (leaf 57662313) (leaf 136904298930389))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 15976151900248694787)) (.fork (leaf 871577492225609516479488393248) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 66528305913909)) (leaf 56138415)) (.fork (leaf 123709085556881) (leaf 226))) (.fork (.fork (leaf 4424097) (leaf 47245819920)) (.fork (leaf 4407731) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 124806046703747)) (leaf 111610833232003)) (.fork (leaf 56187573) (leaf 54319569))) (.fork (.fork (leaf 17044108140551) (leaf 1064700371882245078263190896686)) (.fork (leaf 4522421) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 585)) (leaf 46440415236)) (.fork (leaf 473577759523) (leaf 66527500738633))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 55990941)) (.fork (leaf 136905775440087) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4260159)) (leaf 35737953542169)) (.fork (leaf 461496689413) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4555257)) (leaf 110510650499207)) (.fork (leaf 4497955) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 57629541)) (leaf 42336097181701)) (.fork (leaf 66527500738601) (leaf 29140078338053))) (.fork (.fork (leaf 4571585) (leaf 124805778268291)) (.fork (leaf 5014110) (leaf 4374837))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 48934106112023)) (leaf 123709622509769)) (.fork (leaf 1247920940039705221736103870584) (leaf 4227453))) (.fork (.fork (leaf 54352341) (leaf 52228882915351)) (.fork (leaf 437603017411) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1105924)) (leaf 4473301)) (.fork (leaf 68727597867061) (leaf 53328528793617))) (.fork (.fork (leaf 67626206978075) (leaf 66528306044981)) (.fork (leaf 58384717) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 577)) (leaf 114912724066449)) (.fork (leaf 55528894341157) (leaf 4391245))) (.fork (.fork (leaf 51809779796) (leaf 476799378221)) (.fork (leaf 4432411) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 118207768879239)) (leaf 4227333)) (.fork (leaf 120406926319643) (leaf 114909770817673))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4440451)) (.fork (leaf 29140078370853) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 106115557138605)) (leaf 85214231765019)) (.fork (leaf 4374789) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 52228882915343) (leaf 4473223)) (.fork (leaf 138004481663099) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4309327)) (leaf 139104127393965)) (.fork (leaf 655) (leaf 4465183))) (.fork (.fork (leaf 47834058006599) (leaf 66526963769431)) (.fork (leaf 69823350956063) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 15971647750865510403)) (leaf 4456961)) (.fork (leaf 58203051) (leaf 4424081))) (.fork (.fork (leaf 4227393) (leaf 119311441764553)) (.fork (leaf 55530505150469) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 125909316690019)) (leaf 4596271)) (.fork (leaf 57613155) (leaf 99513654517813))) (.fork (.fork (leaf 138003407790235) (leaf 43085619283)) (.fork (leaf 127008023044231) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4260209)) (leaf 445254361817)) (.fork (leaf 50601672770) (leaf 53328528777233))) (.fork (.fork (leaf 4571543) (leaf 125907840344261)) (.fork (leaf 86322065793051) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 70926889590881)) (leaf 106113677910169)) (.fork (leaf 100617059360903) (leaf 4292961))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 140200551833775)) (.fork (leaf 139103322218701) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 137996964618331)) (leaf 454248047345)) (.fork (leaf 34636696870935) (leaf 463107498759))) (.fork (.fork (leaf 39034206347267) (leaf 85221614641283)) (.fork (leaf 1059748007188411278803332268172) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 99517815234611)) (leaf 69823350956087)) (.fork (leaf 4588027) (leaf 50467438656))) (.fork (.fork (leaf 53017886822) (leaf 141304224768245)) (.fork (leaf 4587977) (leaf 127008828350631))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 66528037642313)) (leaf 99513654485013)) (.fork (leaf 1143928535577249675705230868558) (leaf 476665144109))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 698225385127853240133640929290)) (.fork (leaf 114912724033613) (leaf 119311441764563)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 56924943)) (leaf 58384669)) (.fork (leaf 88521223397517) (leaf 42951385169))) (.fork (.fork (leaf 53330676293661) (leaf 35738221977645)) (.fork (leaf 4440573) (leaf 67627817787491))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 53332287299657)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4210971) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 455724622579) (leaf 140204577906811)) (leaf 24740957888517)) (.fork (leaf 55073325) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 69827109511223)) (leaf 30238650343447)) (.fork (leaf 693292364427837485998026178580) (leaf 43354087511))) (.fork (.fork (leaf 95111044505613) (leaf 96217938927759)) (.fork (leaf 68726792233005) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 97318389293101)) (leaf 4456879)) (.fork (leaf 127008828317795) (leaf 58384657))) (.fork (.fork (leaf 56367819) (leaf 38655893521)) (.fork (leaf 635) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4260113)) (leaf 74225826193411)) (.fork (leaf 437334549187) (leaf 4407687))) (.fork (.fork (leaf 88521357598865) (leaf 53401953)) (.fork (leaf 137997233119347) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 123708011454617)) (leaf 46843117578)) (.fork (leaf 4571529) (leaf 437737251523))) (.fork (.fork (leaf 4325757) (leaf 62128917192781)) (.fork (leaf 1223161534459014884902752075886) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 70927023824991)) (leaf 91819355463811)) (.fork (leaf 4374813) (leaf 141300197744801))) (.fork (.fork (leaf 70926889525313) (leaf 4555265)) (.fork (leaf 4505993) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 812149115899509319876720754696)) (leaf 140204578889919)) (.fork (leaf 911196409186092210184164016208) (leaf 4587991))) (.fork (.fork (leaf 123708011454609) (leaf 5021748)) (.fork (leaf 72019286728707) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 33538661785629)) (leaf 4227357)) (.fork (leaf 16079734143533146123) (leaf 4571553))) (.fork (.fork (leaf 4243837) (leaf 127005875364007)) (.fork (leaf 4260193) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 53332287348821)) (leaf 106114751766673)) (.fork (leaf 44535388905489) (leaf 55530236715013))) (.fork (.fork (leaf 136903762026649) (leaf 141304224751809)) (.fork (leaf 95111849844781) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 29139004465157)) (leaf 139105067163771)) (.fork (leaf 439213826761) (leaf 51132995575837))) (.fork (.fork (leaf 134702591025205) (leaf 1005262323854377006304043515926)) (.fork (leaf 58186665) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53025075)) (leaf 4358463)) (.fork (leaf 4522451) (leaf 84122371432583))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 172)) (.fork (leaf 80823433846787) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332287348761)) (leaf 970605442699177659059233914888)) (.fork (leaf 105015642808479) (leaf 62129722662957))) (.fork (.fork (leaf 56548065) (leaf 4571545)) (.fork (leaf 55253571) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 46734412161093)) (leaf 47833655336967)) (.fork (leaf 1168683104938148213610415063128) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 53330676293657) (leaf 55827081)) (.fork (leaf 141302345244833) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 57432909)) (leaf 871577492225609516479488393296)) (.fork (leaf 58384693) (leaf 4473299))) (.fork (.fork (leaf 4440533) (leaf 114909770817679)) (.fork (leaf 99509627953173) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4555261)) (leaf 134705544077493)) (.fork (leaf 45636067449) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 55530505183301) (leaf 141304358969537)) (.fork (leaf 139103053652125) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 109410601984131)) (leaf 54680061)) (.fork (leaf 101716972740661) (leaf 455858856691))) (.fork (.fork (leaf 92918464454791) (leaf 871577492225609515379708264480)) (.fork (leaf 58006419) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 53331750395921)) (leaf 114912455172233)) (.fork (leaf 124802288099427) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 53598585) (leaf 58384767)) (leaf 121510062301261)) (.fork (leaf 58384761) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4465183)) (leaf 55056939)) (.fork (leaf 1005271995260933923337441165334) (leaf 139104933028021))) (.fork (.fork (leaf 49796268086) (leaf 4522493)) (.fork (leaf 54303183) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 117110136348821)) (leaf 138004616012003)) (.fork (leaf 58384725) (leaf 55417431))) (.fork (.fork (leaf 62127843418129) (leaf 48185458718)) (.fork (leaf 57449295) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 54499815)) (leaf 135805190037671)) (.fork (leaf 76425118900227) (leaf 48933972287513))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 757673105447744466510940487698)) (.fork (leaf 4440531) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 34636696870927)) (leaf 1158785629363639204299945443412)) (.fork (leaf 136905641205941) (leaf 97318524526737))) (.fork (.fork (leaf 42334217805837) (leaf 70927023808625)) (.fork (leaf 85214231748619) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 110512261243017)) (leaf 70926889394241)) (.fork (leaf 29138736029701) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 35738356211743) (leaf 56711925)) (.fork (leaf 123705863938193) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 46173003905)) (leaf 101717107974313)) (.fork (leaf 4407767) (leaf 56335047))) (.fork (.fork (leaf 140203773452463) (leaf 18143888220177)) (.fork (leaf 55401045) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 473711993635)) (leaf 463241732871)) (.fork (leaf 53959077) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 42334217707533) (leaf 4407751)) (.fork (leaf 443509318355) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 457335431929)) (leaf 955748349207967563039883952259)) (.fork (leaf 4276505) (leaf 139105066262651))) (.fork (.fork (leaf 54696447) (leaf 812149115899509319876720771140)) (.fork (leaf 4506001) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 137997098901595)) (leaf 4571537)) (.fork (leaf 4522497) (leaf 17044242358287))) (.fork (.fork (leaf 4407791) (leaf 53746059)) (.fork (leaf 4407703) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1064700371882249584611597336622)) (leaf 931005867666333555936184696888)) (.fork (leaf 1079557465668652625655670014100) (leaf 57252663))) (.fork (.fork (leaf 43756789853) (leaf 452771472107)) (.fork (leaf 80814775779332) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 136904835899561)) (leaf 106114751766697)) (.fork (leaf 53332287348809) (leaf 96216999387271))) (.fork (.fork (leaf 54663675) (leaf 131405532487823)) (.fork (leaf 52822711) (leaf 141303956299993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1049843277800703140339202981928)) (leaf 110512261111943)) (.fork (leaf 464852542219) (leaf 734096635537178628))) (.fork (.fork (leaf 62125695672337) (leaf 136905641074869)) (.fork (leaf 69827243729007) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 51129505521691)) (leaf 53331750412365)) (.fork (leaf 70927023825015) (leaf 116008879808643))) (.fork (.fork (leaf 55614063) (leaf 128108608643239)) (.fork (leaf 464718308107) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 66524279119897)) (leaf 52231030431771)) (.fork (leaf 124805644050563) (leaf 4260121))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 460288582399)) (.fork (leaf 1064700371365736244199323451438) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4489665)) (leaf 4407803)) (.fork (leaf 30238247673863) (leaf 53614971))) (.fork (.fork (leaf 469013799703) (leaf 442032743119)) (.fork (leaf 69827243532351) (leaf 21442020302851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 16084304263614980227)) (leaf 43432789811215)) (.fork (leaf 62125695672361) (leaf 57826173))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4456849)) (leaf 55433817)) (.fork (leaf 46734143692805) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4440525)) (leaf 56892171)) (.fork (leaf 4489725) (leaf 4473271))) (.fork (.fork (leaf 4571561) (leaf 69823216672799)) (.fork (leaf 35737416605737) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 97318390292525)) (leaf 469282267927)) (.fork (leaf 48051224604) (leaf 4260217))) (.fork (.fork (leaf 16079800114231795843) (leaf 68725718491165)) (.fork (leaf 4391263) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 56515293)) (leaf 473980461859)) (.fork (leaf 110511187435657) (leaf 69825498701903))) (.fork (.fork (leaf 53565813) (leaf 110512261177481)) (.fork (leaf 54876693) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 21 6 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 827006209981051255601953849414)) (leaf 4407743)) (.fork (leaf 647) (leaf 58384765))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 54335955)) (.fork (leaf 138003407855771) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1158785629363652716749034913876)) (leaf 123709890928845)) (.fork (leaf 4432411) (leaf 4407707))) (.fork (.fork (leaf 66526426882073) (leaf 68725987057741)) (.fork (leaf 645) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 86322064891931)) (leaf 4399639)) (.fork (leaf 53330676293663) (leaf 26941055115281))) (.fork (.fork (leaf 139104664330421) (leaf 69825498701855)) (.fork (leaf 114912858284177) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 657)) (leaf 89620063739907)) (.fork (leaf 85214097530891) (leaf 136905775440055))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 931005867666333557036501631032)) (.fork (leaf 56171187) (leaf 103915728511021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 105015105904783)) (leaf 123705863954577)) (.fork (leaf 4489679) (leaf 4243813))) (.fork (.fork (leaf 67626072629275) (leaf 1064700371882249584611865968782)) (.fork (leaf 140204713140347) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 464584073995)) (leaf 250)) (.fork (leaf 128106594902153) (leaf 4440499))) (.fork (.fork (leaf 4538769) (leaf 57731139051561)) (.fork (leaf 99517413531813) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 121510330736797)) (leaf 140200686117039)) (.fork (leaf 95115071037453) (leaf 41743278143))) (.fork (.fork (leaf 70927023808577) (leaf 1247920940039705221737177612408)) (.fork (leaf 123709622493385) (leaf 1030033819615609698665949691936)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 7129)) (leaf 31339772813337)) (.fork (leaf 138004481728715) (leaf 85218258280459))) (.fork (.fork (leaf 120407060602907) (leaf 138004481728683)) (.fork (leaf 98416693764227) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 56875785)) (leaf 51944013910)) (.fork (leaf 575) (leaf 89619526868995))) (.fork (.fork (leaf 435992208065) (leaf 136904835915977)) (.fork (leaf 665) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4292941)) (leaf 136901614280857)) (.fork (leaf 137997098901619) (leaf 140204578791547))) (.fork (.fork (leaf 4424109) (leaf 4358465)) (.fork (leaf 68725718556749) (leaf 69827243663455))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 58039191)) (leaf 53942691)) (.fork (leaf 4325729) (leaf 62127843418185))) (.fork (.fork (leaf 48453926946) (leaf 66526963769417)) (.fork (leaf 615) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 138003542139035)) (leaf 4522465)) (.fork (leaf 583) (leaf 53689057392))) (.fork (.fork (leaf 623) (leaf 106115288703145)) (.fork (leaf 4538785) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 445120127705)) (leaf 140202833862815)) (.fork (leaf 106115691372719) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4473257)) (leaf 435857973953)) (.fork (leaf 4424105) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53332555702301)) (leaf 129207851311203)) (.fork (leaf 53823291506) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4391269) (leaf 475322802985)) (.fork (leaf 96217938911367) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 125908377215173)) (leaf 4342043)) (.fork (leaf 1049843277800734667185862017064) (leaf 4440469))) (.fork (.fork (leaf 4587983) (leaf 57731139264581)) (.fork (leaf 68727329169461) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4407695)) (leaf 69827243728959)) (.fork (leaf 4506031) (leaf 112706183602245))) (.fork (.fork (leaf 107211712913411) (leaf 141303956119745)) (.fork (leaf 98) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4563499)) (leaf 4522491)) (.fork (leaf 827006209980988204657079271438) (leaf 470624609051))) (.fork (.fork (leaf 55450203) (leaf 141304358985919)) (.fork (leaf 70926889525345) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 633)) (leaf 53332287332425)) (.fork (leaf 464449839883) (leaf 54893079))) (.fork (.fork (leaf 44964896879) (leaf 4473289)) (.fork (leaf 4506061) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4366867)) (leaf 55958169)) (.fork (leaf 141304358969569) (leaf 4456937))) (.fork (.fork (leaf 4440523) (leaf 53002939)) (.fork (leaf 940910596906454227163330347068) (leaf 55531042054213)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 1030033818471898054197563752480)) (leaf 87421577486363)) (.fork (leaf 112711552868493) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 453979579121) (leaf 70926889590897)) (.fork (leaf 87420906365063) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 136904835915945)) (leaf 136904298930377)) (.fork (leaf 141304358985951) (leaf 451160662759))) (.fork (.fork (leaf 4563499) (leaf 4243739)) (.fork (leaf 4473315) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 54843921)) (leaf 4555235)) (.fork (leaf 53332555767837) (leaf 4505987))) (.fork (.fork (leaf 112706183635021) (leaf 66524279119913)) (.fork (leaf 54494462076) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 88521357615247)) (leaf 114912858317001)) (.fork (leaf 99516339658901) (leaf 4334095))) (.fork (.fork (leaf 106115288719541) (leaf 117110136316053)) (.fork (leaf 56531679) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 85218258296859)) (leaf 470758843163)) (.fork (leaf 58399683) (leaf 679))) (.fork (.fork (leaf 7194383321030331514884) (leaf 133)) (.fork (leaf 965653078595662189055595044870) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1247920940039705221737177874552)) (leaf 629)) (.fork (leaf 4440475) (leaf 4342033))) (.fork (.fork (leaf 4407727) (leaf 440690401997)) (.fork (leaf 4424149) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 89619258433539)) (leaf 54122937)) (.fork (leaf 1158785629363652716749034520660) (leaf 128108474425541))) (.fork (.fork (leaf 135805190037703) (leaf 1158778375661147563935220793428)) (.fork (leaf 1015176725534081272640691126410) (leaf 118209782145159))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 643)) (leaf 4596271)) (.fork (leaf 136905775308983) (leaf 141304358985967))) (.fork (.fork (leaf 450892194535) (leaf 62129722466349)) (.fork (leaf 122606352326811) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 47832447000599)) (leaf 72018749874179)) (.fork (leaf 56908557) (leaf 66524816023605))) (.fork (.fork (leaf 105014032031895) (leaf 112711552966797)) (.fork (leaf 4587989) (leaf 469148033815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 461630923525)) (leaf 639)) (.fork (leaf 812149115309177476872504115208) (leaf 39192829977))) (.fork (.fork (.fork (leaf 42817151055) (leaf 841863304062557166928214392852)) (leaf 41877512257)) (.fork (leaf 935920755438411884356153589818) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 123705863938201)) (leaf 1109271653573455062324326301760)) (.fork (leaf 127007083520135) (leaf 440556167885))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62128917192783)) (.fork (leaf 139100905971885) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727732084829)) (leaf 141304224555201)) (.fork (leaf 137997233119323) (leaf 95119232573485))) (.fork (.fork (leaf 106115691307167) (leaf 4538755)) (.fork (leaf 35737953558581) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 140200551833759)) (leaf 4440493)) (.fork (leaf 121509793800269) (leaf 432904823479))) (.fork (.fork (leaf 57465681) (leaf 130305886822477)) (.fork (leaf 1247920940039705215139034103928) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 4571571)) (leaf 4260161)) (.fork (leaf 53795217) (leaf 64328208916533))) (.fork (.fork (leaf 119311307448517) (leaf 96218610196615)) (.fork (leaf 48934106505241) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 135805726941411)) (leaf 18144022437905)) (.fork (leaf 4456905) (leaf 47782756376))) (.fork (.fork (leaf 136901614280873) (leaf 136903761928345)) (.fork (leaf 53778831) (leaf 4489633))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1208304440598833875863278780520)) (leaf 70927023743073)) (.fork (leaf 57105189) (leaf 120406925860891))) (.fork (.fork (leaf 4571523) (leaf 139103053717709)) (.fork (leaf 103915460059181) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 53975463)) (leaf 1129071441495734758279361364040)) (.fork (leaf 136901614297269) (leaf 475188568873))) (.fork (.fork (leaf 51407077454) (leaf 478410187567)) (.fork (leaf 45501833335) (leaf 4292989))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 70927023808609)) (leaf 53332555767885)) (.fork (leaf 100617059377319) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 107213323526147) (leaf 35737416605713)) (.fork (leaf 4555201) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 47380054034)) (leaf 95115071070253)) (.fork (leaf 88521223381137) (leaf 38521659407))) (.fork (.fork (leaf 40132468775) (leaf 55777923)) (.fork (leaf 141304358985975) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 35736342732825)) (leaf 985462536780692576485103419406)) (.fork (leaf 117111747322053) (leaf 53188935))) (.fork (.fork (leaf 128108608430249) (leaf 18144022437911)) (.fork (leaf 1129071441495703231432567619656) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1262776220732490710621275799678)) (leaf 53582199)) (.fork (leaf 931005867408065628105368862776) (leaf 460154348287))) (.fork (.fork (leaf 4374801) (leaf 56498907)) (.fork (leaf 53332690001951) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 55040553)) (leaf 131407277777123)) (.fork (leaf 4530727) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 57285435) (leaf 43488321625)) (.fork (leaf 473846227747) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4571567)) (leaf 671)) (.fork (leaf 130303739076653) (leaf 124808731320451))) (.fork (.fork (leaf 69827243728991) (leaf 58384695)) (.fork (leaf 52229017165851) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 693292363247137775041065943048)) (leaf 861672762837928402911926845468)) (.fork (leaf 443643552467) (leaf 125906229502117))) (.fork (.fork (leaf 129207851573347) (leaf 4456919)) (.fork (leaf 434515632827) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 112705378295877)) (leaf 4301323)) (.fork (leaf 4522457) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 53205321) (leaf 44025258081)) (.fork (leaf 4555181) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 127005338443943)) (leaf 439079592649)) (.fork (leaf 113811198697607) (leaf 466194883345))) (.fork (.fork (leaf 106113677910161) (leaf 57269049)) (.fork (leaf 130) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4506057)) (leaf 4456953)) (.fork (leaf 641) (leaf 123708011454621))) (.fork (.fork (leaf 55531042021381) (leaf 4235779)) (.fork (leaf 4407759) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4440501)) (leaf 461765157637)) (.fork (leaf 44) (leaf 24740957921293))) (.fork (.fork (leaf 100616656707719) (leaf 127008828055651)) (.fork (leaf 106114751783085) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 931005867666333557036501762104)) (leaf 455590388467)) (.fork (leaf 18143888236565) (leaf 136905775325399))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 136903762043081)) (.fork (leaf 124808194449539) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 112706183602251)) (leaf 4358525)) (.fork (leaf 106113677861009) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 42145980485) (leaf 4325657)) (.fork (leaf 101716973658265) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 437468783299)) (leaf 85218258313243)) (.fork (leaf 4522431) (leaf 58384719))) (.fork (.fork (leaf 44535523156041) (leaf 46732801155093)) (.fork (leaf 57645927) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 443777786579)) (leaf 653)) (.fork (leaf 68727060930605) (leaf 5014111))) (.fork (.fork (leaf 4538779) (leaf 88521357615255)) (.fork (leaf 24740152582149) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 103916265447477)) (leaf 125909315919971)) (.fork (leaf 1030033819615609698666218127392) (leaf 118210990497927))) (.fork (.fork (leaf 4571573) (leaf 136904835899593)) (.fork (leaf 1143928535060736335292688089166) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 649)) (leaf 4325661)) (.fork (leaf 457201197817) (leaf 4522489))) (.fork (.fork (leaf 58384681) (leaf 4506089)) (.fork (leaf 101716973494325) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58384705)) (leaf 452368769771)) (.fork (leaf 99509359501333) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 57056031) (leaf 69827109511255)) (.fork (leaf 457066963705) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 53332287234073)) (leaf 62128917192777)) (.fork (leaf 53332689936415) (leaf 12645390409731))) (.fork (.fork (leaf 94018647187587) (leaf 14844413698051)) (.fork (leaf 54532587) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 106115288703129)) (leaf 67626341195803)) (.fork (leaf 140204578824383) (leaf 54155709))) (.fork (.fork (leaf 58384665) (leaf 54483429)) (.fork (leaf 57088803) (leaf 58384671))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 10 3 (by decide))⟩,⟨(monoC true 24 8 (by decide)),(endC h 14 true (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 58384737)) (leaf 436126442177)) (.fork (leaf 99515801968661) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 119311441764505) (leaf 123705863905425)) (.fork (leaf 100615985488007) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1129071441495734758279226654792)) (leaf 140204444672231)) (.fork (leaf 52212482138) (leaf 452637237995))) (.fork (.fork (leaf 17043571204103) (leaf 100615582834823)) (.fork (leaf 46732801122309) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4456841)) (leaf 131407143362735)) (.fork (leaf 58022805) (leaf 54628696190))) (.fork (.fork (leaf 58384741) (leaf 4342113)) (.fork (leaf 66526426767385) (leaf 4588003)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 55531042086981)) (leaf 4268551)) (.fork (leaf 4424129) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4440565)) (.fork (leaf 693292364427837485998026178568) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(endC h 47 true (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba65648ac308e61d3444080ad09ae22bc5574aeb94b21edc2d6848315be136c1d78aeb1542234c5528a550432054456d85e7057e2aac1de828b05f6130c1ef823102222ba2575c27f066e26141454ae9888606e256fc79314aa2b7a573c2230d0a2904522879895cb07f40dc4ae394ae2b863c98adf8ff606e256dcaa111a6268c4cf821902a2179c5544add9586250c4a0893b15ba250449d8ad3048627d44fc8adb0a992b7644b89f713fa090c2a685fd01592b6e55a85fd03ee2b664408ad789ae22ba56ac7f506ed2b4e56182ed015a1a1c2fe84d70a9a22bc4ff8ad183ee2ad2567c50f09b60ebc4c2833705152ad642a8ab5121e24443eb842500ea0f7255aca9f0f1e037436380750fae24542124acd95922b0c56684731102135c3a680ad155e22bc0fb8075156a109449a89f904852ad62ce84731102135c056874d15692b365618ac90e9a11cc0568939127e2b2e12189f50a992b262ce8ac383862b1e39281f710aa2b145638911122a2b0a563cac704c2195c39282c503ee225c03a89c508492b1e06e83dd0f1e2a7c48787d7137a26fc21288970ad60b1432b4ac59226245c561c8c9153e1f5c560c6c70f1d2afe13f8337075d2af61d382ed01e219c446684f5018620dc069877c95770e9c50089fb11ce00cc29d8ab98a9a24d41214ab786ee109255ac54d155e27fc457842503ee01d2558c85115612ace2b28ab18cde0e22557caaf126a24f412189f7112d2abe2a689f513fa090c49b8896955b0e6c4cd867e955726744d08aa9873629fc33f4aa7851626743db8a8107352a964398aa390222a8646982da953f176c2784a9d85be124a54dc46509252a662958492952f086c2494a958cf6124a549c39709252a4601c8492951f22842494a8d8b72124a545c1e309252a26249836903012a1e249825103012a1624986b303012a0e249877703012a062498495030129fe2498313030129f6274855494f707442aa4a798d62174c2494a778d620b4c2494a758d621cc42494a738d6211342494a718f721ac2537c4cd0d6129b60dd86b094d700f43584a69914e1ac2533c5bd0d61299638f86b094c710dc3584a618d761ac252fc3d10d61297630b86b094b71ac424583ca94b31ac40bb83ca94af1ac42a783ca94ab1ac412283ca94a71ac41e083ca94a31ac406083ca949f1ac444c83ca949b124c0cc80ca9497124c19180ca9493124c00c80ca948f124c47980ca948b1ac435b830e94871ac41e7830e94831ac4067830e947f1ac43bd830e947b21a42aa4a3b882a155251cc7c90aa928de26e8554946b18b42aa4a33869e1552518c04b0aa928be19c8554945b155401b824e9457155415b824e945315543f1824e944f15540f0824e944b1554323824e944715541b3824e94431554421824e943f0c3c04c86b0943b0c3c43886b094370c3c2c486b094330c3c13e86b0942f07ec0654a1586f6032a509c0790195284642d80ca941f15bc0654a0d8c1a032a505c2f9019528263b180ca940f0eec0654a05819622443ba4a0381960aa43ba4a01819610843ba49ff81961f543ba49fd819613ac3ba49fb8196074c3ba49f981960d643ba49f7819601543ba49f5819623043ba49f381961af418749f181960f4c18749ef8196034418749ed81961e0418749eb8bf615524f4c2eb0aa9279e3a5855493cb0c3c23880ca93c70c3c0af80ca93c30c3c41080ca93bf0c3c29c80ca93bb036c18749db8f1a0c3a4ecc4a5061d275e00d830e93ab23d418749d38c160c3a4e8c75d061d273e18781170001273618787cf0001272e18784e30001272618781cb0001271e18786330001271618783550001270e187804f0001270618788bb000126fe18785d1000126f618782cd000126ee1fe818093731ecc0c049b7899606024dac1b7030126ce19e8180936322940c049af857a06024d6c847030126ae0c08905092526a60c0861d0925269e1838180934b060441c8492934706041238492934306041e28492933f060444e8492933b060415984929337060438a84929333060439383ca932f06043fc83ca932b0e141274993810a093a4c8c57b049d263e137824e931b1b54127498b8a960f2a4c4c2410795261e1e584ef0d6126161e5820d0d61260e0c081130ee926060c084df0ee925fe0c081c90ee925f6472824e92f704f412749798ffe093a4bbc517049d25d6101824e92e7198c12749718706093a4b7c24f00d215524b6c24f108a15524b5c24f04a615524b4c24f092e15524b3c24f030a15524b2c24f062a15524b1c24f000e15524b0c3a9049d257e23e877492bb05a43ba495b905a1dd24acc5490ee9255e11c877492ab1a743ba4953876e1dd24a8c8bd0ee9253e1678774929b1dd433380ca92971dd404180ca92931dd443180ca928f15e43ba49458eea1b4c06549438eea03a406549418eea12bc065493f8eea0cb4065493d8eea008c065493b8eea236c06549398eea0b8c06549378eea1d0c06549358eea11a40654933825a093a498c7ef049d24be282824e925b07b4127492b8c9e093a494c36f049d249e000855f0ee9249609c800092471ff400049218a22000248fc65f0001247600087ab061d246e00084c5061d24660008717061d245e00087e1061d245600084fb061d244e0008365061d24460008067061d243e0008841061d) (q (ReplayFast.packedGroup 6 0x86413f8337051531765d7850f07be0bec2d683bd09060afc3c98c5d0cb9300e24f8c02980305ec6004c2d985a0072552caa50a812ba61088ae8985f30bc11e4aa7954e110a636c28b0de60cdc3484c5798ae1ea2635c88911da0a2a634c25918cf133c3264c6586121322631c73318c3104400149b1973a17d44d881a898bf0cdc61d4c5d95062a241cd828b0f6e14a431583f511da222262dc747073d316622786d698af19fc39e867898ab02e4629c11b06212ac659e8ab101120aec4548c5197223032627c3090b5530fe4d08a83150e2a241cd867f187e1eda555c461072a14a439e8aaa95530fd41ca85290e7a2aa2626c8b503fa06e2625cb8b0c6d31261848860975f2ebc1454c478d221bca622c2770bf9303e607828a9887113c1f14c1d8be23072620c237111d30fe5d584db0a520ebc1fa8602987b18ac32e4c3b875e136a5efcbdf106d30e65b387ae956f2d0c55b4c37865209b261ac277023a01842914c33823a01844054c319126230a617c8f9185b099c09b8aa7954e2a941184c2b881e1a9a60dc0a50e8e306c3cf4c29820a0f8c613c5f10d0130961d382ed04ee305660a8522984717c41ad8c218a420f8a60fcae10eca00ea60ec21f00d52a8e19b8aa3013d306e290880707c604a42f88ab3043e095c0354c1988f61752559c8a3156616ea60bc6ab0e253056030877d023a1afc24683c298270f0c08e806098230ca409d4c0f95062a241cd8abf8f6e2a8455f84da981b27cc5228a4b030d302e41b8c098ce2030c27a88cc954f071c0888aa7075d301e0d98a2e980b29d41924c038aa2300644d81dd0bbe0e345744bff91921f5a5fecba907da19c446684f5018620dc069864d037a133c28183d50d7e0c1424686ab07861c4c08e835f00c20524291886f04ee00cc2fe83a71102043426b8aaf0fea2b1444b88af03ee2f6412c4bfb825201ac403839f17f31e7c3a34bf788f6060a5facb4302f92fce328811b01f52fc61058bef8efa063435f876c97d32fa448787d707ba2b341f68671119a13d4061883701a61df25f6c9a906d52fae4b48264949f2d145288a4f05fe1844151888d0e0a131c59a89df13c628ba569cac315a617f444b89fd0a99274e24889d304952fa654f878f01ba2b341f68671119a13d4061883701a61df25f3cac9112d2f96338877d119a034c27a883701852f8e4de842497c3135c343824297bf034c3be4bc19782242a5eecb9304ae1f3459e812297af0c445eb8178956f2d7c3b84ac592322adc5624aaf85da17141a484d711021a1c2fe8aae97b7149c3b84bd99386272455a4bd79056064a5eac9e914fa0f6415886fe92c72bdc4b1893312fa252427c806501da07343658aee97a70c244854bd18dd2220a5e7c329071d2f364158316979711ec24e4bc9854e2f1e37481b4978b06d4374848e978716ac5e0c30900252efe4858bbd861223f256ac9cd1392225c48c893d158a109456a8377155e1fd42fe8bbb0b892b6649a89370a9a225c2fe8ad89777220426b4bb981e20bb4561868708e617f426b83ed0a9a05cc49e89c1112e2ad4564c8af03ed2ba625d8ae90f4205845644ae995d205cc0fb8bb79382271c55a4aa78f6e2a045428aa7175619fc4cd89a117692a9e30183f5043214a413f8337154d2ed61cd828b15422ece13f833697632eac33f4baf843209fc19b83af069a136c44487b711da2a045d6c3f50a520e6a5d5c8d30bcd2a86550815095472a8c04d4ba98e9a2b22561c0ad15852b1e3e28ac6974f02444364ba58b0209d25d1c6db07cd2e8625b81aa973f0ccc0174b9d91c617da5cdc2e90e912e66237815c972f207c29b4b9584461a125c9c3a301552e4643d8598971f0a3c37c4b8d880e041a5c5c34500812e2645585c0970f0b043904b85887604ba5c1c7f10a0d2e060f9865296ff0dcc0374b7d81ae1e1a5bdc4a1032d2de6190801696ef23c43034b7585e61d625b9c8290a892dc61198696956311d45584b6f82c62ac25b6c53d15612dae1168ab096d31a345584b6795620e1c2aa4b65956202342aa4a3d947a2ac25b1c4b315612d860d38ab096bf0cbc5584b5d80562ac25adc8df15612d662f98ab096af0b9c5584b5588da2ac25a9c15b15612d4612e8ab095672ac43608ab2969f2ac40ca8ab2969b2ac418f8ab296972ac44778ab296932ac43028ab2968f2ac43ab8ab2968b2ac433b855496872ac41c985549683176c0364b3f909a2ac259ec55b15612cee12d8ab09673176c3e14b378bb6135259ac5db083a0c3a599c62715652cc61a58ab2965f011c5594b2d91622aca595c5c915652ca61648ab2964f2acc018824e92fb25f45594b25956617e41274b2390fa2aca590c59b15652c7e1488ab2963b1bec5594b1b88122aca58cc10915652c5e3e08ab2962b134c5594b13868e2aca588cab10c122aca587cab105ea2aca586c75b15652c2e559847915612c26559869915612c1e55883b515652c16559829f15612c0e55988b915612c065598229049d2bfe5598689049d25864b08ab295fb2acc11f8ab095f70efc5594af9817a2aca57bc89515652bd62d78ab295e70ab45594af18e1a2aca577c5db03412af655e810c95db1bd412c4aa5954a2a844698035098609fc145821902a2179c5554ad585da27344e489c315a61a1c44b84d712322b142e28ad50849) (ReplayFast.packedGroup 6 0x4740b98061184a2ff4291854d04ee2b54457840f1856273c66687ed0d721d043794c2b98562c6c44386a698570fa45928b790c7d2b364e1890f159a273c1f6817299bb2e7c43349b1973203645f68b3102512b665068ad8993b32741ca4ad995b2273c666864d007e165c23584b10116175c4fd8bb9057e0aac52c87b7154209fc65487650076120c44988c30cda1e7c3a380a5037a1fb428182091066326c2c583f5151613f4151833b17b207dc4e689c91362273c66681bd0fda140c64d83f5072a27d45ec81f7139a27245d5873d0a52077c41f839b0b4612b446c877d0d72027c35f8cdb091a0f0c5bc80af0b4204740b98061184a2ff4291810d0a9a09dc66e8ad50b6222bc406840f0d4e038c57a81a912b216424d8c67f1336205c170839b0efa027c35c85290d7e336c230848d082e20fc1e18b79015e168408e817300c23094291810d04ee337456a85b1115e203420789b101c61a9a56cc9cf199a193401f859708d612c404585d713f62ee415f82ab14b21edc550827f19521d9401d84831126230c336879f0e8e0294104883319360fd452a8ae50c562a2c27e82a306762b6455c8c2b0cfd2ae65d58ab90a520e6c4ce898f18d9336e5228a3f02522cfc5b6842c95730e545228a3f17561cf4294862307362c9c5f68b11166204a459f842c9857326c1fa8a590f6e2954572862b13ea273c4e689c9133626841cd828b0efa14a419b84610d2220fc379852502e62ff42a6856316f200b256cc9cf199a193401f859708d612c404585d713f62ee415f82ab14b21edc550827f19521d9401d84831126230c336879f0e8e0294104883319360fd454584fd05460cec4fa8a45147e27344e485a30e52105c1cd81290a522acc2308bab172e20fc33f877d02e62ff42a6856316f223825dcc9f5139e267c1cd8ccd0c9a00fc2cb846b0962022c2eb89a30efa19fc5dc8bab106614a41fa8c9a977327ec4fc89f70e160aac46182bf0cda25040b9879f0a9a1d1c0528bfc959f2e4c5228a3f022a2db438d4cb387be32cc56787b6955f15741824cd7934a268c4cf8cd695872b0c1214ba993c2278c2894ce9930e2bfc5848ce895a703c417683a7021a2b4c5d482ed074e043455787f51382271c4e58bb9138e270455a81f7139624dc44b88af05da2b641d384d918552ee655a8ac5112e090c0fb88af0b4230aa5d4c17307da11cc5d488810a9a2b1c49a86a70b42090a568c0f105da0e9c0868a0515a227040b98a05140628044fd83ed17722ea455c4ad195ae2b42570c9cf04b22b84082899f13461a0466d8cd915c5336e66d85f09803034c6004b9197221de46064cef92920732676c98312fe2644244844099d722bc2854ce98ed22c1c0c58aef08c609a2673c70b11852b7656e877d181603c2672c66d0f3d2a8e551828a97f302943368bf899a716b41ad852107c617c43408a871236096408281730a062fa432684cf014a1d1c3cf866d1186224c15f8add19a61df2671c3ff160e1642660cb7d1981338634886f299bf24e449f8acb01e219c446684f5018620dc069877c99bb010c21f8133158a0d2444b4adf8a1e0f7c17d80bb03aa051413880290a6a1ef437a868104b217c456f8cdb87c6120c29085ad06b5243e06e83dd0f1e1f5c4878a9e99b3261466bcbaf18df2afc5d84ae1939e295c647825905f6041434085f107c614841ad85ad077a120c15f8c3f15c12aae5558c6e99ab133c0f54cd38d7e09dc62fc48d1827304c29149d5971222fc4ea84e695970bb444086870bfa2b2a654cca918be2b7a668ca43147e29f42b386fe9767140c0de80a50e8e1e7c33688c311260afc56dc9a515b62ecc1454ccf837a140a666c9c317d205ca56bca05140628044fd82ed155e2b643fa8243158a1a1c56b88969997018c5848734955b2a1c5418aa184322a845d58aac9817034c6054cc998061df2663c4110639331650e8a1b138227e44fa866103fe17745b8845695a72b0c23980f107da2abc0b987f51382271c4e58ac51772252c5694cc380b616140ff4cc18e462ada65fc3c7169e20ea65ec6ed0aae03f265dca3116e6170c21489e90b0a2e246588bc302f132e63f686b8996f08642c54cb582ae1cec41e4cb387be2a9c52981b8996328fc52081ce995f0a8c4808a5c995b05244374cab970628f419a848698470c243b74aed857e30bc0ea814504e200a429a87bd15da1a045758c22957f29fc542839b157e0a2a625c911189532a64c2828a994f0fb45d4854c97e72fcc5a84ca5804a156445f4c7598ea266c5d74c7982ae31e261fca890f6e136c61f83ae98670f0c619830099470ca40534c3f950e30fc4cd899d0cfe0a2c5d58c0f866e086413f4c3f987e303a650c7cd18352b96572819e993b118464e4c9f87ea0e5464ec5290e7a2ab264dca590f6e29540cf8985051623b40dc8889193318ac0fe4c978cda03aa4d3c2810012269a64ac7930905324e53a8a790a25324651f8a410c6931d663783af069a136c44487b718ea0a2a647ca5707be2a9c0dc4c8d9726241a645c8ed0161322623d8188990f10e435c4c8595be120a614c52118520962641cba30ce9320629086d703cd30ee61d87b698ff1df435f848c98fb027c1cd8aa10b1531ee19a805e98f30a1c0284c7795c6120a63ac8ed150a31ce1fa867f18e31cf41ca4c6f88c2))) (q (ReplayFast.packedGroup 6 0x2b9440e810499ab096435c8cd51805309e12c8c27020937fe2a680f10bf937f6019854c9bf70e6c04f85290dcd315e62b839a98e3027c33f8c710dcd32de65b809e985f30bc27684329bf318e42194c5b80d6316c6334c998f6e32640dc4aa58f6e1bcc55284da987b30f43db4df78f6e012403d4df58ff606e2553caa7037137ce01d83df0c1d2fa601d87930ec9321e5f48c8695df196c1f08aee9be3196c4744def89ee03845774ded89ee0872545c11b0e322a2a52ec11b09362972517c11b07ee28ba6f5c11b0b4937a608d89089bcf10440c88a5c9bcb104407c8a2e966b104434d8b349bc7104428f4de188220b2a6efc4110c81377620883a49bb710441d54dd986120c6c52e491b861215a448d4dd7861202dc59a4dd586121ad2586c0bf0f122c32677c0bf054a33ba6e9c0bf04d22bba6e8c0bf03ad2fb6435842f17d9373e43585b296a312640f78b50940f12642408a069b9b12640b38b349b9712643724dc9893205626e3c4990449371624c88b698bf0ca400f8c5e9b870ca427e8a8a9b830ca43518a069b7f0ca4362891a9b7b0ca40ce4dbb865203326dcc3290bd936de19484229b6b0ca41ce4db38652232a4a3c58f040a251a6d8c58f0fa536be27f851b128d36b627f81e517d936ae27f87d119dd36a627f879515dd369e35382270529369635383a7081d368e3538881158d243e44b85b1069204ca675c8970b6233ac4874da18dd21f945454d9f8dd2004452e4d9d8dd2213c5a84d9b8dd2131c5174d998dd208ec5034d978dd216a459a4d958dd20f326c9c6e902d52ff64868bfc9b231c745f64d8f8fce2fb26c6c12517d9362e3248bec9b13188c5f64d87856a2c32615c7df1855361620f8cee9b071c1c6774d8189ca33ba6bfc4f919dd35f60a089469af7112c4a34d7989522bba6bbc06515dd35d60908a8a9ae70ae45454d7188562a2a6b7c0a1020535b63bf8a5c9ad715845a84d6986e22d426b3c7ad145d35960b78a069ac720c45034d6180e6246a6afc547166935763aa88889ab722d432e4d59833e20ca6abc747014935561ea83049aa71e0c2464d5181e20bb26a7c3a702192ba64668ae8958310fc5604d4d8fea2b061bb8ac097e72e4c5f98122994b2e246524cbd96ee32f263dcb9d18f5352e5ce805e971b2e3413c4d49971a0fba6a3cb8d0dc135165bb88769a872e5c11a4d4196f218025bfcb7f0f7d34fe5bf84d09a7b2ddc3764d3b974a117269ccb93085934de5d286ac9a6b2e4c38d4d339726048a698cb93057534be5bb8088972b2e543cc4d2d972a0392695cb8906ad34a65c488be9a4f2e240e74d2597120142691cb8909cd246e48d83da9a432e944674d1f943e02ca68ecb7f0261346e5d285529a332e940634d1796f223aa68acb790ea5344e5bc82ee9a232e744704d0f96ee03f2686cb770509342e5ce81a89a132e7425a4d07973a0cc2682cba505ad340e5d285e29a032e240434cff9712219267ecb89040d33ee588875099f32e9c1a84cf7974e18ba67acb9d0be933ce5ce802c99e32e2428e4c0d971219a2636c9870ed130ae4a5875e95ab2dcc2284bfd93561baa66dcb8d104526b65c6822a95732e343454ae396e605e262fc9ab11ad33be4be8cee99232e246484cb1971232c255bcb7d156d2ace5c98ab2997f2e9465f4b4193da2d02577caff15dd2fb65938bec99972e946654ce396ee338a660ca39198131764c28c5c9937326c1ae4c3597120e440ba886495af04a4403879e959f2cf45674acb958a135c4e78acb04ee05ca55dcb7f0ded2a7e5bf8404993b302c326877d037a133c2818c9d153e2aec35f81f7021a123456b83c3186a05ca5edcb4316fa07d45ed4bbd977a1dba55dc77d15761afc62f86de991f323c17d85ad077a120c15f8c3f15c52f8e184868297ff10cc3cf86390cd9245606f80e301f9243e2b5826107ba243c48a891117fd243e5f1890e995b1aac389835f19592b960148271155b0514659c1d5185f30bc05d82fb196609fc55683df15ca143a601cc030ef926c617d83bc98171df46058ad09757175c612c08b15db12c4664c46b0b2e319e633836d19912b7e0958be997d22b7c66b8aec95cb335c15f4be9987e2b7a633c03f0c9a0d04633491d923a193426789cd04b1247648e89bf17d124764e5817298cf333412c4aab8c062aac1fa4a9f97b20962564cac918ce2a7a564c9c904b12a7e54f89bd17d12a7e4e3817295832b0454f4cdf9952337c26b4ca999522b2448e8911154132a648c8c9b112d2a864648ab4993b273c12c4ccd939e333264dcc9b193a032c401830e993b32743ba8745019532760008819061d326e64d8c9d000214c41874c9d8eea0b940654c9b8196050c1874bb9974a0922562cbd903ee27344e485c5115e1fd4562889695b32b643478ad9139e3334326803f0b2e11ac258808b0bae27ec5dc82bf055620cc64d83f5193a188c186889f14b21edc550827f1952120c44988c30cda1e7c3a380a5037a1fb4281839f0412162c52a8ae50c562a2c27e82a3067627d45ec81f7139a272435c8c25139e33340de87ed0d72326c1fa8a590f6e2954572862b175614a41cd899d05160cdc3488b25148a28fc37981a5131e26c455c89ad076604a466d8ab3013e2e5c1a98b1d08ba21e40354c258cfe2684145877d066e1afc348848d0786) (q (ReplayFast.packedGroup 6 0x2acc7708e671cba355c46a807f19ca396c7198df89dc32e5c51f8a45156625244fd8ac5139e30c46728d57037a140c63f8c131c0e2b2c6a78da511aa01fc6128e3317b224f44e6890f15463b7464c897b188d333e73880e31cba36946188e0719ca304c6ab8ccf18fd39c6575835b199a2bb456b8e71186138ce5b68a2b867630dc07d8de918ca0fec5b289cd16ba2a5c13d87a515b214547138a2b1c652a5e5ae8ed517722a5c28a8ad89dbf3b7452a8df517d13b766668ce7175633947384edb96de34e276cc4891aed38ce5a88b031c6532666ac8a5514b2326276bc2171c193b565228a411a593b4e58f89609da327fc4fe8d969d9f2bd469e4ecd930a2afc2874ecb99ae143a764c97512f23ae46194ec78b4612b46c44ec596c23832761ca73187629f45da4ec188a6385a75fc9f913ee2cd271bcda51c6e2b1a75ec80f1c193aee49d8941188a2b0a75ccc8718fd370e5008dc29c7b2a0c6b14eb79aa23adc6758bbb1b4a37fc42b8e3c9d6f38146538da313ea215c5614eb583ea1fcc6d289c49d67316c67285ad18620d6c64e8c2118393ac66228ac29d5f128c3ec82571a4e2acc3778c5097f7381465389f51585319e633800f09122fea756c2d51575391e7038e469d473a8c55b4eab98d630f2754cce5192e03fc62d4ea78ac6341a752cb1b1a1d3a8e6df830a9d43286c4e0887f0c42384c7068293166d354e5dd8d5318263a7c4fa8c449d3f381c5f04e9d9bfa2f8274ace071d293a6e5188e9996c2274a74bcca71c0a24d45614e95958e3a346d14e93946a2d845ed4e919a9e239c6fe893518053a3e48989171192382a746c93518892eae6738bab19ca355c64e4e8b8f6a38a2744c54317d93a1e5ef8ae89d0b2ccc7144e8392622bec6bb4c8f8b5a323c66b8c769d03287c50d80f5153d39fe1958d88993f118464f4e7d94ae39ee5538df29cf3354473bcbdf181133ae4e08ca919d6244c48b8e0a9ceb2fa452b8df49ce7356452b8a5b19312b764e08ce71756339456e8e719aae399a5cac6ef172939be6138ac515c2394c473893b1c0227d472e4d5b9cd626944d1899f1ab630f46598a81150a315a735ce3b134a31aa736ce5311ce250c4a0893b1cda39ac6754e6d9c0e250449d8e469cd7369470089f51bf9391e6d18ac713ea3112734c98312fe26442204e45928625047228e69127627d456189fd128638147228e469cd333ac6534e67837a31a42818e65982a3902731cac519d6367a730cc47181e39367268bb49cbf24ec5618e53128625046fe8be1158a33ac6138c450a06305272ece53128237f46d18da5188a2b14727cc13184e393a72dc9a3133e396665b8c7d1c9b29fc5d84ceb9396391a72bcc8718fe304c4a0893b177639146048bdf19722b8471fce3f188939567298943128224ec72a8e57128624ec4fe89f5038a13646758e49190e392c5f04e578b4208bc6fe8be11389395672989411276395472988e7128624ec4fe89f5021e38046754e559caa368c5578943128227dc72b8c1318fe140c6438ae1015e32b47268cea9caf27dc4a08dff18122f7c6228ab115c202bc65c49c599d627142d885c5026527164df89c5156939566fe8ac69ca72abc36f8cad182639465708e4f8a0631fa726cdfd1b49392e60a8e069c93250c49d8ae1176e140c4878c7f1806304c36f88e69c8f2f9c5db4e459776250449d8d511c7a37fa721cb591c2539064a0893b159538fe7038e3d93ea2f8271dc9a3133e11845544e399c72250c4a0893b1c0e31144ff89fd13ea2a845f08be69c73250c49d8bbb158638de4fc89f717ce2a82558c6df128237f46a7894319d6243c5dd8bb718892e4e5c98b7715612b0602e84250fae225c2d882270dfa18945604d4d80ba10943eb889706923532636c05d084a1f5c2d88043158131e621e8b8918f12c06580865b001a31b261cc9a9023621d461c4e35960602fc3e585cc9a3f12644138d1e9c670ca41d88d1e9c632c0427f861318d938be4d486e907f230e267dc6e90bfe33ea716c6e90d26347a715cb01031631b2714cb0102fe31b2713c9a9050630e2712c9a9013a30e2711c9a90b1a30e2676c673126233b25ebca3916fa2d844f48b4316e6170c214879d17ae092a65acb4316fa10f465a4e2193de2dd41464e1f93de2dd42ca4e1d970e29040aa496192c22df41b04e1b92fe2e6423b4e199702024a592cb25170618fa70bcb83147a121a70acb8103b130165d08c049c272d0c5be877097eb2df45fa4e1196862df441e49d396fa2d0c4e94e0f96fa2d0c1254e0d96fa2d0c2484b8b94862e2c526869e9c17017421287d70b8a35325a0cafd0dd2192c5a04e0995fa14045a04c4b9306312a56fc77d031a2b7c2ae861a98031df4600818c955f1df456f8aae982f0c0460b835f08b12ba61808ae9018613d2622c173188a1532653cca702e532b665681729c0f05cc13b82ec9c0b05cc1f684729c0706343c1876c9c03090c353853b081d2b1e12186a70d0e2b1a601c2430a760432645c28b19161bca607cc0f051532ce14582f10531309615f8433184a224c02b4c2d857e00ec61683bc93630afc1ef89b0986330c415f4bab97560aac15f4c598252079c6598c58999304a40f38cc9100e03aa576caed041204a2621c1291966310a556caad0afa079a64bc1e7192e3322572c25900d6) (ReplayFast.packedGroup 6 0x2a92725c5431ded3c4629f84131e05355656289cf1c0e39940e28da49b93333c64289850b5a0d6c6108dc9190a16b41ad8c21199e35545238f111aaa2e645238ccf199a2b144e78a0f038a28540878e4b190a3b7464c8f0b1862321c4c08adb1cd620fc67986d1188d392e6728d57037a140c65c8e4b1aae33347338c85172e217c46a8eb3184a2b9c0408c411aae06f42818acd1e26170c7874f13948228fc2148d269e23397c7328c31182633946ab81bd0a0631fa6e4cedf02ca104c72f8e6518263ae463f8503037a355c6728c3119b2387a598c3b31662362270fcedd193225e46234ef795e224cc6bf4e6f932a362277ecaf303b53bee44f8ef91df637f45f08efd164a259c5838d7e9e1f25c463f8c329aab32142d6835b18422e5c5228a3f1aaa06f46ab8ce51e1e280450781c5142a30c473780e311aa39c477b8df89e1f35540de8d5719ca32142d6835b18423b7464c898518d6333c72f8c3115062a1c64f89cf1aaa06f46ab8ce5190a333c2d6835b1842397c6188aaf195a2a1c5418a491e163b7464c898518d62e5c5628a45147e270c7878be11bfa387c6aa81bd1aae33946428ccf0b5a0d6c6108e5f1862261466c8e6518263b7464c899b1daa08bc75c8979188d387e5d88bad1c3e321c1178f0301c6235403f8ad71bf2372465b4e1f950e2a0c2d18efa9dab273c6728c850b5a0d6c6108e5f18622abc6568a8314923b7464c898518d62e5c5628a45147e270c78180e311aa01fc56b8df918fa372655983fb0676372461b8ed515ce09ec70f4f0f939e35540de8d5719ca321466785ad06b6308472f8c31155e32b47858edd193226146358ac51dfe321c1178f0315e23c0277fc89f150e2a0c77c8efe99b32a1c5418f0d9e0a303a6aacc85199e140c7858ce51aae273c2818d55195a32146678b97158a273452289c9147e3274786810f045e3c0c0718e711566281c1fd4f0d8a06273c6428ac51e1a283c0e28a1519b2392a786cc9d190a33347338b9d199e2e5c52089cd148a272451f8d631b8231040d8833b1a822acc0858e7109563acc2148d269e0b3c145da4e65958a2eec4e78f089e173c2c5008e6518613c2e5628bbb139e31fc6098f09988a24d474f4f0798fa32dc782c99b17613c0e4738e011b4a24d46fe4f019266222c6bf4eff9dfa2c944b38b07111635fa77ecef9107e24cc4458d7f19e62c2c4dd8bb112d23b1c5d64efb9df220fc44f8cf30ac6257c5d88b25175a25a45848d889df312b41708d2397622eb2725ce4b1b4933666668e67193a2e5c5228a3f01c623547388c251def2acc5738ef3986e0cea667c9fb129228346678ef3075a0a5c77b8c131d723b9c41f8cd914b225e45524cd9990a3b7c66c8edd1932355c6728c31130225fc56d8cf30da2311a66cc1bd0a0631fa779cccf13f633345628ef3139e2abc65689f513f629647038c131d7237f44a08c7f0a0606f46ab8ce5186232144bc8aa49de7353c5d189771972395c0de8d5719ca30c47798c849def333456289cf14b239047038acb1b4a3bdc7208aeb06b630845cb8ccd14b2038c42f807f1dea3acc60e8c85037a30ec65c8aab16363bac44f883f19b22c9277bcedf14aa30c46728d57037a32e44bc8aa49deb2bac1ad8ccd14b2291451f8ef5190a30ec4c28aa31dee348c1538bc715662b5c6ab81bd197225e45524ef59c8233345668a41148a28fc6188e7119ca2acc6ab87b1037a31042818cb918fe25c461984291de93bde5668a590f3a3b245524ef58b86349a691ca41147e34ac2068d2297932f246934ef394b225ec5524ef198aa383a773cedd193239ac7734eef88c212b41708aa89ddb38bc2478d1899b33bac64283e912be33cc2d18cd89dd7321425682e119b13ba64e788e7155e32b2773c9fb14b22aac61d8c7f190a140c5fecc3117f32fe40de4cc99826381a5d1c9cd17b2270c636c90f1226245c48c8c6c9dc3191461089cf139a29145ec89c31c0e2b2c6a7893d127e243c4968ee5183a3b843d88c1b152e35340df8ad4952f003c7414ee5925a24fc49e864515aa06fc0ed8a2b95e63b62770c7d919613b8e66685031dc632e2713ce0718fe304a771c949139e27345ec8c7f1826381c5658d4f127a25dc4874ccf941228344a489fb139e27345ec868f0b4202bc6678cd71dc6389c52a8c3119ca355c0de850318fe304c7038acb1a9e24f44878a591dc1389e52c8c3b13f62bac4a48b97139e27345228a3f17b2235403f89851546389c5598b6d145637e46728d57037a140c63f8c131c0e2b2c6a7893d1dc2243a713ca59187601fc5518b5d181e2354071885f155627ec575835b12922e5c56b8aed1aae316c6fc81bd0a0631fc6098acb1466389c52c8c3b15562c445b48bb50b46265473f8aa49c4f2ef456c8bb10a2a29f42b18e271c4638bc6248c23196218447728a9708b6385c1d08ba319922a945c0805317f92ef65198b5d0f4a15d45dc8bbd1d8138ce7198ab29dc7273c5628da5155e32b44fa8dfd11ce369c7714a5594aa39ea771cbd9139a24f4771890e9dcb296461d8aab107e2a5c3d28bb10ac633cc2338aa4996331046ee8a41147e270c6588b399a460a4c59c4ee394b23b864bd8aa4999f27ec575835b184227d456289cf190a3b7c4c28ccf1dba326463589fb15d60d6c61089f5172e33344e78a45147e)))) (q (q (ReplayFast.packedGroup 6 0x387e4c28e1f037a140c5de893b199e32746188dc91dd23c5c76f8f1f12922e3c25e8c97189231fc6094c49972e29045218e651aaa283c50a8a1111aa351c612821318922b9a70fcbbd1276333c6ab8ce51862336470f4ee9999e3c7c5de89491276104c7328c1318fe140c0de8d5719ca30c466c8e1e999f3c5c6424f119e363c445624f1f977a24dc4e68bd91e3e333c0de8503199225dc4874cc9939e353c63f8cc8999f24d449b893b1e3627345ec8d5719ca30c45008dfd1a9e25dc4874f1f9e3e32125decdc91e36239c5628bbd1806333c4c28ee91dea32142d6835b184232ec7388e56997737245de8f1b11ce300c6678ac5139e3a7c60989851dd23bd465d8bbd1e36239c6018ccf130a3ba40b28c87167132ee76f8cbb1dea321476e8c99130a30c466c8525188d32ee6728d57037a140c63f4e71821e397a77acac5139e3a7c6098a5919ae30fc63f8eb90a062a940b281bd1aae3394618852514a93ba678d88e7177a300c6678ac5139e3a7c6e48edd193233346358f17190a16b41ad8c211dd23bd47338e5f038a104c5578e011dbe038c03f88051ce2396c60e8971182e138465d4ef59dd23c5c6428ac5139e2ef474f8c13186233946ab81bd0a0631fa59ccbbd158a273c74f8c7f18253ba666c8e1e977b27ec6668ac5177a32147748bbd190a28344fd8dc916720eb414b8edf100a3bd456d8e1e9deb30c47598ce51de93ba67748ccf015e32e472b8bfc9deb355c0de850318fe304c77a4bbd93f637246668a5919ae2ef452c897915492ef67748ccf075a02bc65c81bd1aae33946188a550a4a2a9277acb83172e2b144e78e071b4a038c03f8ef49dd3273c6a78e0718262e5c52c89fb13ea28345048ee9155e3ae4656868f0b4237f46d3894118fe140c0de8d5719ca30c4642898514aa30ec07188d500fe38cc5514ccf958a273c6e48b391746333c74f8c13177a3c946428ccf172e355c6728f0b190e3c9c4068ede9e4f355c67285ad06b630845c78701104a0cd472f8c31148e29246a584f3196208547594f25958a273c6678e9f1826335c61f8c7f1d72140c0de8d5719ca30c4791880d14a93c8e575835b18422e3c5cb89cd13921c044128d631962085460e4ccf9e3a33346678c8513f62b146ab8ce51862395c347880d1dbd333e0de8cb90d1e203476f4e3393f62bac1ad8a45147e339456b8e331bf13c7652c814d15492ce678d88e71672300c4fd8f1b1a9e27d46fe8941139e381c6098c7f0a0606f46ab8ce51862321452c897915492ce64bb8ba29b8f284450a8d5718422e3c5208a43147e270c10a880d01e6307452a8c810f8e351c0a582131b8e313c59c8d269b93372478e8f21139e353c7038c1318fe140c0de8d5719ca3c6c66789351a9e37f4500893b1862321478f8f1c9e4325dc5d14f1f94b225e45524ccf999e3c746e48f1b11ce300c4bb8ba29ca7335c61f8c309e37273c5578cac9e2b355c6188ce49e3b3c7478a8c13177b06f42818c7e9e3b3b7464c8ccf130a31ac78a8c131e3220fc5cb8ac51aae339478e8f1518263ae46e48d57177a2e8c78d8c849e3b16b47858f1d06b6321c4c0893b12fe335c7298c2111ce397c5098a0f142a13643808e011dbe235403f8cf31bf2396c5d38ae716ba19946448a331c2d3c766ab8ce5199e37244c289cf1862280466c8aaf195a239c78e89cf155e32b476e8c991b9224d46fe8d4f174625ec6234f1d98062e8c76e8c9912f6311a78dca5912f62a92668ca5912f62a925dec9cf199e26146428aaf195a239c61f8aeb06b6296461d8ce5172e291451f8d4f180624d46fe8a13141e285426c87011b4e295407188d500fe2b5c6fc8aa315ce2d745b68a33177a19942bb8c89178e368470b8a911565281e233832b0f3639626edcedd193225ec6234acf92ce2b5278ccedd193229645558e6b187631fc6428503037a355c6728c311e272a0c5438c9e9e2b3b7464c8dc9139e381c6a78ba31e2a333c7328a0115d60d6c6e489cf1c0e353c5d18a15141e2b1474f8e41130a2e5c6668acd14b2291451f896912e625ec7898f0111162c2c57e8af915e2369426c8eb9190e32e461981bd1aae339456b8f0b190a30ec78c8acf15662a8c2b3872d1b122ed278acaab12f6311a78ccd5719ca2d7c1ad8c21172e0fec19d8c19186e34bc57388ad1e313c4e52c8f13154a3212789ca01199a29646188ce51aae06f465c8701154a3b7a6e4c985139e372452c8c3b155e32b461f8aeb06b6335c6678ac51e262ed478a8c1318fe140c0de8d5719ca30c46ed8dc914b225e45524ddb9d72043c11781651e0629540718ad713d2355c6728aeb06b630845cb89cd148a272451f856715661ec41fd833b1bb6281c61b8cd1141e28542148ae71e33307416e8df89e2f29644bc8aa497ab27344e48a43147e104c5ea8ddb1ac53c5652c8c3b15562b144e78e9f1cca3554209810f1e2a25e45524f1595e233346438cb9037a355c6728f0b1e022952789ca591b9230ec6078aab187e335c667899b17623c4c5528f15131e304c6668ac5139e3a7c7328413021e321c65c81bd1aae33947858a55016a2cbc73f4f15939e2abc6568aeb06b62e5c56289cd139231fc75c8503021e08bc0b281bd1aca3c0c6ab8de919ca30c452a80e311aa01fc56b8df915462db43d28b5d0aea2ee2789ca5912f2) (q (ReplayFast.packedGroup 6 0x6f42818cc91e423c2a793caf90d2a35fa771c9c3126a333c78d8dfd1a9e2e8c49a89cf158a2eec622897b182624ec7718d57037a140c63f491f923e076a771cedd193226146728c3119b2311a4e1cccf177a3b7464c8ac5139e270c5d18ee3140227d474f8c13130a31ac6e38f19107e3c9c66789c312ee2e8a793cf271dbe20347748c3119ca355c0de850318fd376e20b8c8c9dc7333c4e18ba3125a2ef478d8edd19322b144e78ee3101a376c66789c312ee2e8a6edcf0b1bb620344968bbd158a273c52c868f0b423b7c61d8e53155633940ef8d57037a140c63f8c131c0e2b2c6d2893d127e38ca6edce9f17c2304c6fe8985127a24fc6358dc71e323b7c0ef88251e0638ce671817103b62bcc47b8d769deb27ec77a4ee39dc6355c0de850318fe333c4e18ba31c662ef456289cf1826381c74f8acb0b4236946688aab1dba32644bd8c469dc7333c4e18ba31c663b8c5de8edd193233945608985182631ac78c883f1dd230c466c8dda9dd326044bf8d0a9dc72ef478d8edd19322b144e78ee3177a3c6c76e8c99158a394c56089851dbe304c63588250d1e3c647818be10c8a077c7748dfc9dc733946ab81bd0a063b8c4c28edf18d620943478f031d3e2f846098dfd1e32334632281df1dd13b8e5de8ac5139e296461d8aab0c8a077c63f8c131c0e3a7c56585a11dc538ce66789c3174625dc7854ac1958a273c7208e9f13f630c2785cccd158a321c65c8e57037a355c6728c3113f63c2a6e3ce531b8e31fa4e1cf1b11ce273c6a78c031c0e27ec4fa8c131bfa3bd64a08f229b932c7c6874c4995e23c02667cccf189224d46e48c8514b230ec5558f1b11ce2e8c6a78cc91bfa321c38084d914aa369c5788f00999f321452c897b1549324670b8bbf1dad312678d88e7189227d46018c911745312678d88e71892333c52a8ef5101a28245068dc9177a3c6c47389cf1746353c7038dfd18263ae42d08da7190a273c5d18d4f1c0e304c63f8503037a30fc575835b18420e4460e8c85130a273c5d18d4f1c0e304c63f8503037a355c672893f127a296461d8aab03be30fc5758f1b11ce27344e18ce302e21d9c5608df915e624c46878d771646003c55185cf1c653bd65048a0d199e29546e48c85177a3c6c47389cf1dea353c7038dfd18263ae42d08da719a232146098c7f0a0606f46ab8c3f15d60d6c6108a5918762aac78b8c1d1dca24fc49e8a59190a30ec555883f03be261478d88e7139a270c671895902e21d9c6858ac1082e2bcc7198ee09deb2e8c6428a5912f62a92624cc03174631246424c91990a29644bd8aa49de33bc46484c4994b225ec5524f1f96163432770cee11a1d3b966728a59190a30ec555883f130a303c61f8aeb1dc93c5e49f893d03be3c6c47389cd13863b545608ae795e632c64988ed89dab05c46714ee196462a8a772cee50ac60f5c5d88df9157e173c2d18aa311b233d2772ca59190a30ec555883f187e2bac1ad8985181e342c68885a3082e2afc56b8bb109c2205c5514ee39b4a3ba6567895519c5334652c897b1549333e52c8c851e36239c6678dc919a2273c3478eb91826381c6a78ba31dd23212668ccd11b92321461f8aeb06b6308452c8c3b1556077c4c28bbd158a273c50688870d1e3b8c75c81bd1826355c7038acb19ca353c6d28ba31dca3b8476a8c1c99a3321478d88e7180633445d14ccf98062e8c4bd8aa497b305c40ed4f27958a273c4fa87011d3e3ae46094ed586a6112420d8ad71bf22a8c57a87671646343278ecbb10b462afa6e4ca591c3e3212774ca59029a2a9270fc97915492ef66668bbd1276387c7748dc917f2261478e8ee91c3e2ef44a48a449e3b3b7464c8c6b177a25247328c131e323c746e48ee91c3e2ef44a4893b1e362b146ab8ce51e1630c47298c87148e3b7c1178ed51c963c0a78ec1bd0a0631fa5fcca01021e2fe26e4cee91c3e2ef44a48dc914b232145228a550a4a2a92522c16508263ae46098e649dd326145de893b1b923ba45228f1d18263c9c6098935126e3c6c4e68bd91bfa353c4878ccf037a140c63f4f1d948a3ba470f8bbd129224ec6e48b8f172e333456289cf1c0e39946a78a01141e28546188ce51aae06f465c84d91b4a3c7476f880511aa3acc6128cb101022b9a793ca011e4730c463f8dc799ca371c2814ccf9aae3394729880d1dbd3c7649b8bd9139a3c744874a459dd23b7464c8c6b1c3e2ef44a48935126e24ec6e48b8f172e3c6c6668ac5139a291451f8bd9199e39946fe8c131a9e3c64487892b1e46355c7938ce5190e3c2a791c1bd193a32e461888251e062bc46bf8b99042a3acc65887b115661a545764ccf94021c045fccc3117f232e26e3cd5703793ba670f8bbd126a24dc6e48b8f172e3c6c47389cd14b2291451f8bd9190a30fc61d8aeb15560d6c6108ee9190a30fc70f8bbd129224d46e48f1b1b8e304c63f8eb90a061c040de8dfd1e46333a6e3cc85187e2bac1ad8e1f177a252449b8dc9172e33344e789cd17b2381c7328d4f0e02243c65c8dc703793ba652a880501523ba46098c7f1d72140c0de8d57183a339478b8a0f142a136465887b101022b9c6fc85e9102a23545518ad71b4e2db44878d3512562bf46bf4f179e3627345ec8dfd1a9e20344874ee99b922ef449b89cf139a2f647038d4f101a243a667cd4f1745) (ReplayFast.packedGroup 6 0x30246ff8bba9dcb2eb40108cb6939b24f44e64f1794d63012719cc69123f31bc6758e791b4931be6378da29e4324d46348e609747168455f4cc99a9e31a473c4e2d960638b24e4c0ff041e36fa73bce7717b127365ef8c091bfd2afe5f28bd89e3b2eec637ce771c093bae5188f1f8fe6149c55b49578fe62ada730cbe5194d3b9e5ef8ae895b30c0c6bb4d4994f229cc6cd4acd9192353277ac15318e531366598c4c95830a1c6df4acb9c0233ac7234bd9958635447028be119d53bc651a8b0f16322f6c6194bb39d1e2f9a791cc691579372648e8ac918d2337c5218dc9177624dc5ef890f18122ad44e08e049b9331a466f8a4313ea2f846a88e411811290e74789c495d72f947224e4198d22f7a562cb791df93b763668edc9d07003c7414b9b8de229564c98e2897ab0a6c6bf4a598e46383a5fcc9931d0935562d18b2911b236b2732cccb13662faa763caf709122bbc6c249a788ce0cac4d349bb8ae6205c688495f8702111c64f4f118bd62ed278dc3e519e936464ca8d909d133a246c14bc19782384a554c461034a1d045544e4d981e0b842568e4c9dbf303c2ba85151e093c2e5b48e2e977b168c6c44ccf84be342a6e3c5a3132a23646e34c85990a303a6e3cb291b113c665948f18990b09ac1008f049e4f24cc7934f198bd6362276ec83519fd33366078381088e3c1277ecefd199a304c76e8c99130a31ac78c8c851b8e333c5de8f0b02ca3b7c4a48f1b15e23c025decedd19323bf46668c13130a31ac78c81df177a3c445788ea49e233bf46428ccd1826371c4a48ccf1e22257c76f4d07816a263c6c4495f9dfa32146668c131dba32644c28c6b12be3c6441f889f177a3c044458b0b160e341c4bc8b25188e26ec4b48c0f1d8e3932666cc851dfa252449d8ccf177a3b7464c8ccd1cca35542098bf914b233be5788f0119de2aac3688c4694b3296476f89791549373e2148ae2990b29646428c3b1556261461f8efd1292333c6e78af11c963c045da8bd514a9373e6e78c1314b232145528efd1292333c78d89791d71373e52c8c8518762aac77e8949199e39946aa841315e23c0452a4cef96362bc449a888b1266360c6778dab1b9e2e6c43584549737023c1a1867d164a33d46838d0d137612f45cd88fb1c312e6e5cd898103e1257e49d8c7f0a0606f46ab8ce518622a0c4af4f1b9e362b14087822f1e053bf656289cf1dfa3a7c6098e411aae3b7464c8ac5139e3bf474f8c13130a2bac2d6835b1842333c5218f0b021e397c6728c3119b2311c5438a83177a31ac78c81df1e362f846fe88e7045e38046e48aaf182e2d6451d8dc71e463b7c41f852517663acc2e184291de21e745038bd89c8306f42818c7e947f29042928bd89483119c1958d2297b3344467a85630b46348a6e4c93f127a37246718af317b12ece49f893d03be3b5457381da94872bac56289cf1dfa3a7c6098edd1932290c5008979188e2ecc63f4a43930a16b41ad8c211cbe290c76e8c9919b22902521cc3119ca355c0de850318fd29064bc8c4692bf2a1c77c4f23958a273c77e8e9f1826261457585ad06b630846678edd193205942098f0b1cbe25e46238cd91e453bf657589fb1dba326477e895f0a4a29046098c4715b63c8a520c95f171e3bf41c884bd0a4a3b7464c8aeb199e0a5c5058a0d158a273c5208a43147e39047038acb15823acc6d28ef5192e311c55581df159a28d404a8ae30c32240c5e78bd11a921bfc3b08a7d15b1257e77e8aeb13f62ef44af8c131dce20fc7748c3119ca355c0de850318fd257e76e8c99130a3bf45758ccf015e3c2c14b8bbd12be0b8436884ad1cc1257e56289cf1c0e369458d8acb1c8229144af8b251a2225a41f4895701de15fc36c89a71bda168c78f8bec948b04646e7857f1a2233d42b185a3134d3bf65758ccf015e3c2c1d68a591dbe25e45524aeb95d63bf46428a59148a14945524a4594b232146678a55148a387e4bc8aa49dfb333c1d68a5515d6321452c85251549257e56289cf1c0e2b2c6d2895f16362c92566c93f127a333c5de8acd0b86338c61981711dfa3722575caeb14b2321461d8aab107e227c4c28c0f199e2ef478d88e7158a273c70f89f5021e104c74f8e0114aa304c75c8b1b1dd6344467a8b250b4626ec6374e1f95d629646428c3b155620fc0ef8985181e333c5de8f1b11ce2b1470f80af02ca2f847008a551bfa3c7455f8d0b12b2338a70fca59190a2b144e78e1f14b232144e68eb912f22a924e6cccf075a29545758a59190a30ec555883f03be26146078bbd158a273c6098e071596369478e8abf1a1625646714e1f9d3e304c70f8eb8957f32144c28a591876303c2d18abf1762119c5524aeb94b2321461d8aab107e30fc575835b130a303c6678bbd1e362b144e689c916ee14fc14b822f021607146aa8a5517c2358c6098dfd198e31fc75c85031dd606f46ab89e9146a3c745c784bd15c602546404f1d9a2233d42b18f1c9dc732ac68b49c399b2311a667cccf14b2270c49d8ee3140230c46728d57037a140c6648ba31e421c0448f880d029a2a9476f491f938624ec6678ee3140230c46728d57037a140c6648ba3158a273c63f8c131c0e3c8426c8da5177a3b7464c891f155625ec623491f927224dc32281df159e338c4b1891e9e433b8c4e1893b199e28046188ce51aae))) (q (q (ReplayFast.packedGroup 6 0x3c846374ee396b22ce45e98ee298df31bc6ab8ce51e8231bc6ab8ce51e5e16b41ad8c211222309c2818f3d1486349c4a08e5f18fe304c6228f611b4616844bb8cb89a4f31bc6ab8ce50b5a0d6c6108c2718622a0c4c28c9f1aae339461885031512339c6ac8df71e7a2444521897b1915387e5a78d329ec316b41ad8c21184e140c63f8e3b1c8a26944c1897f12622bcc7b089eb1222355c67285ad06b6308461385031e7a3cdc5b28f2f19ce25cc6198e1f14622d0c6ac8f330c4235246fb897b19153d8660e8215091237bc45989690881387e4bb8cb899a322a45ca4e2b87ae20546854ca19aae2b5c6108ca1183931be564891d1b622ecc55089111486312c6374c798772349463c8e1b804a35b2747cc61196a274c0128de6994b28c4293895717ee0ee4185862108b627240138ca4989731a4625897719a9256e4ad8e609897168473b499d9262003c57d8da89b6331a478e4c6f922231a46378997148631a46d88bdf181135d62448aee9b6331a44b98ac9123a265c5d98ab515d62eac64e8af31262244c6538bd91dce129c5b289eb1686149c5188db1168627ac5b28c3115e624c446280591b5237b45c28489001e32ec7598aed180210f44298b3f16aa384c3108d95178e35246d08b6f18e936c64b4897712f633545ac8db114622d0c4f58b651862244c5c288f70912003c5678eb315da100c7998853167e325c3108bf717a6116c6ca8bc71a920ee46ba8ca516de26726d8cd791bde2bbc6e98db1116600542978cbb1802312c1058b5914622d0c4f58b651ab21184799862117ee2f4c6a483b911fa368470b8515130a3a3c5918cb7191637da625ceb3042a2b3c20189551896351467184411612217c3668e1b13523d8c4e98b9f1c553d8e3108bd31a9235d2747c4a7197a35145cb8955194a2e3c56a4c759a66267669c851918a1265e6348f1c99af2ebc66b8c3f186233946ab891d159231a45ef8c091c0a2eec5d98aa1132e27d44ce8bd8932f335c61f8c3119ca355c6348bdf181238147908ac3132e2eec66f85a119aa0a5c4bb8a42933b2bdc4988d770d962de46bf4baf975e267463a499799ae30fc6188ce51aae24745648997150a31a45ef8c091c0a2eec6d18bb3154224c45798c3b15562b9c7598e8f13ea2f645bc8d7f0d9635da747c1df19ca355c564891d1c0a2eec5d98aa115e62ad46348cdf1d1e3c846538ac313d63d8c7738a310a4e10f46688a430dba10a45718bc11206004c5878b5916aa313c66a8c01194a1e442428b971a19265e66b8c3f186233946ab891d159231a466f8bdf181238145dd8da317662a844cb8e1f13ea2f647b08ea91a4e290a70fccd7187e30c46728d57159224746348bdf181238145dd8bb3156a2a8466f8f21194e2b0c5b289eb1ec22b9c7598f631dce2d0c5188527087a334452186dd08522f045718b59120633546a48e1e932f335c61f8c3119ca355c564891d18d22f7c6048e0517762ecc5508af315fe2ad41a68f5d14f229d45398c6b132e26644ce8baf15ce3acc7af89f507162f644be8d8716362c7c66a8ae914663ccc293896506f9349e6728d5718d22f7c60489f517b22bcc4988d770d963bdc42b810f19a936ee4818bc70c3236ec5c8cd39172234ca754caf3126215b46bb86cb1afd334621e8ae703be19145798931094e35dc65d8b8511ee30046688ad516aa2e5c2018e13192e3aa45fb845b0772349a7b1cce51aae31a466f8973148602bc4b88cd49ec3327c4d48bae92cb30441854f5f99ca355c564891d1c0a2eec5d98ab518d23c845618b6513d63d7c6728d57159224745d98aa115e62bfc58f89651b0d3d7e7738b431462149c21e8d9b0c4211143878f331c2619845aa8e149ebb180c61d4f5b96b2274a7acc297038a397a7abc1f904c63ac2710cbef17e236d66da8ca31c413d5606f80771d393d4e50c8a1d16ce392653e8d9a9d9f1b347674e71815e39c2558c9cb156227d47244f5196463d3a6eeca1b18c22ce46ee4f4f9a1e21246a24f4d950e2a0c64f8ce717d22a2461e898518d531c64d28c7119653d2e6288d309e932e5c672835b05ba12ac6fc8ad711522cf46974f478a4e384a7a2c5a109b23aea7a1c4d90b42397a7a0c5ad06b6308479f8c31140628145508bb31e7a309c2814bb3976624645f34f3f9c72304c63f8c270a053cf65dd8f3b127624d463f8c31182628046224dfb9b72328c6df8d3f14da387248dc50913d21eec48d4c4d98ae3132638c4611346267c6388a7f1bf53cee79d8c31128231fc6098e3e9e7727ec60a8e9e9e7330cc5aa8f2c9e6b3cdc75d89ff13fa3cd279bc9f913ee3cd65d98ab49e67149c59c4ca5887a329463c8e629c7f38fc5dd4f31972e2f1c6ca8d5719ca0d6c6fc8c510e7e2b5c2518c1a9e5f2bac6188be515a13cb60fa86dd13d228d45ed8bd300261e9c57182b11a813cae42f8eb29dc71e9c47e8ee29e2f1aa42f08f171ac13ca65b38f2594fa37925e0c9e90852170c5e08ae29abb2c5417e8d449bbb286c4e08c611bba2cdc7214b3996b22ce2560c8d115812f0e5e18d26975f2aac230834d18762ebc6ae8a81150a268462b4c7588c231d259ccb391c853ab650f8a1b1d592ff67098b3985263832710ca9f1576028c7104eaf86a63aba65dcb15090a351248dc4290dde2b8c48d80129dc324d47908bdf19d6) (ReplayFast.packedGroup 6 0xd6c6108f5918613bce5c88deb1e5e31a42d6835b1842309c7a68d571222140c79e8f6f1e5e339c49880c90c8a16b41ad8c2116f23bcc3f98b5f1cbe27ec5238a49149629342938a311c2618841858c6118a62f1c5e787331ac23bcc5188b5f1222140c79e8f6f0fe6149c709830b186e18845e38a891496292452389fb16f2355c7978ce7122620fc2d6835b171232946508c811e4e03cc78d897712f632e44128cd11385358660e821509123b6456a8e8315ee2dc456b897712f63c6c65c8403104a32044e18f4919fa2e1c6b08d47004e0de45594e5f9e5e16b41ad8c211862397c2d089771971334612f84171c56342c6fc8b9719a1270e5448be9130a270c61e4ef38a063bcc2818e4518fe25cc6194ef398622b4463f897318652e467a685ad06b630846138deb1e5e31a45c889e91222140c79e8f6f172a28e40fa8ef303ea28e44f489131cbe39745b28ae7183a1b7429384291e562b8c481801317a62fd40ab80251cc53bce61889fb151231fc6098e950dba149c5738c1d1ed710a47b54b9596f224442818f3d1ede3cbc0ef85ad06b630845ca85031c8a39c463f8cb912e230ca5cacc3113f6291c5248a4b15a231fc6098c331d2a2c7c5798ae71d0635147a78d0f183a2dd46fc8b97172a3bcc60d4b918a063cf44888a431ede3cbc0ef85ad06b630845bc8b9113f62b446048c7f18263a545798ae71d52307478d8973197625b44bb8c3317de36ac65c4b919aae24442818f3d1ede3cbc2d6835b184230c47228e5f1cba31fc5b28a0913d628345738a97183a2b5c12b896d12e625dc6198cb916862e426d5c52704163b8a78dcac3182a311262bc3fb183234ba6bcc4e119672db46984deb99ca355c7908c691cee37ac719829719ca355c6f58e33132e24445218f2118d239dc2d0897719a937ae6728d571e4231a457589971cee24447a68ae71d6637ac52180af19ca355c66a84291e42265c6348a35159224745d98ab50a1239dc4f386dd15c6004c5e9890316ca25c477385271e562fd40ab80251b3d37ae6728d57152e2bb457989311aee2e147908c691cee2cfc5b28ac9123a265c5d98ab5193a283450589731dce2d0c518897719aa2e4679986211ec636545e38b6f17213d367a685ad06b630844888c270a0637ac65989851af132ce7908d5719ca3cf47b74f4d9e8233946ab8ac9123a36c4637cbb3154135e66bc8c6f0a7e08bc5bc86551bd624d46538c0912762eac6ac8af70b5a0d6c6108c270a0624c47908c7f17be355c65c8ce5146a1b746188a8315123d346fb888b1966315c7878c3316be149c5ed8bc118c23acc39983911e923c6a787cb7d1e1d3c6e6d58f1a9af337ac49d85ad06b630846138503129224d46538c6f1af23cf46188f211e5e31fc5238a4d15062a246098c9f1d2a3cb42d6835b1842309c2818c7f0dba28d44f4893b18622a245d58d591bee2bdc4988077111636146d58d811aea0f9460e850908522b8c5e58c8b0a4a269c67a89751ed230ca796cf4d05621b7451a89e91292244c0b28cb912e230cc0fa85271e5a2b8c5a58b550c32240c0098c111b6e2f445e98e1517ea291442e8a63144e398c53086fe9af337ac6728d571e4137ae6f58d5719ca16b41ad8c21184e3cbc6738d5918de35e41178f59197230c45418a89130a327c6fb8979191535e64888deb1aae33942d6835b1842309c2818f3d1ede2de47978ce71ab231bc6bc8b791aae33946738e5f1ab639c472e83ad19722fa47b38f73183a217c1c88d7504e63ba26bccc3113f62a0c5448ad1130a2b0c64f8c0918fe304c6fb8c451d2a2bcc6bc8ce5151224447b78ad10a0631fc36e8a351506327c4f48f2f122614242148ae31206004c6638bd301ee3ce40b28cb912e230cc2938bf502ae3dd279cca8919ca339c6ac89851bee2b444fd8d411e6630cc4ba8c8a9af33acc6ba852f19762fbc6bc8f4d02ca32e44b88f389af32bcc24489311af2217c1c88959134e322a7bac0251cc53dce62686dd146a27a42848ae30c32240c7b8cb1b15e6244c5778d4516ea2b044c38e629edf16b41ad8c211e6e397c6188a03140a3db65d98ab498c7318c7a44f6b95c6386e0098bcb17a62fd40ab8e1a9aeb2bcc4988d749ed32e5c46a8c790dde37e2577caf3126214bc18c8aee92b32bcc577852f04e6338c4ac8d10989b26944d1899f1ab2294c5408c4c9ecf2bcc4988b8f08523074244885f1ba6023c7744deb98de37ac7b34a7594f229d403e4cf994f229d41be4deb98d20a5c73b4f679ece38ca522c6dd146a27a45a181f50a4e07fc2228c111b3618643fb8ae29ddf19f47524f6798de2b2448e8db117662ad463486dd146a39dc5b289e9015e33547b38f2b12e23b9a7b3cc6f18d239dc0578cd5075a28345bc8db115d62b2448e8bb3156a26147b38bab1ab231bc58d89711dce37dc0fa86dd146a27a44bc8f651916327c6398eef14fa0fa45928a4515c625f4481819317b63a4c6f58b4f19f238ba7b3cca717be3022795ca7514f22d0c2938d49088a0df2522cb8f08523cac5224f6595562fa46238c3c9b0f3aac5f44c5785c212b462b497d97a6004c7afc6dd15c53d865298c1e9a4f053c5aa8bfc98df31bc49c893b0b5a0d6c6108c270a06349c6ab8ce518623cf45418a43193e24ec6ab8ce518622a245d58d59130a37dc4bd8c8a9a4f)) (q (ReplayFast.packedGroup 6 0x3d6666985ad06b630846e48a871862309c281893b128a3cec7978a431eb239742818c7f18263d144bb8cb898c7318c4ab4f5999a637242d6835b18422a1c618893b184e140c79d894514863cbc7ac8dc9150e334c61885ad06b6308479f8c270a0631fc7228af312763cec4a28a4312823c6c6098f351e5e31a4498898312fe339c66b8973186637bc5ac8a3315b625fc4c08a851bd63a3c5b88b790d1e002c64b8ec11ba22b526f7cc1d042a12246f788b312d211027acc977197137465d386451ba239ac0478cf31eb1334e6e48cd319ca355c564891d1b62252c6a98ce51aae265c63489111896290c6d88d4d1b9233946ab899718d224446258a43146a27a479e8cd51b622b2448e8bb3156a0e2c5758bab1262244c4a58a7f150a335c4b88f4103ea149c7b58c5b145635d42308d7d10ae3bcc7638543175a104c6c34d4d838a3d326a9caa1176631a44648cdf1aa624dc55e8d4c97d32de42098ea510be2fa2625cce51aae3cf44bb8cd49e7b33946ab89971b62244479e8dc919ca355c4cb8c691b62335c6258ee71aae2b2448e8bb3156a0e2c5758bab126229fc754856d08c225cc7a08deb18b63b1c4458543175a1c046c34ee789b23d32625cce51aae36c44fa8bd91c82302279ec10f14853d065ef8ae89e9b3d346d14e61835a39826d8cdb11b9233946ab8f2118d239dc4cb89111e82290c4f38ac9123a2ecc55a8aeb12622a1479e86dd146a0a5c7198a2b1d6614246258ee70a4e3daa79ecdb11b9233946ab8f2118d239dc4cb89111e82290c5428cd71e7a36c46728d57132e24447a08a4318d23c8473b897119ca355c0578cd49e7b3b9c79e8ce513ce355c564891d132e2ecc55a8c690dba28d40fa85271ed6316c0578cd515d62eac5798d750a5e309279ec2971c6530965558b79075a3a9442f8f5912f2311a625cce51aae36c44cb89111e82290c6348f211cee02bc4b88cd4992f20340a68c969e8333946ab8f2118d23d047198c4b12ee335264bcc471eb1312e2d08e769e8336c46728f4118b612246ab8ac9123a37244cb8bb3156a31a4498891312223c845798d751b5223144b98ee71896149c297821515d6114c5198b591afa2bac54384a719762b546008b710806255464b8ce30ec20c9c42e8c250e56025c3dd8be31a7d312e4bb8cd49e8333946ab8f211e82312c7194f4199ca355c6348f4117be30227a0cca71b622bcc6728d57159224746e4899717662ad4634893112e63b9c7a08a310a4e129c2298f3316b237ac1858bd316e2275c1078ca311fa325c70b8a9301e634fc56a8c0100b237b465d4f4192ee33526f5ca310a4e114c7998b5906162f4c60888fd10ba2a5470b4dc99b9237ac6ab8f4119c937ae6f589fd13fe37245508bb318d23c726e4cdeb0b5a0d6c6108c270a0637246ab8ce51e7a24447a18a43140230c463f8c131276339c5578cad11ce252c4fa8f651bd616b41ad8c21184e140c6e48d5719ca3cf44888f43148628046188c7f182624ec5578cad11ce252c4fa8acb1bd616b41ad8c21184e140c6e48d5719ca3cf44888f4314863cbc4ff89fd17662ad41c58a350a1227a42148ae30c3230444818b791426043c53a8f7119712b2e0e28aca9ecb30747b28489134a35644988af31456374c71d8c4d0c5237dc6768c8a9ecb07145654f439bd616b41ad8c21184e140c5008dc91aae33946188c7f18263cf4722898312fe24ec4c08f2f155e32b44738931129627d466b896912da25cc4bb8c3319723d0c5658af31eca051c5ac89ff13fa2ecc55a852707163394673835b087a3ccc1858bd316f2283c3808c111b7e2b044e488fd183e21745c386ef1902385c4068ba11bf22e9c66d88d51a2237c41394f65983a3d8610a84891ba618a42204b9192623d6473583191aed37266f58cd718d22bac7978bab19ca37245c88bdf181238147b08dc91bd6265c6348a3513d22f7c4ff89fd17662ad41f5850908522b8c30c8013032630445e9810f19aa25c4574852719f22fd40ab802514b93d8662d810f19aa25e40e28da315ce3bcc2098f611ec93bce49881f911163b1a6c3cf611b0d3d667b08c3d17d12e466f58c6913ea2f645ef8c089b9324c46e48b9115ee35dc3658b791afd2e466f58c6913ea2f645ef8c089b9337ac7918dc9172225dc7ac4b919bd631a45c88bdf18123c8c6e489971e5e33945758bab126227d466b8ef312da25cc4bb897b15d233546dc814713fe27f45d98ab50a4e0e2c21e8b39141e0c2c6088dbd15822724602885c9b73316c763888b0e022aac5f48f61188e30f26c3c9851b0d3d6626c8cd4972337ac63489f517b22f7c6044f4d97ca38127b7caf31aed3bce7028bd90ada368a6f5cdeb1b633d046728d57159224745508db1176537ae2d6835b1842309c2818deb1e7a24447798a431ede3d347978c6917223d645688c7f0dba28d45258a4713d219546ab822f197236e42d6835b1842309c6f58f2f1722140c79e89111de6290c1178cb91ede3d645688c7f0dba28d44f4865508522b8c0098bd312e230cc2938cc09b7330744b88c3316be149c5ed862106162f4c6298bc71822328c6db8db91b7a004c57185e106f2320470e8b8f0a7e2de44fd8ce7107e3c9c78d8979138612ac20b8cce9c3b2b5c59e8ab31a72009c09f8b491b7e3c5c70e885d14da2dfc70a4f598b5a) (ReplayFast.packedGroup 6 0x2b546758f1b19be252c51c8a19143628744f4810f19aa36cc481801317a62ff45a58b4d169e2d546cd8f150b8e01140ef8dbb15da2bd474189cd0c793c567398aab12f2311a4e6cbdf1802302475b8d5c9b6710a44f48a1115c538ce7718c130dbe37246758e33156233847718c130dbe37245d585ad06b636cc4e68f1518d2355c6728e5318623d640ef8e73130a33645258a4715c23cec5c48cc91812304c36f8a3915c2140c50f8a1b13822d6459c862106162de40b28bc71cea388458a8db519c6343c17e8af31d413cee65c8979188d3d66759898519b22b847ac8b7915ce3a846758f3b02ca39d27acccb91ce625e46234f159b9227346648bdf181138ce7818e3313f63c526dacb9701c6306a79dc1df10be3b546fe8c4917c127366d981df156233846e48bab19d62eec4fd8c3119ca355c6348cdf139a02bc66a8f3b14b625e45524f3b9e76261458d889f147239cc6758bbb075a39d409a8db51bfe2f7c6044f3b9d662b9c31e8f3b10be0eb473a4f3b945637fc5ef8c0894571e4476a4db59b6a2c944bc8e4d188d36d650f8a1b13822e040d68c0116aa36d41858bfc9b672ac46e48bab1ce62aac78989fb186233946ab80af19aa25e46234ce199c228046188ce51aae31a47438ab1021e25c466a4ce19e4637245d58e7319c22ac44fd8c3119ca355c057897119a933864ba8ee11aae3394618898519b2311a664cceb19922eea791cee318663a1c5688f1518d13b866348ee0999337fc49a8bd8956337245588dc9138e270455a89cb199228046188ce51aae3c8c6368ce11b6613646644ce192ee3352558cae10a0631fc6098ab1129a2b747398adb12f633824d6c0c90d5e303435089ac9b6737246648a01186233946ab89c713822ad44e58f2318da36cc6e48ceb199227d45008c3119ca355c6348f1b1456337c56a863d138e270455a89cb1e4631b45d58f3b03be25b44b98e871bba2d641108f590ada2bc46ae8c01141e3ab27acc9f517b239046044f3b9ce62aac4bd8c469b6725dc66a4ad5926e2afa5d1cc0917b133267718c130dbe37244e389c1156a272c6648e9118da2e8c6348d5719ca30c45d5898519b239cc4bd8c46974733247978ce51aae3b82750cceb1cf237f45f08937127218f273cc93d127e18f2664cdc9138e270455a89cb13f630c46728d57199231b46348e791d4225245d14ea192ee335273ccdc9138e270455a89cb13f630c46728d57199231b473c897719a93b8e6e48ae10a0631fa789cdc9175639cc4c28c6b1e2630c46728d5718d23b867708abe9cf328f44968a2b1b922eac7398ceb1776287c50c8a5b13f625246188ce51aae31a466f89cd1cf218f471b89eb14663b8c3228ea114b625ec5524ea1930a25a44b9897b1d0e37745ac800b1d422de4504868f1ea635a473a8d71162220346238ec115aa2ed45d381bf1af6168c5f64ee3925a33ac5dd846115562ebc5ef8c091bfe129c0df8ee30c7636cc51b8b591d423774739898518d628f450f8a19143a27ac6cd8f5314121a3c4b78bad1ad239d4623832b0b462c445f64db392e63a1a771cad5101a1a3c73a4cd396da35a2515cdc915c2140c4e389c1156a272c5158d5719ca30c44fd8a0118fe304c36f8e9118da355c6728c31175639cc4c28cd912f6311a515ca2b1b92271c4e08ab519d6272c6348cd31e4631b478d84d912ee335278dcda517ca3542669cdc91456271c4e08ab51396334c7198c691dc22e8c4bb8cd4945724c46e48bab1ce6271c4e08ab5139628ac5bc8af316ee24c46e48bab1ce62b8428189c713822ad467589cb14363c6c6ab8ce51e5e30c44c289fb14022a0c5438ad118d6302463f8c9f1826077c6bb86df0d963a446bf8c6d17c225cc4bb8dfd186632e44b68cbb1dc53c6e6e489c713822ad44e58a1b143a31a478d8a1314223c8c636897312ee25b466a8e8716720c2c60881fe9e3737244e389c1156a272c78d8a3d1b9231a464e8b77138e270455a89cb1432286c7708cc9157e31b44f589731d0e2d6451b8bfd1d423d4c1858f631b6630446624f1b99aa25dc6694a2b9d6628ac5558f1b1b922b842818c7f18261b7c55e8c691aae339461889fb14023a4278dcc6d12f6311a771cbf11dc5334e6648c6c998b114c6624dc98b5a0d6c6108dc9150e334c6188f3f184e3cbc78d893b0a063cec4a28f591486043c65c8c7f182607147368b79146a27a479a83eb18d2339c5428be9183a14242148ae30c323dc44814be995e624c45158d751ab614bc5f44f5999a616b41ad8c21184e3cbc7ac8dc9150e334c61889450b5a0d6c6108f3f1276309c2818f3b18fe304c79a8f1b1c8a0e2c7978c691262260c4bf8f451cda2bcc4b98c331bd630744b48f609eb325dc65c496592ca217278dccd30b5a0d6c6108dc9150e30c46138503128224ec78d8f591cba16b41ad8c211b922a1c6698c311e7e2bcc7ac8c270a0631fc7228a35128a24ec79d8c131e6a1b744a08f1b13ce3cbc6348931150a339c6ac8df719ae39c465c8c251e5e16b41ad8c211ce232e4281894112763c6c1d68a0d14122de45798b7718fe28d44a28f3b18263cd436e89e71aae339c5be8aef17222e547528f67133a01fc42f8ad718e2307412b8b6d0a1236ec5714c25986607d42938f6b183a28ac6ba852f1849397614b8e5c933b2bcc4ce80e31ddd))))) (q (q (q (ReplayFast.packedGroup 6 0x33646238dc515ba28145018dcb187a2a1c541898518d63c1c66c8c4711922b7418c8e8a9b972ad45d98e73182631fc2818c27188623fc7454f139a9637ca719c52d1761371661e898518d6336456e8a87150637144648e331e0e311c18c8e8a9c6730f45b68dc5119230fc6e48c951bea38cc4c28cd9149629245238c471e262d345b08b5716c634c46e5833b07e20e6461b8d2c9e273c4c5e38a4b16da291c6988afd15662e146e288c915ba24c46bb4f13987a261466c8c471e2628ec51c8bc89e2730f42478c3f1b92261466c8c4716da37144648c951bea38cc7898a6510362ee47a78419150e2a0c6144f4f9e9e31fc2818a6f15c93c4e61e8419091e188461f8dc9130a33646238b6d1b8a232464a8df51c662a1c54189d31a6e34641f886e31852372a618cad1173e10040808ae50a0631fc6198a3913a525365dc8a651a313d3e5688975186529be5578add187e273c50089fb12ea305c56fcae71d2930a6117853f19ed372e4c68add1b96140c5728615020230a45858e289853263456e8ad1020238a45848975186630a45578add03be30fc4e78ad1140227ec6198c1714de2b7a614cc7f185e30a42814dcb95a231fc4ba8c3294df3a5447d83271a79371661e8aaf187e372464a8df51c6626146358cd9139e2a1c5418a4b148e28145018d97156a2cd4310848f17661ec47398ab318262e1463f850315ca37147838b6d1a622d346238975182e28e440d8e0d14de34da6e2cadd16561bc452a4e0b82ea29525e4c9751ccf2b4461989791d7138ce7198c3f1b9232546fa80c51cce14241438257179138ce2148aaf1ca2372461f850f1be6325456e81df139e2a245438a831496291c5028a03140227ec7198c3d0a12372461f8c9515122a1c5418e0b170a28d436e89851d5637d466c828711a239c469283b9054e02e46e28bcb1b962f1c6f48ae3144a3d3c5258a47140227ec5b68d79169a2cf468c8d371a821a944a64f4f9e0e3a2c6234e339b2e2ad459a8d5f0c42123c5d987b115662e144258a5d146a3aac7388e73182631fc71985031e0e309c5b68d7918422d3457e8b3d1d7a34dc7818c1707e23d5458f8f4f185d38ce61e898519b22b747458c469ce72eec61f89cf140227ec7844add987a2a1c5418c9f130a31aa4a6ca690a253a2e4c68b2b1d1539c661e898519b22a1c5418b9f0a663c1c6238b2b131a38a2705cdc9192a30fc5e482871be9399e61f89cf1496291c5028a03166a1ec412b8ab29793292c5238bc915653b065198ec09bab37546328c511565290e6548a4297572eec5588c091c0932664d88c3b0a1d27166538e051776246408789c499cf24d449e8e0517b22eec05789c49cef3c846348e76987b0d3461e8a5319ce32646e48df5192930f66738c991b9230f464a4ce5940239444fd8e90995b239c728c6df182639445578cac99cf339c6728d5717562bae7338aea9233245c48988c91232382a63bc9cf14b630ea4e7c9cf18ee3722797cac9123a31ba755c9851d55393e49c893f1c9e38fa558cbdf184e32e2695cd2b0fd234926e4c5ad06b637245588f2f19d639c472b894d15b62b747398979188d39c66108e709e2b24cc57b8ed89e5f3cbc78a81c515613cbe6e48ae11e5e38cc65c8c691aae339461889fb1e2620fc5d58e731ca626146358a871506292c5238f151dc6304c36f8ab119d6286c2d6835b1d662ac46e48ae11e5e38cc65c8c691aae339461889fb1e262eac7398e53130a31ac5438a831496291c78a8ee318261b7c6758a1b0b5a0d6c5c48f231e1e2b42791cf2314722d7c6608bc10c422de429f8bc71cea328420b8efb097a02546404eb39d6625c47918cc10c422f1c29f8e7507223be474e8eff1df62f8420b85a31bfa2b5c5d68b3d1762158c68889bb172e32cc7834f0f95c2140c7874e339e2a08bc5584f2f9e5e33946ab8e331dc13a7613181f91d392cc64ca8b309dcb11847728cb714fe3bd2719cf15052e2ac278acf151d66372471989f5140230c46728d5718d22b546758f1b19be252c5588ce1175639cc0878cd51a0236ec5aa8b61130a31ac7448ae70c7a2e8c75b8e4118112e8e0ef8ba306fe31f47258abe9b7734047198a01186233946ab8dc9156233846348ceb1e363c540878cd51d66252c51c8dbb19d627d478d894b1402296c50d8f5d175e3bdc4e68bdf03be2e7c6048e0d17b23adc310830b15e2392c6d08ca31d4a26ac4638e8106fe39626ddcdbb1d6e39046044dbb940230c46728d571b922ac40878cd51d662eac6dd8a01186233946ab89f51b922eac739885f19de2f647208c089b77104c73a4e899e3611845d68ee5196e2f7c4ca8b2918122f6475b893315e2150c7444d019c6628046188ce51aae37245588ce118d233ac4fa8f1b1e2a043c66a8eb315aa337c4a58bab1a022d544e68dbb03be2b9c31e8b79082639d442f8ba399c63a9417e8af11c062e8a4e6cad519d63c6c66f8baf17be077c5738c090c7a2f6457889cc9a0328e44f48f530c4227d456a8ceb1e36337c4a58a1b1c1a2e7c77b8dbb03be0324573863d082639d409a89258722217c67189251a0136ee7398aab12f2311a77bcceb1e362c6c56a8cdf175e2f7c0ef80c915ce302431e8bd91d6e2bc477b8d4503361b2c4928c0c9e2b38cc5008c3119c22eac55885c31b9227d46728d5718d2) (q (ReplayFast.packedGroup 6 0x32546e4cac51b9138066d28937127a38044d8c9f51bf93b5e5188b551dad2f264568bc897c337f45f04a419326290266cccd9130a26c45538a531e1a3262748ccd919313d8e66c8f629ca33944748496f99b226c44c2850f12de29cc61d8aab02ea3b0c5978e2902022a92781ce511e0530b666c85ad185a3b2c6f94c3d988e30f2735ce6b187932b66568da69ac733646b14dc199b237026fece511bf9305e5578c16951733645454d7199b235c26b9ccd91ae5368666c8da09acb33646b24c03995a300a6ccccd91b3125a666c89b09c0332b47004c6b98d630f277ecc3d188e3b7c5514cd999b22de477e4bf991fe2fe266ccc3d130a336462389690a0631fc6098e731cca25ec5214969987a39944b48be7126226146358add150e2a0c6058f071db230f47288a87150630fc6e4898518d6302c7838c2715ba39944b48be71d06310c5218c2103be143c50089fb1d0a0d4c3e685191be63c0c6178f5515e63d42742ce511d0a28146728a031cca25a45f38913121e2ad46138add1d06310c4988a431496291c50089fb156639944b4831917cd2ace6bb8af31e062d7c5598e85187e273c5448a311d1d2ace3d8825715653b6657284891db22c2c5cd4c0b9ca2309c56e8e6512d22f9c7418c43126228146728a031226243c55a8a431d0a28044fd8c0b16a239445b0893116862b745258a47140628044fd8ae71db23c0c57e8b050fe6045460c8d3096a32b945a8879d09c210f45b08a4b148e2cf462b8d7913b238443d84b519e062bcc18c8d769c2331847084c198f620fec6308c191a5e27642df89571a3e28a45a84969987a261466c897b188d3a165578c3d1cca261466c8e85182e39cc521897b188d3c664c78f189d0b3a1418c89689d0b39944b98be6947f082c70b4a4196560a2418c8e2898af2d8c5258a47167a315c6bc496995ba25a461e898519b21004623496992ce35dc58589691c512b7e4988ed91616382a605cadd16da310c57d818f1aed2f9e6728a05140623246e2cc6d1541399661e898519b239946234ad195e635da732ce6515a237144ba8c329b8b372461f850f1b8a37cc5028e65182639cc48c8a0317ce2ad40fa8a3915422b744e78c0b151228044fd89e905621b742938f6b15c6004c5e98e43156e3a544bc8ae715bd371661e8e65182637145cb898518d62de42928a83150e290456e883f187e273c50089fb19ea28fc4458eb09ccb30f461f8c7f0a06309c7328e85188637244c28cd9188e37145cb8c6b192a2b74126850f150e2a0c4c68b331bea293457288ff1d1638a47388f070802106c6f98bb3186e23225d9caaf187e273c5028a031b2e2ad43108bb31a5a39ca526cb33131a1dac62cc1011c51399661e8c3f1b92261466c8c4718fe140c6138c6b15ba1dcc2878a8715062e3c2f082b108522ab46f98ae5148204045f580531c162ec45978bac9d0b30f461f8dc9130a33646238c7f0a063714635850f150e2a0c7428c3d130a33646238dc5172e31ac56e830d0ee62a1c5418a411cca30f44c28cd9188e2a0c5438c6b1482316463f8503184e30846e28b971496291c270811510022db45728c2f08be29346328d39169a280c61f89cf140a375c4648bd31512261c6ec8a6f1472206c4e94a4d95ba1dcc0648a4d1492084c0ba810117d633c45d08b8703d22e345564e659e0e14946e38bad0f6a39945d84e859be618c41a98f0715ca2b740ba8e8a98b330f461f8dc9130a33646238c7f0a06309c6108dc5172e31ac56e883f0a1e2a1c5418b85024e2b944c68e8b02023c1c714863110022cbc6f98c2f175a290422f8bb101aa2de46884c3786322bec20b8b3319192b7e5728cb897932d7c7074ddb95f6003c6ed4c9d95ce30726edcb2d0f2e376a6e2cc3d187e37244c28cd9188e3714635850f193a2f2456f8b8f056217846f98c37187a2a0c5438c6b14822b743b98c9d1aae04045f58e0b16662cbc62c8bad00a62ec261bcc1d188630dc5564adf987a2f2461f898519b2311c56e89cf15a2302464e8a05140628044fd8adf187a261466c8c47131a371456e8c431d0a30f45e489e91b96261466c8c4715a22814501840102022b942818c7f182630cc7398a3916c224645f38ab5186207d45e980130dba2b8a742c8ff1d092b7e6138c1d0a0631fc6098e7312322f9c5508979156208bc56f4c3795062a1c5208add107e2cc420b8bad17621b0c5bc8cf2979330f45578c3f1b9232546fa898519b2311c4c68dcb1b8a2b744e78a05140614cc5e48c3d187e372464a8df50852372c2998c3709e6261466c8c47131a371456e8ad11812292452388c90a120a1c69283b917ee32d45e78c7b1cce25e42008ab11886063c7424bcf987a372c61f8dc9192a37d4299850908520a1c69283b917ee32d43848bcf1796261466c8c47186e13cc789829d0c3e27a46e2850f150e2a0c6f98bb9085230fc6e48c951bea2b745688a4d14920fc45348b8d1e9e20fc6108c43155a30bc2c388150f0a2de46884f4f984e140c63f897518652ee665f8cf714761b745714bc99b2e2ad43108bb31ce6304c63f8503184e310c59988ff1c521004696cc1714722d842e18e0e996b2d8465a4f13987a30fc4c28c6b0a1e2a1c5418a49148e2e9c5208f12986f30fc4e78a051406310459a8509050e34926e5cc3d150e2a0c4c28c6b1e0e) (ReplayFast.packedGroup 6 0xd6c41f8a7d06ea2bfc6bb8b851ce6319c3658ba716de2cfc6858c39172e2ada4aac40312aa2dc41ad8b27119239144b4835b1842309c4e08e0515a62bcc6314ad391920c646bb4b2793d623247418c21184e27047028b65107e03240ef8d0b19c61b2c6d18b2715a6335465c8d57183a3d0456b8c8119fa33fc5a185271e562d7c3f98b87173e255c7518621061631845fb8f631b2a30443998761004e2e4c42e8d9f153635ba5c5c5a119a9318e6d18ad319aa32e46ab8c1d1e82149c5af87f318c52b4e4fa8ad2964f27047028da313ea1ec46308ad319723c7c7a04ab781f634ca57fc35b184227044648e0515e6368c57f837506b630842938b5f0fe6168455b8cd50c4231846ab8c1d0e662b5c7a48b6f164e344257fcae90b422ac2593cba71a5926562d18995164e2bcc4988aff1c6a2e2c7358d8f1b162fb46c88ded128e34346c184851af534163788cfe93332ca44ca8e350b46236403f8d8b128e33d26d4caf3126212246d44d55932a35525dfcb591d822efc75e4b0d964635e24a9ccf512a6342271acc6f06b63084613850318fe304c49b8e3498332aac63b8c6f06b63084613850318fe304c7038c189b2336444cc8b0c971b2d8475e4dd996ba3b027a5cd95178e3d2a580c48908c226146358ee51e6a2eb459489950de22c026c6c461130a31ac7728f35175a2ca44ca86f111b2168c5808d8c9dcb1bc47728dd90c853b965558b031cfe3b9459586f10ae6264c0ba8e3105a230d2772cdf31dca2cac3788b8d1a0a2c8c53786f1165634147728a4916a12e365558c6f06b630846138c7706fe29bc65c8ab11e9a30243e388871d2d3b9659586f1174a26146358ee5163a34844db899302ea38c42138b79164933c6637835b1842309c5558c7719722eac7a6853f14852926464848912621bc44c98ce89bb3264c6ec49af9c5e18825a8cc6f06b630845558c7715622eac5a84d059a7626bc6824a6f955631bc1ad8c21184e140c63f8c1318ee209434787011d29376659581751c6138462968e109a732cac18c8e30928f2e2c73580df128d3196637835b18422d745b08ab115d1251e03b89469b932ddc26c8ad29c372b1470d4f6b958a3daa727cac51c9d39de5628e7697572b145d54ab1958a2ac24cbcac5132d3a3e5628e8e9e7f2b1479f4c79958a31e2790cac51e413b465628ed09d7f2b1475f4dd7958a375a6f9cdf31b9139f673e8dc8984f2b146134d6d958a35b2657cac5195d367e5628d9e9bcf2b146f34a5d958a29726afcac51abd2cd65628b3495cb2b145724d97958a365a7a8cac518d133565628cd496a330247328b5098333d4460c4d2d94fa38ba4afc98512be31aa5d9ce2d1b3939c63cb8d029d4728c43f98ea2945310f45fa4e11965634ea4ecce651d2d35e603f8817165634ea527cb45149d327e4c28c6b0aea145464f4c5796062aac40d8c3a949f18445278d3193da27c46ce4db3958a3b444818a351b6530665628aab18ee31bc1ad8c21184e140c63f8c131c0e3a546d28e649b9b2b146e64b51955631dc7028e9717763cda544cb0315562ace0ab8c3a948f2b145558c7718de0d6c6108c270a0631fc6098e071a9e290c5008ed9149727fc501cc6d156933965628aab18ee2b2448e89971ed937364fc89f71b9931be5818c6e9d1b2bdc0fc8f0098df2aac7358e909d5338145fd8bbb1b463aa45214f0d986638145dd8f0d1e6e2f6271bce071b4a368c71b8c6f1d1928165638f519b4a3cda7aac937127a2b0a719ca7f1502261461d8c0f1c662a8a742c413075a3a5a73dce7b1b9127ee5628c269403290c7848e51176f27044e58c6d176d2b6e5538adb12d130fe61e8e0115b625a276cc9fd13ee305660a8f0898172b146348f1d1e5d26864d089ab1507327c6354a87987a2abc7004f0d98663c3470289ff13fa2eec7b64add958a18841858d9b1946278c55d8d9697cf2f0460e4ac39c7e3cdc5618c451ccb27fc4fe8f6c9ce71b2c47b8cf2955f26844cd8a8117693ac64648e3f18de3cdc7584cc994b6295c6fa4aa59776290a4f2c8c918de3cdc74b4e35955631dc49e8e3497172b145558e6b16063a441ad8c2118ee393c6544c6f93fe27f46374b03930a31ac5408a85193d38d671f89189e6b29fc6398c6a9d570a5c74b4a7780ee3c024cfc99f1b8e2aac748498392fe260c2204bd199b2348e4cf89a31a453d7e2848f5e9b27364c5e88a770dfd31d63d8825518e9326664c8a531d5626145518e5b1d212f8649d894117c132963f98919194924565bb8af512292e6e5958175173529665af8a3914b12b3664d8acc928b25146758f349333266471a4d1f9606347a716c9f11c5929de53b89e5171537d664c8aa51be930ee64c8c3b1be93806552850e9cff30ec2874bd590be338a4d6c1af13593cae5188f2a978328e45e04ec792623b1a57ccaf917a93cce5188f329bbb28dc6ee4d078656341a75eca311d79263e4c78e7e9d032d5c7404bdb94722f6a56fc59315bd2ce651b8b389edf24a47b74e379c0238da72acb831ca9390e51b8e429d2f332474b4e019c02246279bcca91e6d369e2c98e0a9363353c4d88c02925724ac05a8baf8cb235fa4e7c9cf175e0c343da8d3a9e133c245dd4abb93de27c455d4c4792d2143c5538bb514a630ea761cf0d17b231fc6194f0d926a31fc6198ca69933))) (q (ReplayFast.packedGroup 6 0x325462383c9130532562d68c9508c2356c62e4f35930a3cd277ec9851df939364c28e4c9e0f3c1c6354aa9955231aa642c9851909281e5038c6a9dbf261476f4ccd930a33325dac985176931f663e8c6a975b2eb46354c0f930a303a639cc7318d5396672c8c6a996f32dc6354aa3930a2a8a661c98518ee303c4f48a3514322ed44cd8bb1142a378450d8a1d1985363e66489cb1b1d286650a8a19143a3ca24e5ca151396286452d89c7143a28f46ef8a0b021e28ec6cc8d650c223cac4f48f251515282e6ef8a1515c2140c63f8c131466282c6ee84d9199225ec5004a0b942a378450d8a1d1416284c50881fe9417377c570850318fe304c5008e9712e630ca6efc985147a28546f08ddf18ee303c50c8a1d141602bc5198de5198a29f47824c4980ee312273ecb6914fa0f647114e818d1e358a50ac00b142a3cac7408e7d1992363c6048d511d0a353c4bd8bb69b1f323c1ad8c2112f22ac2740c98518ee3a040058a151e562b846c78c09169e32e46008cdf19aa355c3d88b6314fe2ed452b8c8f06b62aac50f8a191ad226146a88d4f18ee29fc5da8b791556077c6758bbb126e24d405a8dff1992341c5858d7f125624bc5db863d038a35746d24d6997b22d945048d6916222db456b8703131e33226c7cc8f06b630845a78ab09e57261452b8c771dbe37625a7c97919912d8e4c28c7714fe2ed45b1897919912d8e52b8b6316ba2c3c5a78b4d16f231dc55581df191e0d6c6108ceb17762b845588cd5197230246ab8cdf180235446d28f2b17b2363c5068485122a338c56b8b9710be2e1c6994f2b98ee2aac0ef893715e23cac6ae863c942b26147408b7914ae323c1ad8c2118ee303c5558ceb14b62ec46b88a15161e2d745b18b6117e639f47568ab1181235446d2891f15e229da48fc98514ae28545ae8c8f06b6308463b8b791d02303c5d88b0f16c2296c6b88b6317e639f47568ab118120abc07b8bd913ea282c70a8d15146a295c5b18b5d191e0d6c6108c77155633ac5dd8ae1143628745588cb91812247c6008d8f0ac6160c2428c2b16e23d4c22281fe9d5b2b8428189711d5a2fbc5744bf397e62b842818c7f1a9e2af46a88cb912e230ca5f9ca5716d2272c4e3820117e6104c647835b1842362c5db8ab112e62ba25f9cd63141a29f47114a1594ae31dc52d8d7116d22d9c7408b7909e6002c55581df0c8a33ac5708a1f139628644e38d6915fa28246b18a13142a2fb45f98d5117b2353c49b8939139e32e46008cdd04021f1c2098f1b1c122edc318878b1a9635745c7863d12c62b3a66ecc771d02295c0058a5b1ae2272c4e38a1916ce287c5b48d691412358c5098bed15fa2fcc5ec8b7915563c0473e49cf96f231dc5558d8b1e0239f26c5c41312ee2eda5f9c98518ee303c5d88b79191e0d6c6108ae10a0630245f78bf31812272c4e38a091ac6323c1ad8c210e022ac44bc8cc897e739f45588b131d592fb628a8a331c2d3ab64c28c771556227c72684b916493a061108a57143e272c50c8a5b138e2d5c7408d7116ce2da46b48a091ac6283c7564e8194ae17647404b2d96a628fa738cb2d1ce13a9e2b18ea70e523442719cb231e230dfc69d4de38a8639be5948e6e94af261463b8aa314ae33246f18e331e21378e4c28cc918ee2a8c4bd8de317da2fcc6ab4de3930a25d44bd897912da1ed4647835b184231dc5558ae11432286c50e8cd5156232e46ab8ae9157a2edc4f48e8b17362fe45c286cb183a2b5c78c85c3176a2d9c53e8f5316de159c6f2862118ea2d347094a518e021a3c5004bf3930a28f43da8c7715560c343b98c0f191e0d6c6758a1f14322cac7458bf9170a23dc3658ad717d63c645da8a7f16de159c5d889b3199634845cb8b0f16462fcc59e8b3f195a3c0c0878bb697db3d445ef8c09170633245f6898518ee2a8c5918ceb1ea233545ef8c091aa237246d24bed97da26145198a3d199231dc5518a1914ae296c50d8a1d14a22d646f1800b1b1635c44e78a7d19ba051c74b89eb1b3638324e7cb2b139d2fb64ba8ae89c1b18843358e0c9b1726145198c7714fe114c5da8cdd1652273a66ecd5119d632ac73e8dc900fe36926f1cb5914ae286c5288c611bc638367068b3919b9363e6ff89f517b1326675c8c131c7e2b8465c8bde9cb731ac72d8c99154e25a270cc8091c31359e5a18a371acd3db64c28c469a4f28c46934c6b930a31aa4e2cc2d17fd2a0e4c28a8299cf339c4e2491d93c627840ff4ac9959224744cb8f6c9cd720345674d6f97ee0ee46944f1f9e3e0a5c6308ab69a6b2d8c08a8d1898a3243c55a4f4b978e36547a58c51086234d254dca131c2d2e4e1ba8d2c978b34645e28d3293b338145dd8f3713b13a8e2b38d2c947f28cc51f4c91841632424abc4bf04d632fa5c3c25718393cae57980b500ee24bc6bf4c6396ae03d468d4ad393fe27f459a4b2793c6277c6cd4ab7937a26fc6b14c3997e2385a57fcadb187525566378985173632645538c6b1cb625a26e2c8c913fe27f46e24aa59c0a3a145524b8b88be119c5f54c678a662b6c4c28c6b18762a045428bd092bb25746f989c1119238144438da306323dba4aece4512d20d6c4e088c91c0a25dc741895d10a6319c56b8f6f1aae2e2c6d1495d919224a47228969138227d465386c90c8a25dc406896d159e25744aa88c91d06) (q (ReplayFast.packedGroup 6 0x149c2298bef1d6a3d447218c1d06162a246f58ca31922275c5498d3e9e6b28745558c3d12f225ec4b68aa908c23cd45d68b2918e6257c5528c6f06b63084613850318fe304c7038b031cfe26f44df88c919ce30245ef8ab108a63d445ac8c1d1bd63a3c36e838b0016358c5218cab0b4237cc6d2807f132935565558c3d12f225ec4b68aa908c23cd45d68c73154a31bc1ad8c21160639fc6728b51183a2d645448453148e08bc2e18c191c1e31840058cab1be614946aa83e51331291e50e8c6f06b63084613850318fe304c7038d4f1486280c5234ce7943a2aac61e897912f625b45528c6f06b630845818e051776290c4f481f519ce335460e85271c3610a47af4ce7943a339a554ca1d15522aac61e8c6f06b63084613850318fe2ba46198e05177625ec4bc8a431d322ac2554caab12ea30f24afcaab187a11844af4aa5954a2aa4637835b1842309c2818c7f16062aac73f896519fe37cc609816514a1257e29685eb12bd2a96555897b18792aa650e8b03155639fc4b28cff1be630f45548c6f06b630845588c09154a2aac4bd8c3c99ff2aac61e846108ce0cac4afcf351759259650e8965155630f4637835b184211844af896d12f625d467f89a11dca29f465b8c65195e33fc2308ee5196e2aac61e897512f6363462b8b031a8631845c68c3a9a87118467f8ee5196e25944b68aab187a25ec4ba89a112be31946c68c5716d229f45c48c6f06b63084613850318fe304c00582f70c3e39f47118e171a3634641ba856714261b3c500822f1a8532be5d58b51195e290c4f481f517b625f4310850d1e152d6e5098e169b1b2874637835b1842309c2818c7f186638145dd8e99148533fe50e8aab187a25d44af810118de0d6c6108c270a0631fc2308f35175a33fc5878c65196e2ca46c68b5b16b23c3461988c91c0a2c046d187db1e21363650e8b03155639fc230895f187a25d467f8c651b1a37cc65b897b0ce631bc1ad8c2115622eac60489e519e212246d44cff943a118479a8bad155630f44ba897b12be31bc1ad8c21184e2c0c73f8cff143a31cc5558c3d12ea25ec4b6896518de0d6c6108c270a0631fc5818ec1001637847638a1d12ca31cc760800b1bc232242308f35175a2aac61e896d0ce604044c88b031a3e289c53d8d6d02ea2cbc718885917d62e84229880f0cc1347e50e8b43147a118479a8bad155630f44bd896d001618446308b2719ce30245ef8f511aae347c50e8aab187a25ec4b6867318de0d6c6108c270a0631fc6098e071c6a11844648f5b1e8e122462b8eb51b5232da68fcb351a3e2cbc4f689f11b3a3b745558c3d02022aac61e899108c23cd45d68b2f1b5a1b2c7184edd955630f4339810118de0d6c23082d10c863b7456b8b6d1c6632da68fca1d18de0d6c6108c270a0631fc6098ad31d7e30641178a009d8f3c346198e0508a62eec52186dd180e30ea67fccb9156233545d58b51195e30244f28a4316f22a946f985a319fe3b1c5ec4e99943a31bc1ad8c21184e140c057810f1d85301e0b688d110b9341650e8aa49b5336a41bf82d11a093bb65b485631d4e33cc5cb8b991dd9257e5558979187925965558c3d12f22874637835b16062aac73f89651be6257c61e8c21156230244bd8aa492cb28745d38aab187a19cc0808c6f06b6308423089651dca32dc64f8c0712ea25ec5f5896d12f2014c6578cd517562d4462b8d5714863a6464089e903ea17844be496598e62a5454c8d8d193e25945558975187925966578c571462363450e8aab187a31bc1ad8c21184e25ec4bc8cb917562d446328f411486149c4e986dd12c9301e6038a1d10b22aac61e8c6f06b63084613897b12f232bc65c8ab119aa2eac5a88c09148623247028cff1b52368c0e28e96980f2aac4ba8c3c995f2aac61e8c6f06b630845748979156136360ba8d8c924f27a47af4cdb8716051c42e4a298a4e28a267fca1d0a4e28c44f588c918de0d6c6108b0315561b7414b81f51e9a3dac60e8489072236a442f82d119fe040461e4ab99572336c49389211599276650e89d89b1b11846c68cb6947f28dc5ac8b43147e28742938a37182232bc51b8b5916ca2d0c3108c61001631dc50c8da113d63522657ce431d32274446e881b19f232ba51fc30b1d32237440d8a3f16ca29e453989eb180d28fe50e82ff18ee27dc5b28d6d1876379c76f8d71147e2da45048d1f1ad528665b28a09142931de2ba8ec0942b3184005862116d22fb41058bb297af287451c8b610f3a2f5c70789e11b2e18826c7ccf3105e2ae2501ced913f2280a56ccc6116712bee57d892915b12a860e28f1e959328745644dc5943a23245218dc51db2280463689f915413a0650e8a33137e26f45ac8e8f0e023a025dbca81150a2ec45d64abd858e34b2570cc270a05272e53f8bb49993310c6134a1d943a25e46644a1d999228744e58ae119722af44bd8bb6943b28746c78c08943b28744f48a35142a332463b8c0f14322ed44cd8bb1139637846308a5715c2286c6758a9d06fa25e465c89751d0e2d843888e1299d7287451a8a151bc2286c3308ba103fe02545b88ceb1776330c6ff8e971aa233244e58c6114ae323c1ad8c2118ee2aac570897919aa32e414b8d571b4a32044ba8e8716c23b145fe8b9f183a2b9c4d687eb1cf131ae6918c6a97a32f446354985930a) (ReplayFast.packedGroup 6 0x2682672ce9919ca24927abca1d1ead2be657c89a09c5737047154f319e6229126aece991ab93cfe50e8f3e98f3287463c4e95943a3a527b7cf6f134138fe50e8e3e99773a6465d4cb199622682573cae713413b3e74c8ece9da328747684dc79b8e2682780cf0113413c9e79389a09d7f287475f4ed3954a3b4a76ace991da92a5e54b89a09c97392c4d04dd7943a375a6bbcd7713413a0e74189a09c5338a44d0498f931e26826bfcd7f1341398e56b8d569c73287471c4ca7943a329a61acce51869246648c8e629adb28746b64d9f943a367a6f3ca1d1bcd297650e8a5c9abf28746af4b35943a2cd2615cc2b134132066408d56983b30745224d97943a365a622ca1d1889291e50e8e049c0f28747034e9f943a3a7a723ca1d1c8d39a65238e689d4b3a647524cbd9d3232f26c4cd89134133b65238cec9a8b3a646a24961954a2582592cb51164934f674c8d3c9a7738c469d4ccb9c62332a690ce311a4134766378d1c991b2a0c6464d119b823442687ce991a1d343674c8d0c9a1737046854d099b823422681ce311a0533f66728cfc99eb370467a4cf39b8233ca606cce518192fae6738bea959f2aac5674c0b98162512564c9a10b4e04545728a4d18852c1e5418b09160e32327a0ccb91e81335650e85330bde29726abcd571489257e72686d1187929165a88a1d148a2e044af8cd515923d4458c8b7914262c9473b8979075a3412522ca1d16a229144af8cd51e5e2b247a88b1916f239844d089f5082625e47008df31d1a2afa730ce771cc20eb459289791a0b38046824a45934228744af8cd51e5e2b247a88a4514f2289436e8a3518020b6478e8b7917ca3d3457389711e822d547b58a8718b60c2c629897d194630446de8b8f0bc228845d08aeb067e37ec69f80970b6a3c5a575cb51143a370464f8f5119aa25c44af8ac9163228d45b98aeb1e4239dc1d689791c0230f44b48df306b639346108c81164a244412f895b1b1d24464648c270a06244c48889c11c3231fc60989a31d6238fc4888913148635f456189bd137e2fec6048c33158a2fbc0fa85271aea2d547098e470c42071414b8d98958b2b1463f8c0918662f7c5f785270dba31a45aa8be69c3336bc70c4d05987a39346f94be5943a257c0e282971ced2a1e5aa8bda948b29144af8f51150e37cc5b98be51a092a1e66a89791c0135c65db8d711cfd38067008a85150d3c760fa89711e8129164d0895f19aa3cbc7468f51159229145b28bd917be302258cca1d146a2c6c58c8f4d1e82071478f4a45948a25c47a04cd59e3a3352602cdbd158227246024f1d92be043c50e895f015e39da543cc3d150e2ec4607495f943a257c78e8a1d132e25dc5214f1d99aa13642d08e7692bf3cbc7a8831912bd3cbe7978a1d1ea23c72786caa31e1a2a8c4d48e111e0d3c3663e8a811cfd302e50e893b128238fa5decd2512f230fa64cca1d17f630246928eb9193230cc5218a3915422ef2692ca81150a2f42550ca1d182638fc5504bbd9342287475c8c1311922fec7238e3f181230cc5738a4317be149c36e81f513d232e47b58ae495432a8452149859342264c5d38bd1150a09ac61f8c2d0a4a26145978bbc99d33a2c4d04baf934224a44458af7175d38465428e7e993b32744d04d399e2a2682510c85d144215c26b8c9cb181d2fb676f8e169397272c5d84c77801631dc0a38bed1ae1305650e8c149d7728744b48c7f18263aea669ca1d13f227dc6cb4afd93422d845a18cb11d062bf46698ad698b31b8c54f498d9342263430a8c5895132da41008d18983323244ec8c7f18652c0e5b08b4314a6346c25f86e31b422d9c5d94b41943a27b45a089f91b2d26465b48d1a92bf28744d08f1d1e9a3dbc5214aa9934228744648e051b462bcc6bb4e31861a2682673c7731341370641f89a0950709344d04c9f8d5e2682523c3c91341339606489a096a3227c4d04c6f8b6e2682552c11f13413a660ef89a0955719144d0c9a1155630f44bd8e99154a31bc1ad8c2116a2339452385c318392d4650e8e99154a31bc1ad8c21087a07d460e89971485315e4f689ef1a5d268623089a1196e3a6462b8b61168625b45a88e0f147a327c310830b18c2002c70b8ec114262a0c53e8b6917262c9c6e089ed14292d465558c3d12f23a64637835b18422ac45a88c0919cd3a665558c3d12ea2874637835b18422ba4613850318fe30cc7028bbb155630f44bd897914863a6455849a1943a2aac61e8c6f06b63084613850318fe25ec4bc8975134238c45558c3d12f22aa44af87b5154a2644637835b18422c0c60c88c919ce30245ef8ab11ea23074799843d15122fdc1dc8c3b165634e414386431c2230644648aab187a1ed44c8831912ce33a2708cd211c2226cc5cb8beb171e34924d0cc3315d238145588bbb1d32290a586c429124d30665558c3d12f225ec55487b5160639fc5a88a4702ca08bc6f98c19161a26843214e3190b2268650e8aab187a25d44bc897b1552268453e87b5154a2644637835b1842309c2818c7f1826381c6a78b03165634e461d8e311192302c6e28b8511fe2d447868d57183a27a42148a8916b22b5c4078ebd0ace2f0431080951b252aa650e8aa918e62a945558c3d18de0d6c6108c270a0631fc6098e071c6a25b44bd89791aaa339c79a8c09161e2c5c5918bdf1562)))) (q (q (ReplayFast.packedGroup 6 0x291c4438ae71b4524a665389d9148e2eec4648b4b148624a478f888706322aa278fca471d2e3c7c3e38da29e3f3a5c4a589d9194e2d2c4648b771d512ba64ec8ae711912d2e36e8b4a94bb352452e4b4b8a4e27a45e08b4b161b07d42938a3115d22c32497ca471776329c4978f1f148625ec7004f1f9d2e27644648a471e3e368c67d852713ce28e40fa8b6515d22c3267dcae718392ba65a189031a92386a497c9d9119227d45ec8af7125e35dc4ec831911913c7e51c8f1e9aff28c40e28f1e994f329c4ec88c913ea2f6457b892f1aee1b2c5bc8d7e994f291c5dd8ca7148625dc4b98ae894bf297c67d4b45968a29ec51749c5987a2a8c7008df31e82376c0388e629d2334947484ca7994e0a5c74b4ae995622ba24afc95f1be627147004f419c0230f46f98aa31b8e2ed2653cca7148e309c28189d91192368c7a08af3124e2ba45588b1b0f2228d457386dd12f230745868619182234344938c271e82291c5dd8da3194e2ba45588a3513b223245738c1d161a064c0098c4f0c3236dc608890312f21b745cb8e1513b22c340c98013189e186460889030dba23245738e4505b2246c67c8c8304ae2b5c7988e0112d1385670a89d90a121b7456089d913b62dd446489191a7a2e5c4988ae715a230745c28bc2923327644648af3184e140c5748ab117de1e4465d4e159c2a24642ac8bc30dde320a686cd0d090a1d9c5f782d9123633e461f8bfe9c2b2a1470a8a7499072e5c21489d90a1239146948cd51905249e6138f4113b223245238da315e6329c58f8cbd13b223245738c1d13b210a4464893115a22e145cb8e45146a1b745e1892713ba1bbc30c8013032630446278cf913aa33544ba8c839c0230f44b48aa303462ffa7a0ca471776290c4b989771e812f0e51a850908522f0c5864d3d95e62c7c69e4a83985a2a0c6214d1b8e72123c68c8d1b0d9e320a684cd0916ba2552684cd251a1225a461f8101135628944a58f2f1a4a30fc6848bcd091225ec5218ae71cc2266c6748e5b16f23c0c61689af1c0e3c242d08da4935734146b84f03904a1a3c7814a259e5e349461f8d09179a19cc4b4848912f6290c5dd8ae71cc225bc5198a251356266c66c8ce91cb638bc70b8b79028e31146fe89af1b4a20946164a259a4a30fc684810112d234146b84e2f96d2040430888fd1c5e308c5cc83d9185a119c67389b9144a2a9a5f6cbed13fe27f46284bed940227e44fb8c50979b2f347038d4f119234947978c3f17da140c4bd8dc497db349461f8d0912aa29346138c4316da3a4476f8adb1e5e2fb25e6c8c91a1234947488f2f187e304c63f8503184e2b6c5268c4312aa3b7c5b68bed97da002c47e8bcd15a63afc61183f312992fb66138d25187e29346218d091d222b6c5198f2f1dbe2fb46ec814719b229f42b38b6d1c4638bc75f84c1091e2536672894d1592345a684cf2f1a4a30fc684868f0e022f844bd8a4298d7111c1c08c6a9a1330b46928c3f130225fc6848f2f16e633b4464893b128226c44a18f1d18022d7463b4c0197c227e44fb8ab512f6243a5b9c97b14853cbe6928c3f16e63cba78ecebf15a62f82684cd091cb53cbe4b48d251d2230fc0808adb0ce63cbc4b78e611c1634144aa8b111eda35c45ae8165185a119c67389b91e3a187c6008e229e3b232459a8ad31d7e3c72672cb6d0c622532685cc330a0631fa72ac32b1ae1342622f8d0897b726fc4de8b59021e02bc5ed8c531ac92dce4bf898116e605945bc8e55185a217c22f8d0a957f15d428a8c6a9a1315cc5038d089e3b3c740808d049e3b3c7455f8e6102022de41178ce5135e3a5278ec165185930065cc8a25929a2e5c6844abf9736396a730cd251d223b7c4aa4f2f9a4a30fc6588b0b131926be4b789690ce604047b68d7116d2119c67389751372305c5538cf310362e644d78b8c9a0b2cbc7054a4f96d6293a73bcd2519d230fa4b5c96b1c512c6657285029ea3140c63f8c129513318430f8bf71a4a2a246b9895715fd31be75c8c12931f168c4c74b5186322952552cd2502ae2bfa75ac43d183a30841ad8d2511922b942818c7f1826381c48989311aee2bcc75a897b187d24964648e07122635dc57989771d6930de5b38b4316c22da45d94e6b887a2b026b1c157101e28c45a689ed167e3af4310830b1822278c6b18d97071610f45608a171441278e4f189e106f9326e6b18cdb1b2d2ce66928aff1826318461f8b391a4a25d461f4b39982e203c59c89791d712cd6464805d19362cd25c5c97b140127160d287411ae138c659587b50bd634ea64ecc9d14892bee57d89a09d4f370475349539b82254a738ce311ce12b5e6ab8ad701c61cfc4e24ad795ae0d6c61788d518592b4e50e8ad29cdf39bc4d04de39bc62682624cc491341339e6738b8a95572aac7354ec3943a3b0a784ca1d1e113b6650e8ed89d53268450e8ea895bb287456e4bff97fe355a6d3cda71341373650e8dcc9eab28747aa4f199e3226826d9ca1d1b652b0e50e8ac297f728745fd4eb1943a3ac26bcce311af139ce6e08e729d1b3a344d04e37943a38da598cb3113412b4656889a095072a0c61b4ddb9506376a56fcadf1341295652a89a0948329044d04bf997f226825cdcb9b13413a2e74589a0949b29344d04f159e2a268270dca1d1c353dae50e8f6a9c4f28747134e0b9c16) (q (ReplayFast.packedGroup 6 0x25ec5fc88f717da310c5f5856716de26cc7128d2117ee32246608503191e2c3c58b8b231b463d347028cb9187230225becb7d17a2349457f8b59146e3ac451e8b43101e3b04229816d001618446308de11a62384c5d48d9713a2301a5becdc917a2349457f8e5b16562d6451b8eb116fa26345a4880f1d82114c0b68bbf0c2223f417f8b9f14ca2a9452f8be3187e317c54f8ae50a0631fc5f78b171cda3a2c5c284a30d1e102c0e08ebb1baa3b345cb8e309cdb30b43cd8d3b00fe25ec736897e9513106c544498586c62b8a73bcd2515fe32fc68c84bf16d22f424b6cbc914522812684c857158538de6848e36991b2bd46464f0198923c0471b497f9b8e3db259aceab1d62349461f8b35185a3b246928aff12fe206c5b08ebd1a4a30fc5d3897912da36244bf862118c239dc6e48d25187e2e9c292898512f22fac5d08bf91b122bfc4bf8bdf131a3c645a88e911eda2c4476f8a91156232e46218ae504ae358c63a4e7791923b446698e771eda3b2c55f8c871d752cd64bf820104d62f42758c97f1dbe2afc7484e7792fe2d845a18b6714fa2a345938d311b2d26166e48eab1a4a2bfc61f897f17be26345cf898b12ce25b44bc898516ce145453e8a8d156232e47648ae516862d8475e862117ee2c9c1dc8d311b2e2324143843d1ced2c665ef8dc8922724dc610835b131a2c6448949379226309c2814913927a31fc609493d927a244c49b8eb0922f245c4898b3498072cec6014ca9995228747274f19926225fc6928c3f063239a44c28525040230b273bca831a5525fe6928c3f1cb61ed44bf8e77125e3cfa73bcdc912d225fc613850318fe304c7038d4f131a30746928c3f1cb61ed45d3897b12f22ac473b8a33170a1b2c47b8f1917d624bc6b88975183237144d98b59154a10a42e18ccb172e35ba4bfce5b131a25fc6358ae5155a349461f89691d221ed45d38e77199a1b2c47b8c2d1e322fac6b889b916f233ca556ceab1a4a30fc7648aad101e2bfa556ceab1a4a30fc764896d12f23ae46098c871d16381c6a78d25187e1ed45d3897b12d21b2c47b8f1917d624bc6b880531b8a2ab44f480950b863daa635cdc91a4a30fc4bc8e9117be31ac6928c3f0f6a2e9c4b4899f0a4a35c45f58ce913722de47394c6b99723334616497f92fe30b46928c3f12f631ac4a0893b13022df44bc8eb91cae3264609894493033aac6928ec9187d25fe4bf89811a4a30fc5d3852516f233ca736ceab128224ec6098c3318162a847364af795ee312456149399b922f7c5de8cb89a133124758498d931a34946848eb912f230fa4c6c98d182638e44b48aa71d56349449c8dc902ea264c609898d1c7225bc46489351a1234945a18b6110363d5461f8101149a38a46828b111eda2d9c4b689791d7a18846308b2719a6187c69b8ab118863b4471e83f113da3d2a49ccc3312ea30fa7aacdc902ea26346098e071a9e23247aa8939159a24d46848b97196230bc6e48cb1172e05d4609898d1c723a444648d09072224cc49a898d18262e5c76a8e37009a0e446588b8916f238ac5334933958624cc4458af903f2253c5994af99b922be467a8c431c9a2ac2617cc2d05421cbc71b8c2f1b922bc44a88ea51e4e3992617ceb1185e3a645154c2f82e22ac46108c43185e3b3c21a8b07033633f2732cc43156125466e48af110ae2544599cab11666310a715cc21188630bc20b8e2a9dab381c6a788c91eaa24e476a8acc99632e5c4c68c131c0e353c4648f5512722b3449a8631022a30b471b8ed598923ac406f8ed4931b349461f898d161632c249acb9b1cb528167038a051b4a368c49a8e65188924e649c893f1d612d5e2f28c6316ae17645a48c5894cf372460e8d09156234944bc8c3e96672ccc6464e139c1e299c7094d65937a26fc6b249578836255a6e7cae11c0d2cee59d8dcf129239446a78e0718261c0475c4b3b967630841ad8d2512f230fa59dcd4f1a5f309c2818c7f1826381a6e7cdcf1a5e0d6c6928979187d34be6a78e07182631fc2818c21184d32b65198b59101e2ff26e7c9491ca2373c75c8c7f0a06309c610835b185a312426c8cac9b9f353c6098e0695c32b8460949df93c2277c6e749db98ae357c6b289db167634ba4ecc7f70b8e35ba62ac8ad179231546954d6f9ade383a50acd491bcd3d8e51e8a151ec537266048eaa95c32b8463f4eab9d5637244ec88c917763a5c4a58ea917763a5c0878eaa97772eec4ec88c9148e368c7b789d9063223225ddca471776290c0578eaa9c8b333461e4af781be2bda653cf0d18fa111c6f94eab948e27644648eab1b462bcc4988ca71aed39562338e54994f276418c88c89d573aac6538c2106b639144b48a471776290c4bd8e009b13264c59785a31b112bde692899f00fe35c440b8ea6950730841ad8b97083613845414eab838a3aaa780caf71e0124be5958b50994f329c4978a47125235fc6d18ae9148e329c49789291afe368c5dd89d911922d2c52183191edd2ba65748c1c9aff37cc722896906b62df45238bbb13b223246bf8a43175e2f644ae8c1d13b223245238bbb1afe290c5d78bd913d62d0c775862114622d946a48bfb0d922aac652840319012f763108bc717ba2dbc5b68f4092bb27645c4895d134124a65238929183a3c7c74b8aa912522ba460e4aa98f8e368a78fc9d91192) (ReplayFast.packedGroup 6 0x2fb2751ca8116b22a8c61d8bbf1d7a3c1c3108d2517f23a8c7314a859842309c2818c1512f6290a540ca81150a3c1a74ccacd05fa3a645ea4a2d98423724613850317e1379e69289870016184450a8de7145a2abc79f8c3d16da29347314ec99686002c76486109acb35745f84d1996862db42708d190c3e123c764cc611e7e2e347644a15801628543084a059842309c2818d6514092f5e4f48b4316ba28cc2e18e0f17ae27b47b14a4f9686002c3088a4f18c235245c68de695f7349457d8ae71a72398c69a8ac6949f29ec5274d3596da2cf469a8bb3091d305e3ce8b4316ba28f45e485a7115a18846308c5318aa1ccc4ed8825164e29cc53e8c1714fa29ec53988ad0326277c4fc83f31b3e36840ab8a6b14e22f241858c111752114c6894c178c422f240ab879d1cf630ec5da8dc71545359663f8c129b87370c6b28c16955f303c5428aaf1761359661088c9184e140c6b28e95021e359274ac22f18fe304c74a831912622b426b2cd25119226fc4de8d6519b6100477e4cdb99b62a8c2008c3c9acb35946cc8de91d06398c78a84011df93c565cf8f1509822d745b68d1b1a6a339468b4f159546100461e4cdb984234940a38a33173e23245ae8cdb1c2e307447e8ae718463a0c78a8dcf1cc62b1c5adcb6d1a6932fe68c8cbf16d22dac6d084bf1bcd305e6e18b9f1466305c7558c211466370c5cf8c270a060e2c0a38b5b1dfa31fc6198b590a4e274c1858c611822324c63b8a0f154630ec0808e6b18392d6e6108a331b862e7c613850316b6002c6308f5b187d2d6e7558b5b18fe30ca60bcc21184e140c55b8ec318c23d6a6e1c8c912620c645a88b0b1aed336e1c581471466385c0058de114ea23f461182ff130e379c4688533180e336c6e18a691321302e74f8a429d9329cc6f3498d80162adc5adcb59146e2d6a61fcc211d56309c2818c7f186524de6108936995332a4610cc211a4b0d6c5becb7d1a4a30fc4c68ec9181625d460b4ec9931a349461f8b7d12f63b2475c8c17127a381c5ef8d4f015e2fb25efc98d18062f7c72d8d25187e25a44bd893d17da08bc5028af702ca30b2764ceab1a4a30fc5be8ec89d7334944ba8c3e931b23245ef8e5b1a4a30fc3da892e9d472dbc7514bdf9a4a2f7c4c68eb9122e30fa4c6cd25187e26346338ae50a0631fc48bceab16fa25d46194c679a4a30fc63384e116fa245c6098c1718fe10042818bf91991245e7558917185a2cbc2d38b9716fa39544648a8312ea309c6854e55940a302c6248969158639544b64d1b8c222d745968dd91a35319e6338b5d1d62245c6168d251cee187c2478c4115fe322469582871672302c61f8b2f1eda29f45b48f0b157a14346944b3998ce3ac45ae8e771672187a644cc671d622d7473b861f1672319c7588b5d122e30b46928c890a120b0c6058c3f16f225a472a898f1e022cbc5618f6d1ae229f46e08eec99132d747588c671cee0014644848f1a4a30fc5198dd91c2e2f440a38b69172625ec50049179d56349461f8bdf16fa245c6198eb902ca305c347870112f6280248bcd2512ea30fa5efcd25187e3aac5c18ec916fb37246928c3f16fa2f7c4c6891715ca25e465c49179a4a30fc4bc8dc916fa28c455889171c4a396c59a87d9154a349457f880f17ea2fdc1dc8c3f0f6a3a2c5fc8b8518860d4c694491796fa349421e85c3122e18846698ed1187e2e2c4bc8c6e922f349457f8d25122e1ec461f8dc91c4a396c5528b3516fa1ed47458bf9170a25e45588c431d7a0d4c2518b4d1c3d245e2e1843d1a4a245c75f8b3918062fb44bd8c3e9c4b2a247124b0f894e2b0a712caa51a4a2e3457f4a89954a2cd45b08a88966b37245be8bdf131a349459a8aa51c492cd659a8c2d16fa34945878c610c3e24e461f8a19184e2ef475c8c131742281c72a8b611cee25a45418e3897432df45de8eb9182628646138d25166a2c3c49c8c3f185a28c44c78c610c3e0c2c6088621178e362457f880f1742349457f8c27166a1ed44c58e5b1cd22d8473b8f6d15922a0c2708b6911922d045814ba197d62fe45d08c4313c6095c6b18edb16c2138473b4edb9cb624bc4648e391b2e3db44f985671db525b66b880df1d4d2ef66928979187d28666e48d25187e2df45ef8979197124e64c68ae516fa24e2587cdc916fa2f7c4c68b0f14322b945de8cb8961f2df45878c131d7234944bc8c3e961f37245188b7d17be26345878a31185a28a44b68c0b1d2225a457b8e5b171a2b6a587cae519722c3c464852712622fd418c8924961f381c6a7893d12ee2fb2647c1ad164928665188d250b862fd44078afe9cd339a44988e389c4b30fc57289791971263e6928525187d2a6e768861115352cbe597898e92272c1468e4f3f99a63cfa5becb7d12262d6451b8b431a4a38947588a3d1a4a1884630800b18ee37646d08a7d16d2286479f4e25971a2bfa79fcb271a623662489cd2510362bfa5becd251cb630fc3da8b7d125e23225bece5b1a4a30fc3da892f16fa29f44d48d2515fe396c5958b59146e3ac451e8b431d16244c5528cad192218845938d971a622dbc79f88ff18853cfe6e487b5184e3cfc281896917de35c458b88850a5a3482489ce5b1d161ed46928aff101e2df453e89a9165628dc7588b83131a244c60e8ae50a0631fc6098e071816353c4b48d710a5a))) (q (q (ReplayFast.packedGroup 6 0x38046f98e8d1d3e25dc5214da1987a2abc6fa4ec592f230f25fec527146223247758bfd1a72307276ccc270a0631fc6194e9b9b86309c74d8b19150232e476c8ec5184e370c58c8cb91b422abc5ab881b12f237d25abcc03184e140c6d08c7f18262abc6e18b19197225e452c862118c22d5c768861f17de2c4c7008b5b18c2187c3108c03184e140c63f8c13155e2d845bb89871b3e39f45738ed5195237cc17e8ce51d9e398a73ecc1d18c203dc73e8d4096b728145ad853f1cc637cc7268b791e4d3b16551897918793c9e5898f27191e2b0a52ccc270a0631fc6098b61147229647628e0f1dae28145bd85c317de2c6c6848c1d15ce32a417e8d5d160a2bc44ab8d1c96af318430f830b194618845b08b6b16ad34263c88d089b43370c61e8c27163225e465c4957835a2b0a73ecc610c3e188473e89571b413b6674d8c271b862c6465c897718292dae5188b6116863b5c3108c610c3e2daa60acc03184e140c5218c151db2292a5abcd9f0dc62d5c4c84b6b9da22dac53d8c631e7e2d9c6d04e9b9d362b1c4984e9b9b862ac4551897918792b1e4c38b9f137e26f45638e9b0c4236641c58e9b18c2187c1858c110c42149c5b08a31119233e46cf8c0705aa285c02d8e2d1cd6368460e8b671a4a2bf46ab4c0799f228846038a69132326446d04ac7984e140c63f8c329a732b9c69c8ac692632324498831916a22c2c6bb4dc39b862a8c75189751879370e7518dc312ea3bf26e1ca3316ba3a8c6e18c031b9e2e7c57089891316164c2008c1d045e2814568800b0c2223f46118e01187a2abc65f8b9709c2106c7318df3082e3232568ce1716f22e045688ca9145a2c7c3a78d5d05fa244a568c93115a12b866e18ea3184e140c5ae8a33153630544b98a429b9f300c6e78ae1130e373c6018c270a0608bc5028b1f12c22dec5fc89e912ce398c2708ad119521d3c5ae8a33153628f45f88c931c2e14cc17f8a15168e3882570cc1d15c22b7c6548b1f1b4e3b4c585892316f23512570c22f14092b4618c8ad09b9f309c2818b5d14662a6c60a89731485324e5198b5d17e22fbc70b800b0c2223f46f08be318462aec65f8d9713c2324a76acae710be3b52610cc211b9d34be6108d2e9d3f30845708e9e938b34944e249fb984227ea5ffcb7d17fd28766108a1d17552ac66108ab11b9138867108dc89e932df47a48d569de33bc47554e639a4a398a487c937121d309e6108c26986730cc7554c819a4a320260ecc21183932a6654893715992fbe5f78dc89837349460d8a4497e32fc46e44a8198423aac613850318fe30ca751ceab1842370c51e8c03184e140c5198ea3173e2a047558c211d462e7c6e18c03184e140c7618efd18fe15d46098c3317da040460e8bd717153b0e6108b5d173e28cc6018c270a062a6c7618c91184224dc6548a3316ba28f44f48b69149e2a9c6ec8e17045e05945bc8bd7145a28146f98c1d15ce3a62648cc211316261c5cf8a3316ba32446018c270a062a6c60a8a4317162e346108d25126e32a45198b5d1922309c2818a9b147a305c68c8a051cc63dbc57a8acd161e31fc6094b8d983a2e3457d8c7f18252bee6108937195234946018c270a062d7454d8c1514861cdc5a18e27147a2de457d8acd159e24840df8cfd1c6e12ac69a8e62971b33045298b8d177e38043108c611be639f46d04a81954631fc5408c1318662d6465b8efd194e2fb460a8c3b02023af460e862117a6004c4bd8a430b862d0c4ef8d971a622a345978c7c996f37246108b591b86309c2818c7f18262a0465b8aa31e1a2e7c5198a9b19222fbc61d880f1d7a2efc6308bb10016385c5bc8b81187a040460e8e7f045e05945028df318922b0c242856317822dc46154e7f9842309c2818c1512f6290a76fca8d1a612da65a18b5d14662a6c51e8a53171a2efc3108da116d229f479f4cc1987a2abc6fa4b0f98423724613850317de35742b68b0e97173084613850318fe304c5c54ea39d5630846e18c03184e140c7518efd18fe304c6198b4316b233046108d251686300c5d38c270a06172c76f8bed182a39fc4bd8a43175a1e7440d8c1d1876117c5f58d89176e014c640809514e92eb669285cb1dbe15d428a8e7f16b22d0c5d385251b122fac5d68bb100a6320404a8a751ae630ec5fb8ebc99832a8c5408c3b101e2fb460a8ca712f6290c6608c211dfa309c2818c7f18262fb45198a3d0c423c1c6538efd14fe2cbc63e4f07951e3c1a660ccad19823074502885f18693a8e7558c211466370c61385031d46308449b8ca9146628f46018c270a062d7454d8ec3168632743ce881b183a379c70b8b79145a382c1178165140a39ec42f8e9915e618546878d77161225aa705cc21126e32a46018c270a0630545218e0b02ea24b410a8b0b1aee2b345678921181932766928c21126e32a46e489871686300c613850314662d7454d8a3d19222fe47318b6d1a6a34645028c1d193a382c5668b0b1d92385c5bc8d649d473c345518cb718fe30cc5a18b5915362a047518c3d1876055c60e8a8514662a6c51e86111c1634145888c7d14fa3cfa542cec116f22ec4542822f02ca28146f98a0710be339c22f89b91a212a3e5478a8d1e7d329e7868ca71be626a41c08f069cff39ec6f98a531cfd29d64f48a33147a352422286a514e92fb649b810f12f6) (ReplayFast.packedGroup 6 0x314c3108c55115a2d7c5a1894b13b6277c4ec8a3d16ca344a4ecc9d9164d2e0e55889791879257e4af8ab09b4b2ac461385031c4e31fc6198da512922ac45c189f51192309c2818c7f18263a0c731897715ce2bcc5218c1d1c7e10f43c88cbb17de349c3108c6117ee36545e380f707723abc68a4da59b4a25dc5214b8397062ac64c68ab11e6e02bc5a28d2f1a9d2d164fc89f715622ad45a2897318d92ac65588b45119225d456f8c1c92eb25d45208975174a3bf46604a41919229045518c3c99832634660853316ba23247418e6310a62cfc12b84e116da2f12660c97519812d165a28a811e6e26345ac8cd30c4228c46eb8cad166e384a6ebc9f713f226346eb8d5f1b9a28dc53c89871ad92cde4c68cd310fe02bc2d08b369e6f263450e8f36968b2ac45a2898d119227ac60e80af184e140c71385a115ce36945218a3f12f62e6c5518c3c93d7263474f85a113d602bc51f8b43146623246138503087a3ccc3108c6117ee35241dc8e811b3e055c1438d2b172e27147b78c7f18253dbe61385031c4e3dbc7a08af31e1a2c8c65e4f0d9e1a37cc5978a0701be3a9c72c4f419b4a25ec5214f6f929238fc7238a4306323dba6cfc9871b3d27164c68c3d1c0227147a08aa31be6376c7318b3f04ae2dbc63a4b45984e140c63f8c32946f263474f89eb146e2d146b38a731ad927d64fa898c929325244c649f793ee263274fcb65131927e64fc898d931a25c474f8c03184e305458c8cb91476302c5d3898d0a0632a474d8a41131932a66548aaf045e28147698b7b0e9e2fbc5f88b53165a002c30888fd1bc22f8c7624c15919226345208e9a9d3f3a7c60a897313193a7e464898d14823a6a605cc2718163a7c58c8cb918062d2c74d898d1642309c2818aaf12ea30f46608b2b14aa2fe469086a10d9623dc7318e6f13962ed44d989b5110a2dbc2b38d79126e327c55c4d7997de08bc5f88c810bca281404a847f1af228846078d2d08892d2e74d8a4113192abe4c682891d353a7e464898d14823a6a605c98d1816232474d8a411319302e4b98c14931b3a6c4c68c0b1d3e039c61e4c0b98162abc5a58a8117b628e474d898d163a309c2818b9b13d230742e18db312f2330440781571c362fd44ef862116f22f1c6cb8b2513e62e047378b311732398c1a98c1a97032e045a189cb176a12e45b38a7d17de2d5456e4db39d3626345408b4b17b636cc4bc8e009b672e6c60e85c31b66309c2818c0b18fe304c5578b1d1be6371c7ab89cb176a2c944bc89b7097237d41f48e7117de055c5618e631dae3c042b38bdc981726344bc8c3c96972f6c5408e9b16962e6c60e4bdb931a3a6c5ed898d1816263474d8c270a0623245a88c3d1c02330463f8c1317363a3460e8df3050e3a6c5cd8c1d150228c4464892f173e28a45fb83191d6a2abc595898d163a1f6463c8b970892378c6818bff0b3e272a5edc0e71d3e30f2605c97718293a7e01081531395378e74d8de31d3e25dc5214e8d9d1a25dc605498d95022ac45a18e9b173630745958987174a28f451b8b59131a2f6c2e18bc119023b045d38e451d362e6c60e85c308522d6451b8b2b0f6a3a2c3d18beb170a1b2c0298e6f13962edc559822f1ade28145cb8b231a7539166608e4514a6203c6568e1b0c42277c6cb8edf1e813b0660e85c308522f6c5ac8a3716863a6c1178ec102ca28146568e0f1cf62c8c03f8cc1173e1e6c69d498d96b228dc51e8b431d362e6c60e8ba5131a2d447228a8f1d362e6c60e8f3318c22ada547ccc1195a18847688a8e931b2d6451b8a3d16863a6c5cd8c1d1806309c281898d15b22a6c60a897b1982294c0ab8cad177e18846308bf71ae6002c4d48a7d1c2e3cfc7008c3d145a2dbc4e58b17110a398c63f8c1315ea28144128df3102e39c25a8ce9b16561ed45a8897b11923052547ca8f1e81263651b8e9b119226344978c61173e3d6a5e0c09513d22d6451b8a3d1686170c5e08985101e240c52e8192981f39147008df29397272c6074ec193d228f4519862118c22fdc5e98d490016004c70b8ec115c635cc4098e4895eb2bd454b8b0f19512ade4c68ab7146e23244df89bd18422ff4310830b0a4e13641c58c11193634e454a8c1d141e10f46024bfd98422ff256ccb2d042e2b640054bfd96b22ff274dcc271d36370c58c897119713a6e6018dc31d363b64540891d184e2c6465c8e4b184e28e45a18b1919722d844f48a590c420c2c6308bd319463044399829d002625e46848a050e4614fc58982171d8a2a644f089ef13e2315c3ee8b7e93c3365c4f08ae30fee33dc5b38b26962728e45b08c27163232e452c86210616328c6088ba712f23424502872316f214fc630829d0e66140c63f8c1316862fbc5898f27164a398c5c08b6d022a2cf45d98c57186e288c6cb89e100fa2a5467b4e4b954625e461e491d984e370c76c8b19197225dc60a4d0996c2309c2818c7f18262e9c58d8d09164a2e0448e8b1b184e140c63f8c131a122c9410b880f17de06b425c8ac31c962edc4c38d9e923b24746cb89ed157630dc5f781ad1586392c5da8c3c94b3296440d89791b413b1655d891d1b2d3b6674d8ed91b863b145588aa312f230f2762cec503ea28e44df89bd0a4e1b747498621061636646088cf9130e283c5098d9f1b7e29ac5104ec5956223247628c8512f2)) (q (ReplayFast.packedGroup 3 0xeb460e895f15ce391c4bc8e011be6098c5438ab1131a0e4413186dd146a279c3108bd3178e004c5718a0d141217841bc8c8104be33cc6888417172e15cc7318d3316da2a8a543ca871de2323c5f749f9956225e461e4da59b4a27e45588ab512ee27da561cc271ea22b0a4fbc9f713f6243c2818e271a9d36964c68ab1129236944648c270a0631fc6098c3314623bac4438c61138a26344a48ab11b4a309c2818c7f18663bac6308733110e1fcc5af8c13170625dc4bc8a431c7e257c7008df307223d241318ea712a6168c4e549c5983a25dc4bc8a43138a380471f85a70f3a37cc5ce8bc917a6004c63080f70e66) (ReplayFast.packedGroup 2 0x1b4a25c45584da59b4a304c6d28c270a063a7c4c682971b493a7e74f8c7f1865304e5588c13140a2c6c4a48791158630f44bc895f1c022c946f983e91b12272a61ecab112f230f2561c3ad131925264a48ac298270a5c4c64e9f9d3e26344a48ab11192309c2818c7f182607d44f389f9161a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080020000000000000460000020040402400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080020000000000000460000020040402400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b24 : plus l z d 24 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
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
    exact eq.mpr (j10.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,49,58,66,77,101,102,106,161,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b24,b29,b33,b38,b50,b51,b53,b80,b87,b93,b102,b120,b121]) rfl
