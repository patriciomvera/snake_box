import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4465183)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 35738356211743) (leaf 1228113899115955198962762645616)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4325753)) (leaf 629)) (.fork (leaf 693292364427837485998026178580) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 762606125262424593148619816980)) (leaf 98416693764227)) (.fork (leaf 124802288099427) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4325659) (leaf 97318390292525)) (leaf 112713566560333)) (.fork (leaf 583) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 42280214599)) (leaf 136905372803303)) (.fork (.fork (leaf 54663675) (leaf 1030033818471898054197563752480)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 105015105904783)) (leaf 111610833232003)) (.fork (leaf 631) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 45099130993)) (leaf 1084509830362490931464203714614)) (.fork (leaf 137997233119323) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4456841)) (leaf 67626341195803)) (.fork (leaf 136905372803273) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4424137)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 57465681) (leaf 732911281978543932467369508872)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4538837) (leaf 67627817787491)) (leaf 673482905652376172523805573128)) (.fork (leaf 4432411) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 50064736314)) (leaf 443509318355)) (.fork (leaf 136905641205941) (leaf 4440451))) (.fork (.fork (.fork (leaf 4374809) (leaf 812149115899509319876720754696)) (leaf 4456865)) (.fork (leaf 4555177) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4456951)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4473257)) (leaf 5021748))) (.fork (.fork (.fork (leaf 51809779796) (leaf 577)) (leaf 4391251)) (.fork (leaf 100617059360903) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 66524279136309)) (leaf 45631544647683)) (.fork (leaf 57105189) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 49796268086) (leaf 54843921)) (leaf 4301323)) (.fork (leaf 68727329169461) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1138976170883411369896697168012)) (leaf 24740152582149)) (.fork (.fork (leaf 135805190037703) (leaf 1129071441495734758279226654792)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 673) (leaf 454113813233)) (leaf 4456879)) (.fork (leaf 128106594902153) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1049828770395719859609753681960)) (leaf 4309253)) (.fork (leaf 4276505) (leaf 55777923))) (.fork (.fork (.fork (leaf 54352341) (leaf 35736342732825)) (leaf 136901614280857)) (.fork (leaf 46734143692805) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 136904298930391)) (leaf 4506061)) (.fork (.fork (leaf 4276503) (leaf 47832447000599)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4260137) (leaf 44535522664463)) (leaf 4571547)) (.fork (leaf 141303956250817) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1257824460501553204927940493436)) (leaf 106114751766673)) (.fork (leaf 70926889607261) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 58384741) (leaf 4506057)) (leaf 14844816416771)) (.fork (leaf 100615985488007) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 132506252353741)) (leaf 96217938911367)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 85218258296859)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 673482905652448238364382052364)) (leaf 58383297)) (.fork (leaf 123709085556881) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 35736342749209)) (leaf 4555181)) (.fork (leaf 4440475) (leaf 58384695))) (.fork (.fork (.fork (leaf 53926305) (leaf 124806046703747)) (leaf 1084509830362490931463398277174)) (.fork (leaf 101716973494325) (leaf 112705109844037))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 101717107974297)) (leaf 1247920940039705215139034103928)) (.fork (leaf 141304224751841) (leaf 4456919))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 46734412161093)) (leaf 4596271)) (.fork (leaf 136901614297269) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 119311307448473)) (leaf 130304007577645)) (.fork (leaf 443643552467) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 57056031) (leaf 70927023824991)) (leaf 55433817)) (.fork (leaf 1129071441495703231432567619656) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 455858856691)) (leaf 4227373)) (.fork (.fork (leaf 4424109) (leaf 99517815234611)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4440571)) (leaf 67627683438675)) (.fork (leaf 4473319) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 881482221023039860632889884708)) (leaf 965653078595662189055595044870)) (.fork (leaf 4489679) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4440501)) (leaf 70926889394241)) (.fork (leaf 56908557) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53332555735117)) (leaf 645)) (.fork (.fork (leaf 130303739125805) (leaf 138003542139035)) (leaf 4309291))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4342041)) (leaf 99513654485013)) (.fork (leaf 68727597867061) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4489633)) (leaf 114912455172233)) (.fork (leaf 44) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 450892194535) (leaf 53332555702301)) (leaf 1129071441495734758279361364040)) (.fork (leaf 141302345244833) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 127008962797667)) (leaf 68726792233005)) (.fork (.fork (leaf 4325683) (leaf 7129)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 136903762043093)) (leaf 445254361817)) (.fork (leaf 464449839883) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 53332690001999)) (leaf 53331750412361)) (.fork (leaf 99509896388629) (leaf 47245819920))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 443777786579)) (leaf 4473301)) (.fork (leaf 4358501) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 85214097530899)) (leaf 54876693)) (.fork (leaf 105014032031895) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4407755)) (leaf 841863303177095435342177665044)) (.fork (leaf 70927023611969) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4489713)) (leaf 4588001)) (.fork (leaf 4407767) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 836910939368709853920291733522)) (leaf 4309293)) (.fork (leaf 4342105) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 68725987057749)) (leaf 434515632827)) (.fork (.fork (leaf 140202833862871) (leaf 4260113)) (leaf 4506063))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 92919001325703)) (leaf 4342043)) (.fork (leaf 132503030833297) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 119311441764563)) (leaf 4260193)) (.fork (leaf 647) (leaf 4424141))) (.fork (.fork (.fork (leaf 476933612333) (leaf 53332287234073)) (leaf 54122937)) (.fork (leaf 4497955) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 673482904471784551806394269704)) (leaf 99509627953173)) (.fork (.fork (leaf 42334217707533) (leaf 4456849)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4489723) (leaf 827006209981051255601953849414)) (leaf 42336097181701)) (.fork (leaf 138004481728715) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 127008828350631)) (leaf 955748349207967563039883952259)) (.fork (leaf 53332689936415) (leaf 133))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 29139004465157)) (leaf 4522465)) (.fork (leaf 35737953558581) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1158785629216065251710269030484)) (leaf 99517413531813)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 657)) (leaf 4538755))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 53331750395921)) (leaf 4210959)) (.fork (leaf 4588027) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 66526963769429)) (leaf 69827243532351)) (.fork (leaf 64328477483107) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4440523) (leaf 135804250415303)) (leaf 4456945)) (.fork (leaf 48934106505241) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1238016210762704572061983604852)) (leaf 70926889607285)) (.fork (leaf 812149115309177476872504115208) (leaf 681))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 1247920940039705221737177874552)) (leaf 599)) (.fork (leaf 4211023) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 14844950634499)) (leaf 51944013910)) (.fork (leaf 124805644050563) (leaf 4440565))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 110512261243017)) (leaf 435857973953)) (.fork (leaf 80814775779332) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 118210990497927)) (leaf 72019286728707)) (.fork (.fork (leaf 4424097) (leaf 4571567)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 72019286745091)) (leaf 436126442177)) (.fork (leaf 66527500738601) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 466060649233)) (leaf 53332690001951)) (.fork (leaf 113811198697607) (leaf 4522493))) (.fork (.fork (.fork (leaf 56367819) (leaf 48934106112023)) (leaf 4227333)) (.fork (leaf 4522457) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53385567)) (leaf 457066963705)) (.fork (.fork (leaf 4276601) (leaf 103916265447477)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 140204578889967)) (leaf 53332689952847)) (.fork (leaf 437334549187) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1143928535577249675704961974350)) (leaf 35737953542169)) (.fork (leaf 1049843277800734667185862017064) (leaf 4555183))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4440525)) (leaf 89620063739907)) (.fork (leaf 871577492225609516479488393248) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 4 2 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 29139004497941)) (leaf 141304358772929)) (.fork (.fork (leaf 67626206978075) (leaf 4555255)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 21442020302851)) (leaf 4358463)) (.fork (leaf 4456905) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 85222151577731)) (leaf 1143928535060736335292688089166)) (.fork (leaf 57662313) (leaf 56711925))) (.fork (.fork (.fork (leaf 4571543) (leaf 4366867)) (leaf 74225826193411)) (.fork (leaf 4243835) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 478275953455)) (leaf 46732801122309)) (.fork (leaf 53205321) (leaf 53002939))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4563499)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53332287348809) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 970595771292620742025836265480)) (leaf 46843117578)) (.fork (leaf 66526426865689) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4506083) (leaf 132506252353737)) (leaf 72018749874179)) (.fork (leaf 57449295) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 123708011454623)) (leaf 615)) (.fork (.fork (leaf 17043571204103) (leaf 132507057823917)) (leaf 4211007))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 625)) (leaf 141304224555201)) (.fork (leaf 4588017) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 841863304062557166928214507588)) (leaf 57730333810761)) (.fork (leaf 457201197817) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 88521357615247)) (leaf 671)) (.fork (leaf 55073325) (leaf 4538761))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 138004750229731)) (leaf 4407731)) (.fork (.fork (leaf 47834058006599) (leaf 55531042086981)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 58384681) (leaf 649)) (leaf 30238650343447)) (.fork (leaf 18143888236565) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 127007486189767)) (leaf 4456961)) (.fork (leaf 50601672770) (leaf 56498907))) (.fork (.fork (.fork (leaf 4571561) (leaf 120406926254107)) (leaf 46440415236)) (.fork (leaf 4391263) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 72019286777859)) (leaf 4407759)) (.fork (.fork (leaf 56548065) (leaf 106115288703129)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 53598585) (leaf 445120127705)) (leaf 85214231765019)) (.fork (leaf 58384693) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 57072417)) (leaf 4440573)) (.fork (leaf 99515801968661) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4268551)) (leaf 970605442699177659059233914888)) (.fork (leaf 4276533) (leaf 141300197744801))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 441898509007)) (leaf 98)) (.fork (leaf 4227457) (leaf 460288582399))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 4358443)) (leaf 4571537)) (.fork (leaf 112711552868493) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4243741)) (leaf 1158785629363639204299945443412)) (.fork (leaf 44535523123217) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 118207768879239)) (leaf 41877512257)) (.fork (leaf 56531679) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 42951385169)) (leaf 4210967)) (.fork (.fork (leaf 69827243728991) (leaf 89619258433539)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 114912724066501)) (leaf 469282267927)) (.fork (leaf 641) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 451026428647)) (leaf 35736342749201)) (.fork (leaf 100617059377319) (leaf 4211015))) (.fork (.fork (.fork (leaf 4325695) (leaf 34638307581975)) (leaf 132506789159081)) (.fork (leaf 4424129) (leaf 668530540958600925356526526474))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70926620958809)) (leaf 53778831)) (.fork (.fork (leaf 4292909) (leaf 112705378295877)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4563499) (leaf 136904835915945)) (leaf 52231030431771)) (.fork (leaf 4210951) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 76424849481731)) (leaf 4530727)) (.fork (leaf 95115071037453) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4424185) (leaf 4465183)) (leaf 87421577486363)) (.fork (leaf 1059748007188411278803332268172) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 54712833)) (leaf 139100905971885)) (.fork (.fork (leaf 107211712913411) (leaf 1262776220732490710621275799678)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53332287299657)) (leaf 931005867666333555936184696888)) (.fork (leaf 4325697) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 139103322218709)) (leaf 4538785)) (.fork (leaf 34636696870935) (leaf 4374825))) (.fork (.fork (.fork (leaf 4407775) (leaf 53331750412305)) (leaf 135805190037671)) (.fork (leaf 4473315) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 55974555)) (leaf 132505178546321)) (.fork (leaf 21441483431939) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4522395)) (leaf 95115071070253)) (.fork (leaf 16079734143533146123) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 97318390276241)) (leaf 114912724066449)) (.fork (leaf 4325729) (leaf 55990941))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 130304812884013)) (leaf 4325655)) (.fork (leaf 123709622493385) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4407683)) (leaf 114912724033613)) (.fork (.fork (leaf 4424177) (leaf 1105924)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4506029) (leaf 53328528744465)) (leaf 138004616012003)) (.fork (leaf 99509359501333) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 688339999733990172990103502854)) (leaf 69823350956063)) (.fork (leaf 53795217) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 4473303)) (leaf 53331750412365)) (.fork (leaf 58384761) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 931005867666333557035696324664)) (leaf 4587977)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 841863304062557166928214392852)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4325757) (leaf 123708011454617)) (leaf 55056939)) (.fork (leaf 132505178595533) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 43431850270727)) (leaf 136904835801289)) (.fork (leaf 53330676293663) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4571585) (leaf 4374849)) (leaf 54680061)) (.fork (leaf 437603017411) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 135805324288227)) (leaf 127008023044231)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53975463)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 127005338443943)) (leaf 53332287299617)) (.fork (leaf 70927023825015) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136904835670185)) (leaf 127008023060679)) (.fork (leaf 127008828317795) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4538779) (leaf 643)) (leaf 470758843163)) (.fork (leaf 85214231748619) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 99517816152117)) (leaf 124808194449539)) (.fork (leaf 673482905652448238364382035976) (leaf 4210983))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 58384737)) (leaf 91819355463811)) (.fork (leaf 473577759523) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4227369)) (leaf 87421443301511)) (.fork (leaf 4235779) (leaf 57826173))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 112713163448397)) (leaf 121510062301261)) (.fork (leaf 4424161) (leaf 4210947))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 693292364427837482149534138376)) (leaf 58384647)) (.fork (.fork (leaf 44535523156041) (leaf 57432909)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 4276485) (leaf 141303956299993)) (leaf 110512261111943)) (.fork (leaf 127007083520135) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 51132727140421)) (leaf 55253571)) (.fork (leaf 70927023349823) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 97318389293101)) (leaf 112707257376845)) (.fork (leaf 101716972740661) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 92919001391241)) (leaf 4407703)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 473711993635)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 53332287348821)) (leaf 53942691)) (.fork (leaf 110511187435657) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 443375084243)) (leaf 639)) (.fork (leaf 1247920940039705221736103870584) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 53762445)) (leaf 136903762026697)) (.fork (leaf 101716973658265) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 56695539)) (leaf 66526426767385)) (.fork (.fork (leaf 132503030849709) (leaf 931005867666333557036501762104)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 469148033815)) (leaf 140200686117039)) (.fork (leaf 4374813) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4588003)) (leaf 727958917284696619459513999394)) (.fork (leaf 106113677861009) (leaf 4473289))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115557138605)) (leaf 473980461859)) (.fork (leaf 140204713140347) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 127004935774343)) (leaf 464718308107)) (.fork (leaf 92918464454791) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 55450203) (leaf 99509359386645)) (leaf 4456953)) (.fork (leaf 58399683) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 140202833862863)) (leaf 4407743)) (.fork (leaf 4374789) (leaf 478410187567))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 737863646672391243276268879882)) (leaf 58384669)) (.fork (leaf 1228113899115955198964373258352) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4555249)) (leaf 4522421)) (.fork (.fork (leaf 55614063) (leaf 4309321)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 54139323) (leaf 42334217674757)) (leaf 851768033450251791294591041608)) (.fork (leaf 439213826761) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 26)) (leaf 70926620958785)) (.fork (leaf 132506789404841) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4587983) (leaf 112707257475149)) (leaf 871577492225609516479488393296)) (.fork (leaf 123709085196433) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4374811)) (leaf 57645927)) (.fork (.fork (leaf 51407077454) (leaf 4489665)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4571575)) (leaf 56892171)) (.fork (leaf 76425118900227) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4522453)) (leaf 53332555767885)) (.fork (leaf 117111747322053) (leaf 4571545))) (.fork (.fork (.fork (leaf 122) (leaf 140203907735783)) (leaf 125909315919971)) (.fork (leaf 455456154355) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 137997233135739)) (leaf 54303183)) (.fork (.fork (leaf 130307497500845) (leaf 4342031)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4399639)) (.fork (leaf 137997098901619) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 112705378295821)) (leaf 846815667870933741150711365654)) (.fork (leaf 464852542219) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 58039191)) (leaf 31339772813337)) (.fork (leaf 593) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 43891023967)) (leaf 58384717)) (.fork (leaf 123709622509781) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 57285435) (leaf 55040553)) (leaf 4555235)) (.fork (leaf 655) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 107212249784323)) (leaf 4522491)) (.fork (leaf 1143928535577249675705230868558) (leaf 44025258081))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 135805726941411)) (leaf 24740957888517)) (.fork (leaf 132507057627309) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1084492905179650891422031331382)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4440533) (leaf 119311441666201)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4358445)) (leaf 822024830477183337389646970892)) (.fork (leaf 1005271995260933923337441165334) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 55531042054213)) (leaf 52822711)) (.fork (leaf 44535388905489) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 5021876)) (leaf 85218258313243)) (.fork (leaf 30238247673863) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 648721082183211673325238550535)) (leaf 4505993)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 109410601984131)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4227393) (leaf 15971647750865510403)) (leaf 4596271)) (.fork (leaf 1228113899115946189564484649072) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 57990033)) (leaf 439079592649)) (.fork (leaf 140204578660475) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4374827) (leaf 99509896421429)) (leaf 139104127393965)) (.fork (leaf 473846227747) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 88520417992841)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 123709622493337) (leaf 53332287348761)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 16084304263614980227)) (leaf 114912858317001)) (.fork (leaf 29138736029701) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 40266702889)) (leaf 136905775440087)) (.fork (leaf 4530727) (leaf 4358465))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4260135)) (leaf 69827243728959)) (.fork (leaf 55530505150469) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 16084238292916330507)) (leaf 4210987)) (.fork (leaf 469013799703) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 112706183602251)) (leaf 139105067163771)) (.fork (leaf 85214097530891) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 123705863954585)) (leaf 4276521)) (.fork (leaf 56187573) (leaf 88520954929289))) (.fork (.fork (.fork (leaf 40132468775) (leaf 58384705)) (leaf 4268551)) (.fork (leaf 4243763) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 123709622395033)) (leaf 35736342732817)) (.fork (.fork (leaf 53565813) (leaf 140200551833759)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4522401) (leaf 53221707)) (leaf 66527500640329)) (.fork (leaf 53332555767837) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4358523)) (leaf 45501833335)) (.fork (leaf 4571529) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 141304358904033)) (leaf 727958917284696619459446849542)) (.fork (leaf 4424105) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 123709085573325)) (leaf 52229017165851)) (.fork (.fork (leaf 4571573) (leaf 140204577906811)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 139104664461493)) (leaf 129207851311203)) (.fork (leaf 105015642808479) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 55630449)) (leaf 4325661)) (.fork (leaf 53008689) (leaf 54483429))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 47380054034)) (leaf 4571535)) (.fork (leaf 970605443289509498214958530568) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4391293)) (leaf 58186665)) (.fork (.fork (leaf 7194383321030331514884) (leaf 33538661785629)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1242968575382764907675556167798)) (leaf 101717107974313)) (.fork (leaf 1158785629363652716749034520660) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1163730740281207899548793618518)) (leaf 693292364427837485998026178568)) (.fork (leaf 48051224604) (leaf 42414448713))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 693292363247137775041065943048)) (leaf 106113677910169)) (.fork (leaf 4432411) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 57809787)) (leaf 688339999733990172990170652690)) (.fork (leaf 461496689413) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1049843277800703140339202981928)) (leaf 123709890928845)) (.fork (leaf 1030033819615609698666218127392) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 46574649350)) (leaf 131407277777123)) (.fork (leaf 58022805) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 437468783299)) (leaf 35736342700049)) (.fork (leaf 792339658304644129070137081888) (leaf 4571553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 66527500738633)) (leaf 138004481663099)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 141303419248833)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 103915728511021)) (leaf 53330676293649)) (.fork (leaf 53823291506) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 47830836387863)) (leaf 139103322218701)) (.fork (leaf 444985893593) (leaf 4235779))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 125908377215173)) (leaf 53332287332425)) (.fork (leaf 83022322917507) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 67627683438643)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 58384665) (leaf 585)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4292893) (leaf 70927023808609)) (leaf 1030033819615609697566438064160)) (.fork (leaf 121509793800269) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 140204444672215)) (leaf 140202833862815)) (.fork (leaf 58384725) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 57629541)) (leaf 4227357)) (.fork (leaf 665) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 4292929)) (leaf 35737416605737)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 127005338427527)) (leaf 55827081))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 141304224686305)) (leaf 985462536780692576485103419406)) (.fork (leaf 120406926319643) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 55237185)) (leaf 70926621139049)) (.fork (leaf 575) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 46173003905)) (leaf 4440493)) (.fork (leaf 4555201) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 48934106603545)) (leaf 129208120270947)) (.fork (leaf 53330676293661) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 42145980485) (leaf 34636696870927)) (leaf 250)) (.fork (leaf 140204578824383) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 438945358537)) (leaf 4260161)) (.fork (leaf 141304358969569) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4538769) (leaf 137997098901595)) (leaf 4407803)) (.fork (leaf 106114751783085) (leaf 141304358969585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 132504104607917)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 31339772813353) (leaf 56515293)) (leaf 54335955))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 767577834835439091427274276902)) (leaf 123709622509769)) (.fork (leaf 57613155) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 139105067032699)) (leaf 56171187)) (.fork (leaf 4522423) (leaf 53746059))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1064700371882249584611597336622)) (leaf 69823350956087)) (.fork (leaf 935920755438411884356153589818) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4522393)) (leaf 68725718556749)) (.fork (.fork (leaf 453979579121) (leaf 4407779)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 85221748859011)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4260169) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 53286355050)) (leaf 136904298930377)) (.fork (leaf 1079557465668652625655670014100) (leaf 4227345))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 464584073995)) (leaf 792339655980340863884071403552)) (.fork (leaf 635) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4555259)) (leaf 53331750395977)) (.fork (.fork (leaf 4374801) (leaf 871577492225609516479219892256)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4506097) (leaf 4538831)) (leaf 55958169)) (.fork (leaf 130303739076653) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4243717)) (leaf 4587989)) (.fork (leaf 141300197695649) (leaf 4440517))) (.fork (.fork (.fork (leaf 4571523) (leaf 4555261)) (leaf 53582199)) (.fork (leaf 138003407855771) (leaf 59930430972003))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 30239321546759)) (leaf 4440531)) (.fork (leaf 4210971) (leaf 4342113))) (.fork (.fork (.fork (leaf 4407727) (leaf 137996964618331)) (leaf 452368769771)) (.fork (leaf 53959077) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 87421577420827)) (leaf 4358525)) (.fork (leaf 136905775308983) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4456959) (leaf 633)) (leaf 110510650499207)) (.fork (leaf 4309265) (leaf 70926621139033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 66524816023605)) (leaf 55401045)) (.fork (.fork (leaf 53017886822) (leaf 51129505521691)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4227425) (leaf 43435608825863)) (leaf 39035280089091)) (.fork (leaf 31339638497305) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4473337)) (leaf 57088803)) (.fork (leaf 58203051) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 53025075)) (leaf 56138415)) (.fork (leaf 48856629288) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 141303956250849)) (leaf 29140078370853)) (.fork (.fork (leaf 4243837) (leaf 56924943)) (leaf 172))) (.fork (.fork (.fork (leaf 54696447) (leaf 457335431929)) (leaf 131407143362735)) (.fork (leaf 4506031) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 4489645)) (leaf 123705863954577)) (.fork (leaf 4522451) (leaf 4276553))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 18144022454287)) (leaf 463241732871)) (.fork (leaf 4424149) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4309289)) (leaf 5014110)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 70926889590881)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 42817151055) (leaf 461630923525)) (leaf 4407799)) (.fork (leaf 4358441) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 52642485)) (leaf 58006419)) (.fork (leaf 140203907735727) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 140204310323383)) (leaf 455590388467)) (.fork (leaf 4506001) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4260111)) (leaf 137997233119347)) (.fork (leaf 1064685864255900868649226977326) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 56875785)) (leaf 4325755)) (.fork (leaf 132506789388457) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 67626072694811)) (leaf 58384685)) (.fork (leaf 45636067449) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1158785629363652716749034913876)) (leaf 4522389)) (.fork (leaf 80823433846787) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4342045)) (leaf 122606352326811)) (.fork (.fork (leaf 88521357598865) (leaf 54499815)) (leaf 4342019))) (.fork (.fork (.fork (leaf 4424189) (leaf 130306155323469)) (leaf 461765157637)) (.fork (leaf 136904298930329) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 124807791796355)) (leaf 87420906365063)) (.fork (leaf 55528894341157) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 68726792429613)) (leaf 140204444672231)) (.fork (leaf 130) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 53331750363153)) (leaf 132507192058031)) (.fork (.fork (leaf 623) (leaf 4555257)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4571571)) (leaf 95111044505643)) (.fork (leaf 931005867408065628105368862776) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1084509830141125496230477217846)) (leaf 120407194820635)) (.fork (leaf 112707257344069) (leaf 4522487))) (.fork (.fork (.fork (leaf 4391269) (leaf 125909316690019)) (leaf 732911280207620468745741565960)) (.fork (leaf 121509793341517) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 100615985504407)) (leaf 54494462076)) (.fork (.fork (leaf 4489697) (leaf 4309327)) (leaf 4489627))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 58219437)) (leaf 653)) (.fork (leaf 52212482138) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 56154801)) (leaf 43432789811215)) (.fork (leaf 4292907) (leaf 53401953))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 66524279119897)) (leaf 106114751766697)) (.fork (leaf 48933703852101) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 39058595863)) (leaf 44535388905541)) (.fork (leaf 106115691372719) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 72018481422339)) (leaf 18144022437905)) (.fork (leaf 99517816021045) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 123709085556937)) (leaf 454248047345)) (.fork (leaf 4489725) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 44964896879) (leaf 66528305913909)) (leaf 57269049)) (.fork (leaf 54532587) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c4ed85b714da309435f8c3309c931166148c230a8621d44e180c50b6e27ec6074c47977a235c3528553187a16f42298c47180228a46028bb9051e066461d86e3067e302c23183070712168c24782a502763112623c2fb07962bb41834c458a1a083a61ec8b5177230f2621c2990f222e8c5d388ba98832eec61fc8b5187b248c1074c3b980228a45858b07051e06643718c089873308c5538aa5153e30e45528a9f18620aea61cc9db16ae0aec32186f7018930de4e18c358b6e27ea619c91b083130c66118377018a1e5c37b85b70c8627ec5ac8c2f84ca3052616c5ff0b7a114c57683cb060d30564c78c1514c6299447d84e5010e122a60acbff115e03fc3ee808711f629a42724c2b984630ac2a180c5182a2a6415d4c158d2e150c4e185b7018a21d460a4c2b9846150c0628a9d057530a634b8c238436309e4228265131e30946138a6514d2308a613cc2705b61d64422834504ca276c0438b2f09c9309e07f848b115e2ffc53188fb164e2ca427289db0cca0d143ac4c2594ce29ac611ca1d17fe23ec610c7dd115d307e17d83cb08a53076226837702261dd450f85dd01c225cc07b88a0983711345ad8a3d006618b460cc64315320aea60bc41909c930563218c0f16b227ec2728265010d30464c58c1098271984608c773085d303e6078a990575303e3218b5705762a6c4ed4c0d887e2c0c3c34c0b960a2c24604c43f17ca1e1a603c307160a235c5f3843e980b26cc601c93f180328a41b14bff8db217525fec6e70acd2fee1b3856697f325142b34bf78f02159a5fac03b0acd2fce359856697e3092c2b34bef8ace101c0e94bed8ace0b2c0e94beb8ace1f1c0e94be98ace225c0e94be78ace15ac0e94be58ace0e8c0e94be38b96193a5f0c2330c9d2f7e1f9864e97bb016c3274bdb942a193a5ecc7c30da2159a5ebc7c306b2159a5eac7c310aa159a5e9c7c30a3a159a5e8c8d90f852f3e2d687c2979b08443e14bcb80861f0a5e4c9f30f852f1e41e87c2978b13ec3e14bc38fa21f0a5e0c7110f852efe3e1855b08e92ef63e181c508e92eee3e1864508e92ee63e182bd08e92ede3e1846708e92ed63e180df08e92ece3e189df08e92ec63e1882908e92ebe2b381ed01d52eb62b383b701d52eae2b3801d01d52ea62b38a4901d52e9e3e187cd073d2e963e1847d073d2e8e3e180f3073d2e863e1889f073d2e7e4d1864e973b0c643274b9b902e193a5ccc4d10c9d2e5e09e864e972b23b43274b938b7e193a5c8c2230c9d2e3e394864e971b0f9c3274b8b80a2193a5c4c3cd0c9d2e1e327803905912e1632789ed05912e0e327833705912e0632784f105912dfe327815705912df6327890705912dee327824905912de6327874505912dde327807305912dd6327898105912dce1cf80b10f852dc61cf89b10f852dbe1cf867f0f852db61cf82f90f852dae13480ea96d3107c0754b67811a03aa5b2c99501d52d8e33480ea96c311840754b5f81d627544494b5d81d60c9c4494b5b81d6137c4494b5981d623dc4494b5781d617344494b5581d61f4c1cf4b5381d612041cf4b5181d603d41cf4b4f81d622941cf4b4d86ea193a5a5c39f0a8203aa5a4c39f035e03aa5a3c39f12ae03aa5a2c39f0c5603aa5a1c0fd073d2d062be839e967f292c1cf4b3d8e0a0e7a59dc387073d2ce61cf814500012cde1cf88f300012cd61cf85c500012cce1cf822d00012cc61cf872f00012cbe1cf83ef00012cb61cf805700012cae1cf8a0d00012ca61cf86cb00012c9e1cf835300012c9625c81d2964716ac0e94b21841a074a58fc03d03a52c764f881d296370cf40e94b1985a2074a58bc7cb03a52c5623c81d29627074c52d85669623074c38b8566961f0e5c0e94b0d83a625dc2b34b0b83a60b042b34b0983a611bc2b34b0783a6279c2b34b0583a60ccc2b34b0383a620cc2b34b0183a6211c23a4aff83a6142423a4afd83a6248423a4afb88520b2257cc09b05912bde4cf82c895eb190423a4af3857211d2578c7b708e92bbe23a85d30f852bb623a82810f852bae0e9813f11252ba60e988ef11252b9e0e985c111252b960e9822511252b8e51d82c895c305f41644adf8c0e0b2256ec76705912b6e21382c895b30b2403b864e95af0b244c1864e95ab194c1644ad385920b343274ad1859215b43274acf859207643274acd859200243274acb8592157c3274ac98592038c3274ac7889e0b22562c54d11252b0e4b38892958318ec4494abf855a224a55ec7ad11252aee22d88929573034c4494ab7939e224a55aca0f11252ace366889295630d544494aaf91261db40754aad912602640754aab8ce6224a554c8930fd203aa553c893021203aa552c8930b1603aa551c893077a03aa550c893004603aa54fc893146203aa54ec89306d603aa54dc89310d203aa54cc8930a6a03aa54bc89309c2000254ac89302920002549c89311f20002548c8930ba20002547c16505912a3648982c8951717cc1644a8984b20b22543c74f05912a1620882c89507000403f88929503000432e889294ff143c0004a7d82ea000253dc925000129e6300800094ef09b40004a758ec20002539c001119a0e7a538c0010b4a0e7a537c207000129b60008835073d29ae0008905073d29a600085e5073d299e0008405073d29960008071073d298e000897f073d) (ReplayFast.packedGroup 6 0x1e1c432877c9bd32bf457f80049bcf03546f2c14d0741378e6808d989acb35946224de187321a8a6e7cb0917d22fb45f7843f0f0e373c46b4c0b8a6210ec30e88651815377e2578c09887618744328c089bbb280c135820e9bb70e644ce4d239a460c1a6ecc2f10ded375e0b0807b0a3e0a5424b86ec9b37366c1834dd58a3e125a6e9c8010e75359e3768dae9adf31146b78c271ace1ee26e8c2ab13a1373e68f85bd0c3a114c25786fc9b9b1c9c3af4dcb88a616f26b1cd6312e5372666988d09acf30946b3838e984b32a46124dc787760ba26e2c2f1029e01a430b4dc3829e01a449a4c1399de304a608c9d7142d304e20b8755182605046084dc1949e30161708173180f301c60282a49b7f132c3dc4dab817621b46d588be9b7b183c09684971b771bb43c54da19b42185a6dcc6ed07ea36de30784969b6b01346d9cd830d4536c661f8885008136be14a807a98070f2c60180b69b5b25944094dab8c1e24bc24b81610dda369c14a82d300f536a62a586d29b4f27bc65d86b49b4b1eec4164da39386150c25089351b4301a4450814f0faa15742344d9f88d2053c0344d9d877605da6cdcbe917de10fc60fc8d71802307c2de4d659aca0a1a6cccb55174e2eb40ed4d9782ee0eec10e4d9592e6364e3ba80e10bba287a603c2210276301c2294d9184122e226c7c6471b1b278412086db086631126c5ca1d11f5362645f886c9b0f152c0ea4d8590020c926c1c39911d1360626681369aa72d346a94d7f9952073a6becb4f16a62d5465e88391af71d440a681209af309fc6bbc8a103c21f544464d739ae6298c47d848b185612843ba8a1f0bba03844b980f711412ece588840a976b32ac5da8bb3071a1c2c19089cd103a169c64e8b4516922e22618cc2318621bdc4ed8b570c8535d62b28b3d05892ade0c38ab704f935ce5ff88af01fe30ac2508775143e1774070897301ee22826b8cc2913b535be4e18543094235b63ba88a1143e03dc2ee897301c135ae59384e49ad316dc3cb82ba9acf0a1c6b2ca1f0bba03844b98d6381ee22826b0c7f104c6186c5a68cab06de1abc6a781ce9a6b34d45304d5f9a060b4c4788ca502b5353e1d08d4f038d35766a488e89ab725943cd4d5995be338c20d827c9aaf344c493863d140130966668890982f29b460b8c24981f0ddc35f83dd0b6e270c3cb86f7181d355630d88909aa71abc0e34d51965a2ccc60a4d4f92ca079a6a6cb4d17c6121c19888109a9731545668a8f15c6178c037810d045e1f846264d49873229826a3c801138935163898d43877610d26a0c965074d34fe2a585749a7b1abc4084d3b864a34e6400820a9a6f1a8c69ac399002934ce5308d318732294a619cb371666276c5368aa1184a13946198419181e246c37b8d2f0d7d30de54c8a9b0c86276c37b8c369a5f270c2db4d2d82260ddc61187970a861bdc2db84a10c8607045508b2b13b63054614c9fb04c931162cc8c45118606c46144c45988a07041328d2b96562cc460a4c0791ae2f9c5f58c071a3e1e1c5818b091a51301e37e84af051e187417d83cb180d34a621f83071802349e17d83ca9a4b347c3c34d23851e0bec1e5845307ca16f44e388d714862f9c690c4af0c3a10fa68fca290dc5300660081989807300c0594d1d90ea30a2611c0c51845309e4738c269a371b644994d19814e269a68bc67905dd34563f7849a9a2704444604d118b2a07fa687c3c7005d343651c86f29a170dcc4394d098a7e06aa683c9550c51341614c87909a0711240604d01937a1a4a67fc30d101933f6261812e99f70f5c0234cf993ee1aea67bc341108133d6280816699e724542fa4cf184be1d4a677c415010533b607d88aa99d715e40f54ce987660062673ca470e0133961c0887e99c7258431b4ce1854e1e9a66fc1b3182133764ad8c1099b718c46084cd98542304266bc7a11821335636c874a99a73044216864e973f2e7c6084cd18b223042667c1fb182133361e18c10999700ac6084cc9946a3042663c6ef182133161b88c10998721c46084cc18a76304265fc1a7182132f616b8c10997730443eb8c12997330440f48c12996f30441d88c12996b304400b8c12996730445228c129963304437f8c12995f30441bf8c12995b304443e8c12995730443bd864e9953304421c864e994f1b6403e4ca58cb23042651c6d911c9328636c85b4993f1b641ed4c9d8db213641cf4c9b8e42304a64cc3e11825325e0258c12992b27fc6094c938d82304a648c3491825323e609803105912b8e5718c12991b304c37a82c8991726fc6094c898d2a304a643c30f182532164078c12990713146094c818262304a63fc8e1182531f62d98c1298f7085c6094c7987b2304a63bcc110e06304a63acc110706304a639c881182531c66098549182131be6098963182131b660982a9182131ae60987a9182131a660884591825319e60980cd1821319660989cb1821318e609831d182131866098a091821317e609829f05913176609879905912b1e5638c1298b7304c15a8c1098b311946094c5781b6304a62ac9d91825314e3538c1298a30cac6094c4f904a304a626c6d903e5312e34885370b1e1dc413d88bf02c221b4478844500f5307660e81349893202416a4c05980a300451480370b460bec183828f03321b8c6054c3386ee2cdc5998b2d1862)) (q (ReplayFast.packedGroup 6 0xe2472482fb1802123c75085fe9b1f363c4504ea78712118a6cac8a11b2a30ba752c6d51d47028c624c58f1ccb14dc3488dfb9bf6103c7324c3d82c630ae6158c3d1cea3122750ce75067d30ae6e78c3c9bf701143a683d31bf535ce6b9874d0b5e2cdc16a4e9f9d3e2ca46154d739d3e2ca46b94e9f966a07026fdcc3505a9302e37e8c0b095d30a66a882d494e729cc6fd8c2894e72ccc16a4bff97fe2c9c615ce79094230aa614cbff164e35ca5ffcb31038130866108bfe9cfb3a7473e85b69d3b3a746148a7314ca3a6a74eca6d1cf6276a74dca1d18293a6659c82d4986b2ce461a4e7b9cf63a64075892b073d3a6674c889310d603aa74cc00112960e7a73dce7b1d320004311839e9d33224c1b680ea9cf703ac0c1839e9833345c1614c179aa2099459b8b330d7e27ec48d8c1713b5304e56386b102aa21dc20084a7182534b65968e7918562ce425081c09a7b2e945d08d3c985b340c5d38ba10286336c41c4e49891e392461688d69b7f196c1ca4e75961a2c2c5838e74986f33bc48b4d1d9a321daa611cc23057535be5a38b490c053a2e5778c5d18d63a2a6b2cb2d05aa16bc3a68ce7165607046b28d6f12320e3a618c11306ee113409a8c311a3a0aec5988b2b182a099459a8a9b13b627ec1bb8c37089a16ec6df4d1d8382128468e864315320aea617c11306ee113409a8b5f185e2cac0e08b5f16ba2d6c2508d2d1a3a3062617cc0f185d30fe59c82d5187e04b45838b0b0f1639ec73b8c409cf739ec3764e9796de2db40fc8ccf0ac9363607b8d8c9d2b345c6388c691445366668088991b313a4e5a68bdf173a1abc0e3834b1d2336b40f34e8f97522ebc4084e8d93f617e2745c88918d2077c626853305c53a264da874715a93a1e2f084ea9d0b208c50b4c39987222846ca81129d071dc445f4e81958e090a601cc03060d362605d87711b1139be35283f50c1e125c376878b17da29c416a812d038217c46b9874d0b5e02ec43688bf0ee2285c4eb833f187239bc4504e7f897631a43444e5d99da397269ecbdf1a7939f654e8e6902261dd450f85dd01c225cc07b88a09ab72e244088d5b096130f62ff848f0712036411a818505d600a431388db10121e2c16a86ed187a39ee24b85530c1e1a941fa4e7981fe122c45788fb14c62ffa73bcaed1ceb348c700cc1f1a4930fe59c8bbb1c420b541c4812d0f161bb424b860f07ea1a942318553067e373c61f4c0b98163802739c75d07ed39c62d7825698132bbc6768c5d144205444da88b70e1a31346388888987712bc5728ae9160e2c2c61d8c090d020b1c05b8c9503ad39be3ea82f11cdb15746cfcd9f0c2d39ae67c8a11167e1722734c3770f2e0aea733cba517422f8c33188109a4f2c3461d8d27060d347e10985f0986b2cb46b981c0981f2d7c5ae8b5b06ee303c61b891b0576305c3cb8c3513b530360368c6b10b930065f68be9051e300468f8c0c9b2b03dc6ca4e659b1e2282731c4cd075d398615787629863308c2a181130942303c0e0891b16562cc459a8c171a5a2ab46184e5f950e199c42c4e5d9086309272dc471197225e272accf3191a395272cc8030caa048a72bcd1317be0abc4cd8a009cab22c464185d69ca7339c0914e519716338c35e84ed169a19ec67c8e471a6e071a6e9cdd30415393e48887ce9c9b0a3c3404e4b8346218c4bd4e49891e301c5db820e9c8f2e845d182309c8b0c8452b8bc09c8706444d44e4199e62e7c1e485569b730e644474c49867e370411a818505d600a431388db18921e2c6238db8983f2f945f5843f183e0c1a6c1cd83111d38fe6798b9f0a4602541578557140238f66c0800c9c77128468e86429af735ec65e4e3991e232941cd871b00060e8419089cd05562594077820b10ae03546d380a1046234040ce8d989c6f009432b8a109c0b38145818d229c17068c7054dcf97de235c2de8dcf08a5370e2348dc3071d388e6778e229c6b0eec05e4dcf97da373c5818b050f0e0c1c68f8d9b87960a3c17d4dcf9b9e366a719c8f11b5538c664c8a5c9b0b36144e24e2f895e10ec30e8865181938b6393826a9c571dc40854e2985fa002c5874e27916a154a712cbd517b2180a711c83f101530ce0358c329c0b380422983e50b7a271c46b8e05060d38865dd848f180e083a70fcd0314b938762a581dc9c3713fc3e74e198cea1fac376860f0f160fd40968c4705a930ce5c58ca90c7a1634619804c9c2f30f42a94dbd8bfe123c38388850d4a30f46de82d49c2b34543bc4e138c1e1fac1294dcb9b96235a6dac54f172236d2708c8a10faa1572707c0b7087e30043404e0d8792019a6dac8d50f1236d402c4e0b86060162704c5a90732031a703cc410aa538165218beb1c0712bc3c3886508753806298828f05f60f2c1834de99a0637a26c7c5771b1d36360e48d8c980b301400f4c45850e31126e0cdc10565301e603850c986735741624c098a6230226f5cdeb1195368e4e38a43060d359610985f109060e543dd882d07fe14a46b28da305e21d342db85af05aa35446148c329be737cc5084dff81ce000c26687189bfb0b546fdc5af0e9937e66698be319be23446af82ff1bef0e642d44df5899a000a6d7c6ed09ae36ba58ecd0d0de22c740fe4df388ba361c4bd4dbd87ea36f26f8c9cd0416357a6f7c86d088937b628f87ea9bd7) (ReplayFast.packedGroup 6 0xaec3dc8797184d40ee15d862d0269366e6cd83069b1f0c1c1be83169d470cfc27c8ea313ae0172602c33f008230142314ea7867e123c7534c1198220cfa752cea506520cfa6f6c16104a639246f64e6582c2094c732892f02153126624827b02c137560b08e491ba93006600867504a538ae1298e2b1cc93a8616a807b1d42253c0964e7185aa1f3c7388d8e9b770b546dd812ca073190c08986f6a06f00cc3214deb9bd610fa726ce4d016d37066e085cf09f140d639984f89bdf01ec6f78dfa9c5b235c716820e9b9b373446b503391ae013c04750319246083a603cc07041d40be020848f0e0d30ae02088b51109386e6158e1a95ab1d742f48ad4989b1d742488c4ca05b1d7451f502b8eba284a814c75d105d31ce2f083b518e5409e2f08103189940962f08244a047178436750218bc202ba80fc5e1052140762f0825097e3053441b8bf0978305342b98bc0971305342588b88a037053452f5019829a289280bc14d0d89405626681e51781404e266811d1711327626687ab19394046266803ea01f13341a7500d899a1cf2805c4cd089540262668450a00f0e641848128a00b0e641d68bc0a0070e640688c9ca0030e643e44aab81ba214c5554eb381ba0c8c7594fff81ba0b8c6264ffd81ba27727fdc0dd0d593fe606e81a09fef037411b4b0f934a226c5874ff5934a242c56a4bb3934a13dc5d94ff3934a1aaa7f8c9a5065d32f62b8825b19793fbe2b887ff17112d862b8855116c13fb62b881b719393fae2b887fa9fd315c40d24fe78ae2176a7f2c57105353f8e2b889529fc315c45024fdf8776179c5f84fdd87761ecc5b04a7187761f6c5384fdb877614ba7ecc3bb03593f5e1dd80ee9fab0eec4b44fd38776138a7e8c3bb08853f3e343827715553b2e343834d1d953f3634387fd14dd3f2e34383789f931a1c3464fc78d0e18527e2c68708193f0e34385389f831a1c33e4fbf8bd60e945874fbd8bd6006c6394fbb8bd6093c5d94fb98bd623d47594fb78bd622dc6264fb58bd61f127d9c7b9053a0c4a7d8c7b9089a132a7d7c7b91386309a6b5c9db0d520f740b64e8d93b61aa47468d6a9f5b20044848bf09f5720040098bc09f5320044c48cbc9f4f20042d38b889f4b20041588b609f4720043508c9c9f43200423b4f9f900206e27cec8010d6d3e6e41d8bb29f3305745d94f978e3a2eca7cac0f1161d3e4e2b78b0e9f230cd46394f8f849a2b527c6c40915a93e2e2778ad49f13051c7594f8789b63aca7c2c81f1d653e0e2e38eb29f03178c7594f7f83022aaa7bec51915553dee2018eca9ef31f8c6264f778b0a31327bac06f18993ade0fb8eb69ee705645f84f7186722fc27b7c4f317e13db64518bc09ed7104c65e4f69919e2e227b3c1bd16c13d9631f8b609ec725b45b04f61810a29c27afc63919393d7643d89c69eb7280c3af4f5983e225ba7abc86d01753d5624183949ea7229c2ae4f5182260dda7a7c44d0269311650f8c44984314146104f4d9236308620c8c209af7340c6bd815a98133a2c6044c3399da30ca71bccf91c6d35f66818d7c9cb3339c72c4e5f99c6397a55bcce3156d38366868e0c9c63340c7184f4b9a0a12ca7a4cd07019d3d1e6898a009e8b344c3924f439a261b0a7a0cd1307c53cfe68c82269e7b34340334cfd99fa0bca79dccfd09493ce667e87f49e6f33f44624f3599ce26ea799cce90df53cc668385129e5f341c0bc4f2d99c62162795cce90a8d3ca667480349e4f33bc46f4f2599de16c2791cce710053c8668b852c9e3f340c27a4f1d9a2e1efa78dcd0310713c66681815a9e2f340c19d4f1599ce0282789cd0511753c4668281069e1f33e41f84f0d99f22842785ccf904613c2667c80589e0f33e42e44a7194e21222782cd1714453c0e5b980c89e0333bc1304eff99de05a277ecd170c953bee68b80e69df333a45204ef799d20dea77acd0d146d3bce67381229de3339c1804eef9a1a07f2776cd0d0b253bae68683c49dd3340c0eb4ee79a2e0d7a772cd170db93b8e67c809c9dc333e42154edf99f2268276eccf904f13b6e63b88789db334343784ed79a1a00b276acce304f93b4e67c860a9da333e43b74ecf95de2222766cce312613b2e538884a9d93338c2904ec799c61842762cce3030d3b0e67e862e9d8333f44ac4ebf99fa1e7a75eccf90e613aee689804c9d73338c0e34eb7962628b2607cc8d181d3ad65d58d0b0f253ace571822e9877340c61d4e8199da3a02723ccf91c8d30966768c249b4f340c6d34e5b9a2e396a653cb4f194d313662e8c4c9767323c5d94c0d9a2e303273fcce71cfd3ac6681889518e215a272ecb951cb939ee73d83f89d5f33e421b81c313413ab66818ae515d20e4462c85689883344c1a54e6d82c224bc45f4dc5899a1862607ccf300ca0a0c2eb4c2d994a30b2734cc170b6e2ce473482f10381306e677880a985333bc2604e999b2a1d3445082130b5e17c474c8c2918361f5413281350aba303c2348dc5038135566548ced04c63552698cd31111d306e4508c1b0faa39b43f94e219c420e2435284630aa60cfc6e78c409d570e643c74ea989f222fc39987709cf3040408281229b1732741dd881c94d333f408a4d6b8cca0b6c2458d6b14d229946c54d6b9ad639e2721c7bb105a0ffc7214ea180520bac600c1851c9308d46e0cdc101b2))) (q (q (ReplayFast.packedGroup 6 0x45e659b8d51165a30866b58a6714d629b46105177802243c28bacc5122c145ce47f8e46a2e3410c7088d9ea2df2e3466588c70cde30646989140a2db2ee48724e479ba2402c5d18ba1165a391c8b5cf070622328a68fcd9f1eae347c7085169988e0fd461a8c491cda436686c8c10a2cf45945dc90311855459661a8e851d4a3a0c86c5163974e2e8466f8f1ea2c315647ba515f997a4276630909ca2bb22c46418c531de5456e7ac8bb9177a38b28accf35203e209a8abc28d20913c465d38ba31e2145566439076a2a715ec42d8f3ca2a32d645ab8fa2954f42ec51e8aa7154a2a7c613903716b22d5c74d903d1ae1453e6298f22a29b39d42ff514b868e107479e514982aa1a2c8468c6b20ed451e50e80631cf63fb28a2c69d0b123e5a8a1cccf209145062919054a27f24f4824513d953e2a946ec8c22a277386c7084e9f96b63f7a5ffcd2d17fe3a7c7d151399df6360c62051379712079a89acf51226a42f47d889911ad144d68208faf1322308a899cb910c7a3aea898c63d1e8d44be6f78e830d4a30441fa8e99225b36dc6b3512b950a293455b51299bb2308a6fdc57b11fe0b4c7858da7100a378a6ebd0411845392672481e30e1e375a625cc4b1bf5449e4dc9078a24b0d6c60d5123a086309a88dd11b184944866d18dcca23f197c775511d99063bca88dca7107354466640905ea22f42640458e88a22b2dbc59589c10e36413c824831119413d4e7a98d9f2227410c6b451119ea2106c6b4510f891a106c886d0371ad144168219104a2172e2c884cccf1ae9441e71d90411532308a882cc2721f63eba881cb8f199e3552880cf4f147a40dc54c903aa1ff299c53590fd943a411a87dca991bb13a967428ea51d0643e67ab8e98a1ef27ac57d869d0a0e3e5c6359064976718d45d950f59ac63112879cc9b211943c654690ef98b23dd2710c6a51c4239d470350ed96e62dbc08c8c289c5f14c471750eb9a422c2469250e9a1b643848738e751821439e5dd90e5980e40ba871cd631b2542f65958e9d217a299c5359046a1c330ac5dd9030a1bf2efc60f8dcb0042300a86ecf5917762efc71650db96563a147528e83187243667ab90cca1af27ac2988ffd1a4239340108c911f3543565dd8bbf1eb242a471650d3900a3c4a868cdbb182e42ec51e8a9f20793d6e8548b0d16162c1c7ad8dcd1b1e2f9c5f58deaa15342a45868da2a16342ec51e8aa7153e42c481e90bca163410c54f8c26a19f2b945738eef0e3e3bb2857caa7154a42bc8678a9f18462d5c5539041215e42c2867d0bd1c7543361098dfd0be2432e6d08e68a193305c85e8faaa17f42fc69450c7953e308c85d8aa7154a40dc6b48c17217a36ec6ec85f11b41431685d8aa5206e3ebc7d88dd9182e42de6cf8dbb216d430e5858b072183393470790bf97ca349285ecb3521612cbe70d8e111b3e2a7c8578d931ac6393c61f90aa9d1b3a3459786a90d7e05b2597cb29165e305285dcdbf0fe6390c6cf90b9987e42de2f88e10a16b368482150b3954e2a7c61f8d2b0be235ac708903b1b3e1fcc51e50b19ae234aa857ca9f1ea235a2856ccc7209d39a654f8e68a157410c6b44d1b95522a9c73d87370476346a854cb0b160e14c46ef4e979d2e2a9c5528a9f208637645ac8b571d3635a46b84e97953e308a71cccf91a0638e26f9ccf9195237ca6dacd1319f236d268dca1d00c6346a6ffcd17199e335c4938b9703f237fc74b4d6199c633b46b04f4d80c6139447d89db07ba3d32610c06309ca23ec3548049184138fe6898b911c7d382e2818cf91c1535665438d589aaf2f745c88d569d9f317c3ae800f1d9d429e564875d0c92278a852cc610bc21cac3634dc9962205344db8dc8a1472b2406e81cb13c5428662f89a507523b3a84fcac9134a25d44f14f038ae2257c781509d87761154781509b98c21a1c02a86c6a1332b24343846b13c5425e62f85eb0e1a3b3a84acc610bd60fac36350939622200425a8dc89db7200437c8edaa12320043d18f02a11f317c0ef8ecea11b317c0e88ecea117318411486c6a1132b2415f89e2a10f2c4408f8dc8a10b2c4417f8dc8a1072c4405a8dc8a1032c443428dc89caf20c45c88e569a9f2e546768ccf169a32a467186bd09da22f46a782c49c9732a467685031c9537e658886631bf141fe5a88ce5061541f65a88ce5025541ee5a88ce50d1d41e668a8196a0ef2b1c6768400a0eb2b1c676873ea0e72b1c6768a20a0e3342c5d580c2a0df2a046708446a0db33dc093506b99e202a2834cce515262272833cc8d19e61ce2832cc8d19e60192831cc8d19e60fea830cac719da288282fcac719da177a82ecc8d19e608f282dcc8d19e6175a82ccd151275415e675859aa0ab33cc5cf8556a0a733c411c505199c22d1c293504f995233b44484d7f99da35fa826cca919da25ea6bacced195235d2825cced19520b12824cced195215926a9cb9d19c6354a67dcba519f62ebc3d74d019a022a5c4f4504780c6139447d86bf1e99329e62d85ef194d41166768b971d2d335667a8ba119a930f645081e1187a196c38a4d8d914236340f04dbf914230f46df4da5871e36941ff8528988b0e3c62280e10bb937660e08dd90c8538ee71d81c09c87390c0e0504383820bc41bb5041838212842a1503f83c2229c446503d85761ee431684ca984f) (ReplayFast.packedGroup 6 0x36fc7218c4707ea36dc6838c17166e2ccc708913b0be204e415181b504263d8c8d08f571ba23a0c608916d1332024c6b391ad180547165de8dcb1b362c0c6928dbf1816373c73a8d07182e2ce48e28ad115ae2b6c3578bdf21a241ec8898da52386464c8a250d1967236fc7218c0b182e3d546cf8da51c2217c41098f571d0630448c99145216947165de8dcb181627ac8e28d0921a241946358afb1f2d47165de8dcb181627ac6e78e75182e2ce48e28393238e2ce46df8e43147a302c4f58c4707ea305c59b8b331eae3a0c608916d0b1241946358c691902320c7aa8da523123d9410f8ad32079471e10985f11c22367c8898f55189e320c8328b19151e3e028e2cbbd1b96366c5818d25167236fc7218c0b13d6373c62383f51a0e305c59b8ba716662e848e291c7167236fc7218a3d188e0fd460589eb182e2cdc599858920ca31a46408c831eaa367c6d28e110be2084c8c48f65043e467c81e51c7a2da18cc26790cb1fba46846cf83cf07fa320c7088da720ca17c468c82131e7a3d5c10c8e831cda219c81a51c5977a372c60589eb1b9e39d460b8b3918223a0c7ab82130be238446cf90432226432c10f8fb11906313c8328b19151e3e0283dc6352369470e59b8b331b3e38442f882131eae3a0c608916d099e395c6d68f66a327366c5818d2518ee324460187e7199e07e489c50d1977a372c6cd8b031a4a2ce46df8e431816373c73a8c170b12434459b8b332326367c70885f104263d5c7418c1122da133c7b18d811cad464e60b8b392226313c5478f80a1a33d546cf8e110be2084c7ab8e83182242d68b691c18c66133c8d04f55982e2ce482190cb043e3ec28c5cd0722ca456c60b8b39174e2e8470b8aed0d4a368c1fa8db72316385c35283f51b6e3d545d491c11eaa2ea461a8c1716722d8c10f8b69027242d470b86a507ea36dc8b2915b15da368c6838c35235230442f890cd21a2266451580931ace40d48618c432326025a85ace831eae084c2f88e4f216a3d5c61a90cd22ca456c5768da31c2e341c64189991456024c8978ea31886025c6e891c31eae084c2f8916522b6368c69689eb20f6471435e91b10b120da486051c597462e842768f0aa38714c483d8e4ca383431c8658c111b3e3a0c7ab82130be238428c5d167072618cc0da84cf218e432c6cf91b71b7e44ec72191a11c22320c2f882131eae3a0c6088bab17d22fb471789eb2376349469091bf20ca34640108f3d1c9a176439d8dd11a72369c73687e5225e0f048c551bf974e2e8456891b9018e351c6fb873b1b4e3cf47368d19237b115c64c8f96a377341c5d38ba1160646e40638d471bee1cec6d38f3d1cda213c1728e0ea3732d348c651b7899e432c6cf86a507ea36dc8638ba918223a0c7ab82130be238428dacc4f151e3e028cdcafb1f2d2b164f59199158a40dc6b4919b20c6419c56791b398d23e0283dc3c1231546c68328adb1c22370a8c9cdd1235b0f048c54f559c2e1a941fa8db71a0e2e9c5d08f5504263d5c74191ad16b62d8c10f8b69182243440828a2b22d2464c81a51ad9eaa084c7ab8e831c2e1a941fa8db722ca456c5768da3218e30445f48bed1c5e2ce47aa82131eae3a0c70b86a507ea36dc8638c111b7e390c5f68be9175646a48b2915b15da368c6838c17174e2e8459691ad1ad240dc8d88b391eaa084c7ab8e831c2e1a941fa8db7218e30446df8e43182e46b46b4903715da2fb45f490cb1b3e45948ad8da31a0e2e9c5d08b03235e0a8c89d8ac501da39b45a68da71c1234f28d8cd251a4246c470d82a32342041451580931cda40d483d8e4ca3632fb45f4869d158946be59c8e831c2e1a941fa8db7218e30446df8e4317d22eac8b2915b15da368c6838c17174e2e8459691a1020a28ac0498e6d206a383c83dcda7096e0f3c7f48dc71e22310c17b907aa35b2ce47aa82131eae3a0c70b86a507ea36dc8638c111b7e390c8d4916522b62bb46d18c17233a386c15191a1189e467a8cec9eb17da2fa48cc919ca357468c6cd4f559c2e17c48d48e831eae2ce42f88f551c86385c6838c17166e2e9c5998ba11d3246ac09c82a3234204148b48da716c212da8d5c5f11672385c60b91ab16c6087c5b49195216946ae74c8e17186a43346868d0717462cdc5d38b3317423d8c7ee8dd1040a0f3c7998da7026645a42c3912f09da3c2a8d1d1a31a51432e60b8d2f1672469a8d4d1a916b6432c60851a9982e34bc59c8e111b3e469e6ec8a99222546967078e4d23472c0c69251a1947a40f47d88a99206d467e54789c91f0146768cd906320ce2b3c63489c91f01466e8cc897d13d62a3c4e48f811dae31c46348b2520ca349456891451a412b4e0658f8115a63e5a562d19912fa27ac76b865f158a349483190671a422b446358f96a33316241b491979a4a348285ad0b51f61465661a90cd1d32341c5d38ba1020a28ac8b48ea32327369c8c8cc43231f371c1e751899eae36dc6838ba7174237846fb8da71cda161c45c8d672312300a8c6cba517422f7c408518b97462e8478784c91e0d46265d18ba10d7a22f4787518782aa3a1c6ef882720c9461669d8f0aa3072a2455b51179326445a8c0c9931dad45fe6f3904a9bbf14c42c483691bbd45f66948c030eca335c0fc90930ac63bea73bce170b120da473b4d899b12084a8bdcd9f2085)) (q (ReplayFast.packedGroup 6 0x45fc7958fb3119228ac6ed90d0a0fb45948ad8aed1b46305c59c8bbd22f22b7c54391930e861cd450c8c0b216a3fcc6e58d9f2086432c8ea8fb111d6459c6ef906518d227247dc51d59fe62a7c6278c831f7241946078b19161d45fe5de8dcb22ca456c6d18d9f216a27ac8bf906515ae2b6c6d28ccd13f247528bfcc75190a32046018da5117a2e2c4fc917ea3a3369c68491b4a2df475c8c58aed239a45948ad8da3182e2ce48898d9f216a1d0c51e903b23a645e27b2ce751b9e30428e9cadf15123b528e6cb391b7e390a734cf5718223a0a8ebd1d71cd247246cf5017a02e24da8e4c2130be238428ebd16522b62bb46d18e691b3e42d44be8d07182e3d5c74191d71cd2367c89d918b22ca456c5768da31b3e42d47ab91c922f2385c6e78c4707ea36fc3a18ba3166e2ef45d28b2d1d8e338454091cd1536464c56b8add1b4a331c5ef8d4b1e9a2374709835d0c7a38fc79d8777126e3eb46d691d2a39b462c8b2915b15da368c6cf90b51eae47248bc8b391c2e36fc7218a3d1b9e311c1fa8db7177a372c3a18c171ad247348b68f651ace45bc8e851d78d4a46a48eb83f51c362b9c54f8ae51cea42ec6db8a3d218e2d9c5b18b690b76205481e91671456024c76b9035218634646218ccb0ed238745c69054a3af3d5c741916522b6462c5768da31cd2367c85a8743182e2ce435291a918220fd470d8b5b17522eac5f68dcf1b7e390c51e91d7167236fc7218b9f07ea3d5c8b2915b23162bb46d18d9f216a1d0c6838c17174e2e8454c90371e9e45e48c98ad715ba3694663907d167236fc72183f51eae341c60b8bb9174e2e84596919f18b6315c6278e6d2342369c46984b702420f3c8c68df51fd240646e386eb209e41646548b37174e2e8466d8ccf1e3e413c25b83cf051a457a82cc28d20b23c4283ed16712ba20c470691a10e7646d469c87a520f9475e6b4903b206e2b4c8bc51d58b1a45fa8e9c17b1e8d45be2dd916f207a332c0498c02a3a33b1c6708b391b7e390c6e78c4707ea3d5c5d18b3716662e947b190371b8a12fc0a991cb1c2545be59c8dbf1c8628f462383f51d06341c60b8ba717422d9c5b18b690b7640f40828a2b012639b481a8c031886336c3b486711c3a34e46d3916f17ea2e3482a516f977a45bc7d651cf95022cdc5968aa1042a3d327b2cb391b7e390c51e8c4707ea305c59b8b331332161c336903d1cda300c2dd8c2d1bee3d928e6cec719c22ce46df8e431b9e311c1fa8ba3166e2ccc5d288151ec640dc6e284bf1c26216c8e5c63d1e75472659c8aed1c2e36fc7218a3d1b9e311c1fa8bbd1b963a0c6838ba717423d3c81d8a99206e2d9c5b18b690b7620547d9916d020a28ac0498e6d206a300c6218ccb19b62e348b787690ce2387469c8fad20aa2fd46d34ad3971a2eac5d18ba517423b1c67084bf1c262f7c1ae8f390c7a064c3bb89371fc2351c6d68e8f1e8e2de43da8090a2ff2e8c5d0917f1e1d3b1e7638acf1d9141f66d38e6c9e233c4483e50b5a2ca456c5de8c0b2152372c7088e170be2084c8e3cf571d0630448cacbe917da38ba734d16522b6462c5768da31a0e30d460b8b39177a39a4821911321963d3c5ad8b6716c62da48bc8a87232a432c5ad8c4707ea462c59c90431e9e45e45b48b63182e444c7348aed1a0e30d46968bbd174e2e843a1919315a22b748c4919f139231c462d8c57189e3ec42dd913b1c36393c6e182131eae3a0c73691a91c2e372c8c68c2d1b4e300c331884d1f2e34a28cac5311816372c70b8c111d063d5c1098e4f0b7620547d89167189e28ac04991951d4639346848c4319963ee43b48a191c3a464c56b835120a946367ab8e83199a0fd46db8d07096e0f3c6d48dc71e2a310c4fc918ca3132d6c62383f5186a305c5de8ba71742462470b916d1b9620544758bdf1c9e3ec410991b520f63d5c68487a51a5239b466f8927238d46265ad8c35182e2ef45d38ba118223a0c7ab82131c9e16ec40a8fb122ce46d483d8dcb1a121e946948bdf22d2337c0bd91c79b4e37dc8425193950e3b528c5caed1672462c5de8dcb1b7e390c6e78c4707ea39d460b8d9b2326307c6948d25238e367c70885f104263d5c7418c112312462c73a8dcf177a372c8c98d9b183e34948e38d9f1c2217c41098f571d06304459c8dbf1c86305c8be90b5231639d46e78bbd1b96464c6948d9b183e34948e38d9f1c2217c41098f571d06304473b8c4707ea36dc605897d13d6341c5f18e671cda161c07688b91ace3b5c60184ed164a335c8319067078231d456b87652271462689d8139054606d48d0916d020a39b4733cb4d1eae3a0c62383f51b6e341c59b8ba716662e843318da711a612dc1e7900916c2371c7338b6316d213b4621918d9ace0d9481a517d9cea373c5de8dcb1a52366c60f8d25238e367c70885f104263d5c7418c111b7e302c4f58c4707ea341c6418c0f15b636945f18d4d22da04140498e6d1806198c667917c9a9b2cdc5998ba51742133c6a690091ec5471e5de8dcb181627ac6e78d07182e2ce45d38ba12226432c7aa8c4f099e04e48e38c83181e2b3c7c08d090f4a2d344e486af231a45b406391691bee369a8e3cc4f186a386c72782131eae3a0c8d4919f22d9464e5de918b1b96373c73a91c51816305c59c91ad1b3e444c83d8f54a1a3310c81a51ad9672) (ReplayFast.packedGroup 6 0x3c1c62183c11d461b94726516b97462e945d08b2d16d22d948b5516fa0b22a6c8c58b371aa20a2c6b5517b96723d3c708917aa39336b47a351698d4a0fd48b2915b1b462a6454d8a9f1a0e473459b8d511eae3a0c6088b5b17522eac5f48bed206e38bc7a78d6b0516374c8b381a9017e46ca6e9ca8719fe2e9c0f791b31f02346462b8f3d1ba636aa868d1bf20b22a6c54f918b19fe341c59c8ba3166e2ef45d28d511b963d946058e830e8605547ab82130be238446cf904321963d3c8ee8b6916ca35ac56f8a87051644bc78588211a863ce471589511e593c2e6968ba317423c2c78389f91a1e43428dfd05923162ce45de8e171b9e372c6238c0b07ea36dc8df916d125a06a405f91b322f23d3c8218d9f1c2217c48b48b3920b22ef470b8dcb1816462c8df916d035202fc8d991791e9e410c6df8cf319fe341c8bf8f2b1c8e046a8b4cd67042546ce4f58adf150e46cc83251bf9c2e416459c91bf1c2e373c62383f51b6e2ef46e58c0b20b22a648c58cff1a0e473451e8ba717423d5c74191691eae373c62383f51b6e2ef46e58c0b02aa36fc82c8a991536462c67f8d07239a2e8c59b8b331742354447590cb206e3d8c7a78dd11b8a35ac56f8a872392359c7858f0713f2343c8b75169a3ba40dc5b18b6922d22d945b48b631eae3a0c70b8dcf188e0fd48c58cff1a0e473451e8ba3174a474470b8dcf188e0fd48c58d07177147468bc8fb3077240d462180971b8a3ce41018e12a2d3359c72388d3012e310c81a916922f23ecc43391d11cd946fe10985f11c22367c82190cb11d647728b4ce171b9e311c1fa918b1a0e2ee28eecbbd1b96302c4f58d9b1536305c59b8d511e9e3ec46b58c4f19062b7c5438f8120ca303c58c8e00a2df45bc6d251c9977a372c60587431b9e311c1fa8cff17462e9417a8f2d1c2633848e55059a39a28f460b903b20b22bb48e491dd1c2e1a941fa8db722d247645975169a316473451e903b20b2305c59c91131b3e2bb48e491dd22d2473451e903b20b22bb48e481b51c3646fa8b4d16722d224b48ee8e17225e1a941fa916522b6305c5768da31a0e473451e8ba7174246a46088e1b16b62ea45f68e9905463d5c81e91af020a024c5818e6d1a4a369c726812119960d4466d901b07823bea8b4ce831eae084c2f88e10a3b304e486351dd982e2ce48898d9f15da2ef473a8dcf235a372a8e4d1cd147a40ec82c8c171672444c6cf918b22ca456c61a8da3216a27ac8e48e170d4a0fd46db91dd23b24334863821f099e36fc81e916719060414049892d035241948b490c31ace2b6c6d285c31ca147668ee91c91c2e305c59c91131b3e30447418f57042617c470851bf982e2ce48898e111b3d47768e48e170d4a0fd48e68a3d207641648c58cff17462e945d48bab1d323d5c8ee8e991eae473460b8bed17d22eac5d491c91c2e1a941fa8b392226367c8b2915b1b4642d44f58a3d207641648c58cff1a0e18cc81e8c83237634945a68d21237e419468c91d91a7947768b38b4d0b3a384c69e80ad0d32350c79c51d99e7a351c39d51c9a39a28f481d9059182e2ce48898d9f231633fc6838ba3166e2ccc5d08e751b9e38448e28c470be245f41fa8213207a36dc7ab86330266087c7418f63182237448b68f0b125a359a8dcd1b91c12369a82ccc171672462c82c91792226367c8e491d91c2e341c7ab8e832352386c8ed893922cd476e7ab8e830d4a0fd46db8cff102a25741e490c718222ea45d58f3d0bb2391c145912ea3b3305c59c91131b3e39d46e78e11227617c41098f571d063044788893922d93c4662383f51b6e33fc6838b37166620544ae8f631c8e0a2c6b3518d9bc23c1a8afcbbd1b9639d467f8d0717462e9c5d0828b127245b47b2912f1c8e234c38c8da718920b944338c031d46332c1a883c11e0e396c77d8325118e335c7d6505995da473451e903b182e2ce4889905922ca456c6d18c171672444c6cf90b51ad245e48af918d1a0e462c8b99178a2bf47348e79036a0b3084c2f88e111b3d40664fc8c32a2e72d945b48f571c2e1a941fa8db719fe2e8c5d28ba1165a0a2c49c81171ace45cc8b3518da2ca456c6d18c171672444c6cf90b51ad245e48c88dcf1cea305c59c91131b3e38442f882131eae3a0c6088c4707ea462c6838bb996ca2da47ab8db719fe2e8c5d28ba1165a0a2c49c81171ace45b48b9ce1322d723ac79c819305123f946f0916b1e1546468bc91cd239e40da868cdc322df320483051cf93d61d0c56f8a891e5a2b0c8e7905b2256475e6348f74a317462c8eb916f20fa36fc8b78a99239a2ce47a79043206e367c5ad8e11188e17c41fa82131b6e3d5c74190d1177a2bb48e6916f15323d3c81b8b5b153e3d5c7418c111c2e372c62383f516d22d8c51e8d0723223d5c7418aed239a45bc54c8f4f206e2d6c62383f522ca456c6d18b392086367c85a8b6916c628f46838ba7174223ac7d987e5077239b481a8c430ce234e48e85191a2da26642c383650cda3ecc73690351806464461650d19ace43448c58aed239a45bc54c8f4f206e2d6c8b2915b1b462ce48218d9f216a091c6238b6916c628f48eb8d0711d63ecc6278c831e6a261481a8c4322e6025a868d18b15da47348b78a991e9e40dc5ad8a9f1822385c6238b6916c62ce48218a3d23ae33cc683916d1cee)))) (q (q (q (ReplayFast.packedGroup 6 0x302c4be874315da36fc6cd9059239a305c6978b39166e2ccc81b8dd91ec63d9c7a78d9f1b0235048c98e1122762b5c56e85f11b4a084c66391db17be41648e68c1712ba0f2441891a118822cb462151dba2da272476c8b1d1a3245046924c438b1a359a723d0831c3a4152751cb8d06a207e4733d0551a66455a8eed19120b2473451e8c17167247748b68e67222640ec6cf9179227616ec81e89391d45399e8ee916d239a28f460b8d69207645e449c91cd206e432c70b8d9f1c2217c41098f571b9e2ccc59b8f631b8a399a751ce171b9e311c1fa8db715da367c70885f104262ef46e58c0b165a359c544897d048e1d0c6df8d9b1d8e3b5473f8a8115ba2a4c53a8da50476331c0a98bdf18a238fc7ba8d250fc22c72733cbbd1b96302c3a18dcf188e0fd45d18ba51d8e338425f8e130c7a0d7479d4d519bce3af2788cc5122bf2a348b04daf837e39fa596ca89048e1d0c59b8b2d1d8e39fc5408a9314ea45d47a651b99d8e2af473f51ad89ba0d4462051dda3222ef470b8dcb1816091c3a18aed1b7e373c82c91cd147a305c59b8b33165a46bc8658f631ad240ec6cf8df5206e45e489d8aa1154625748d08e7f157a06fc2aa8f4d187a31445428cbf1de63cb46438c8b15ae3694601917f83f2455a8e9c24718a6394a8d7cc1716722054889913b1b3d464670b8dcf188e0fd45de8dcb181625f482c8b3917462e94679919116d22d948d7916d1cee474c4e48ed91dd646cc67f854522f23d3c8bd90430be2084c7ab8e131e72064c7f5917f1e55474e8d7916d239a28f481d91791272385c5de8dcb18161d0c8e9517f9eae39dc70b8dcf188e0fd46db8aed1b7e2ef46e58c0b233e10dc62b8d671cda23c48bf51afa322385c5de8dcb181627ac5768d9b20b2473451e8b3911d646bc8ee90431b3e38442f88213235a3ecc83e917915be46e46018e171b9e311c1fa8db71b5d46be8c88e171b9e311c1fa8db7177a372c60589eb0e862bb46cd91cd147a305c59c91132076367c8bc8e1115be17c48dc8213180636bc8e951ad9c2e2ef46e58c0b048e313c88e4daf97720a2c6d751919c2e373c62383f5177a372c60589eb15da366c8e68c171a5e2ce459b8b3323222a6481b8dd91fba3d3c8ee8d9f079e45e47088adf150e17c48dc821318063d5c6168e6d18ae1e947c0518b9e8635748ab51b79a4a1a7460f51919c2e2ef46e58c0b239a28f460b8d69207646428dccc85181e41946928021183d416661a9059153e46e48db918b1b122bb48d691b723722e9a8d6d16522b6368c8658d9f216a46b48c591b72372416454f91cd182e3d5c74191a918223d9470d8ba922ce0a8c8d7907b234146b610985f11c2136265ad81391b11462e8db91b920b22a7c5de8e1715da373c6e5918b235a367a8c5d18b20b246e48db8e17174e45b405f8bbd1b96302c8da8f54974f06d4267913b1b3e432a8dbcaed20b22a7c8c591b7174e457c6cf8f111b3e2a6454d91cd166e354481b8f4f1ad6399c10985f11c21457e5d391b72372416454f918b19fe341c61a8c171672410c8658f4f16b62d8c5b48c111d063d5c1098e4f0b763ec48af9167125a28ac8978ea31c8e025c6214f1196b6304470891c59d0647142f84e679eae3a0c7b2893922cd457e6278a9b1aa22cdc6b58a87177a372c6058f811a12457a5d3d1b722ca456c6d191b920b22a6454d8a9f231633fc68391cd186a305c59b8ba71742354473390cb206e367c7a790b51ad62a1c7888f5723b63a0c70d91a89e23084c74c8e4f182225748d08c4f1f023424145912f1c8e234c6d387a51891399e5ad88151b1330446c48e4ea38b3d5c10951b7a372416454c8a9b231633fc68391cd147a2cdc5de8ba71742354470b8dcf1b96311c60583f51b6e46dc70b8dcf2372416454c918b239a47146cf8e11227617c440a8213206e3c4473351c59c2e373c62383f52372416454d918b1a0e30d459c8b371aa2410c8658f4f102a35ac7278bb9042546de8b6892d017e46dc6cf8e11227617c41098f571ace3a0c8e28b6316d216ec72388d3012e310c81a86e5128628ac6018e6d1f66336c6b58f1b150e316c7c051c5a39a2cdc6a890371e9e24e46b551b7a316416454d8b39166e35448218f4f127235aa733cf4f22f146e657691b9042617c482c8a9f1cce3a64608918b236e47148b391bf19fe1674715917d1c22367a8becd0717462e948658f5516c62da45b28a2b1e723a8c1448ddb188546e682c8a9f1cce462c8db91c522ce1a941fa91bf22ca456c6d18cff1a0e3d5c7418c1117522fa45f68e2f233e2e9c5d08c57237239b28e2ce67237e47147b2917d1d06347c7aa51b79cce1a941fa91bf22ca456c6d19059153e462c67f84cf236e47048658d9f216a38442f882131eae3a0c6088bab17d22fb48dd8d2520f63482733d1bf20b22ef470b8dcf1b964714605917d1a523d546cf8e110be2084c8e0916d233e3d5c62383f518ae399c73651c1a39a470460b51bfa2ca456c6d1905915362a7c8c58cff1a0e2e8c59b8ba5174235448df90d122d2084c74c85f1182245ec6b5916f225e474482c8a9f237e43448c591691d32304410985f122f645bc8978a9b1aa22cdc6b58cff1a0e045c715916b219638446cf51d1a2ce06a405f89ad236638ac29890b51b3e18f48658b6316d233f41448de11bb6) (ReplayFast.packedGroup 6 0x46fc82c91cd147a305c59c91930272133c889903d22da367c89d8c831cee3bd476c90670d3a2c947005193a0fa2ef470b8dcb181625f41238aed1b36373c8df9059239a28f460b8b39166e2ccc8c981b5222635a481e8f6722da367c81b91b71c2217c41098f57158234645768bbd1c2e372c684869d22c634a465d8bdd1b912b067778ac11cfd464e83e8bbd1c2e373c73a91bf182e2ce459b8b3322263d9c7ee82051e6634346a691c317e1458e68c8e171b9e311c1fa8aed177a372c34e84d31a5239b466f916302422f746e4507d977a385c6e58c0b12fa373c62383f515da366c8df9059239a305c59b8b3319ce18cc1518133043e3d548b68d691ec6367c81b8e631c2244ec2f88e7704263d5c5a68b8f236e33fc2ce8eb9015a384a8dbcef51db2197c8db517982f63eb28bdce411df146be62a8f80a393472449b4b2d84e640d2696cbdf226146fe8df90591a5a364c60b8b3917462ef45d28b2d153e46bc5ad8b6916ca30447418f57042617c48bd8e1122f2367c821907d102a16ec7d88c4f232633fc49c81170516459c715912f1b963ce45cd8c0b0326091c6c391dd1de6370c63a8c7d0b1a455c6bb5193965a2a7c8df91af16b630447418f57042617c48bd9179182e2ce47088d9f208641f42dd8fb1189e20545b38a8f20b245948ad8d2d1b262ef45768da3232614c46058dcb22ce27247c4901f23ba3bcc6e18c75191631f47268ea31aed464e54e8a9b0e86091c8c98ec71cfe352c732507d967246bc5968a9f237e2d6c6088e831eae084c2f88e111b3e410c8bd917916ca2da45479059182e2e8c5d291a920fa2b7c67f8939022e0a2c715912f1e72064c1448feb1bc245ac7418f57042617c47088a8f177a23ac8b38dcb181605547858c2d189545ae7958fb122d6313c64183ed1de631243c187a51f7130b662b87a51f0146be5968a99237e47348b2915b182e34bc59c90371bb23d3c6cf917915da368c8e290b5235e2cb454c8b39182e34bc6ec8d9f22ca456c5768da3216a091c8e690371e9e45e48df905920fa30b41458d9f15da471449c916722ca456c6d190b50c1a374c10985f11c2130b68d08c4f223946be8d491af1272459c4ae91a103de46d28d7ca991672305c6978dd91b3e45948ad8aed1b4642d41238743239a2a3c54e8a9b20b2464c56e91af1b3e45948ad8aed1b4642d44be91c5153e41644ae8cc922ce467c4e48c571db22c746168f57042617c470851afa342313c8da87e11cfe3b1c7ba8e6594ea08ea616cd1922ca456c5768da30d4a0fd47418e6d18222fa45f68d251b7e34846d28a2f1c9a07e4616814319b6048480d8efa9ba72a7c35283f51eae3a0c6088ba91756374a596d1bf20b245948ad8c1716722cb48bc8e6516b6444c6cf8aed1b46471485a897d235e305c59c8e652226367c8b2915b15da368c85a91bf238a2cb48bc86a507ea36dc82c91cd147a46e449c828b22ce23ac81e8c831c2217c41098f571ace45cc1f691d31cd946e656f8c171672444c6cf916522b62bb46d190b50e862a2476a51afa35e459c49c91b918223a0c7ab82130be2384260fc4d31c3d39968df8b2d22f22a2482c91cd22ca456c60b8b391cca24e460f8b2d22f247348b2915b182e2ee45768da3216a35a48e790369773305c59c8d9f2225307e8d491131ad2367c81b8aed15422a8c6d191c5216a459c123895d234239fc0df823b18a229347ba4e659cca3d5c10985f11c22305c59c8d9f222539968df8b2d22f2399460f86a507ea41648e6916522b6305c7418bb915da367c6d190b50e8625f48dc8c111ad22b4c81b51b995ce2b947774c1f983e41648e6916522b6305c7b28bb915da459c6cf8da312ba42d48d08d690e86091c8dc9036983f3a0c7ab82130be2307a8c4c743048e46e260fcc17167238446cf91129ccb46fc8d48b2d22f22a24596917915be45948ad8e651b3e2bb46d190b50e863b52732cc171672444a6abcf9521463e2a5dccc171672444a8d4cc351c36393c1098f5723523a0a8e2cf65238a3842596d1cd147a40ea8c8ce130952359a8eecc871de546fe8df8cff23ba464470b8dcf188e0fd45de8dcb18162bb48e68c17166e2ccc59691791272045c8b68bb9102a25741e48f631ece46846c091b520f634243d28d291aae2f746e48cdf1cc92ee68df919123ba2cb48bc893922da0a2c70b8dcf188e0fd46db8bbd1b96302c61a8c171672393c89d82131b3e3d5c6b3904321962ee447583ed1f6239b43d291b4965b2a645de8e171b96302c8e68a3d1e9e45ec81b8e1b102a16ec8b68fb31a83313c8cf51bfa3ba46448df8bbd1c2e372c605897d0e86373c62383f515da36fc6cd9059182e2ce46a08b67165a467c4e48c57189e3b6458e8d191a4a307c5178c03231216ec5cd8ccb1f6241548c99043001a2b746c08da503f22f7c6215189986a305c6968b391c9e44ec1098d9f23263d5c8218ad715ba39b47d88dc3185a07e45ef82af11a636047a04b2d9a82385c6e78c4707ea36dc5de8dcb18162bb473a9059186a305c59c916d102a23ac70d8e4f227645ec1098d9f1eae410c7d88b2d236a46246b387a523b546fe8ee8a992322385c5de8dcb1816473451e91791e9e45ec81b8e1b102a16ec8b68fb3189e467a621c2af1e81476e1f68e6c9a832a6470b8dcf188e0fd46db8bbd1b96)) (q (ReplayFast.packedGroup 6 0x405c53451efa3de42b2892cb7316de44928f8d04f23df0c4482451ed9852306c05c907ea3d731246fdc3ed1bf547a65799060977332bc5dc51e79e32226478f51e598fa155479a515991621554641915920b5478e6728f34a3c32a648dd8d63217a364c81c8d2ea3bf34840108e4ca1230e6c6ce8602a3772a646fe91ba98c3318484851cb97be472a728c125050a29c2871d0e322d547466b6916aa2df34bc8719040a2d32e2c612c9190c363092868c919184946ee6b68e3a9a3f31648bec3911ee9476e5ec8bd31f4d310e4fc90ac95a728747a651cf833e380a5dcc3611835388e5b98b6f1c4537766c78ddca3a705547ba906119ea343c7865173890e420a6f4cc0b058e37a470f8c95180546e61818a70a1bf2efc6e58d9b1806437c0cf8d249ba72f7c6204f0ba07a42f4891516b98463d448208d692179399682d871f20b93a8e5c78c75190235546e150ffa1fe35c28eecdfd183937266b98a731bfa39f47468dc91a5e2a6c6b18d6b1b26305459590409b9337f473e8e8d1ad23d448b18d929d1b43fc7464cbb9ada42ba8b1cdfd1ac542ee85d8a3d153e40f2560cce920b143c600890f0a36f201c8e1caf92119353618d8f80974b32bc60d4ba39086412a623caf921e52cb634e8c91145e3eea5d0c68b18113866643905ea393024c7794dbd98aa1564599cc4d1f0d472e0a9858d188134f633689471de94576243908699e738f46204c6798ce31947c54ba7a13e3fd260bc4991db145fe5c88d9318ea321463c8c811c9a35dc8bf8dc29c032bec7cd4e779fe63e1270bcd1920c92ece5d98f84a1f3320c82d50d98f4a315c7dc4d459336249c71751939336249c8cb51c19a6a413a8e6c2d91de9451657d91449b130b9488e50d795f6435a85fcd9b06d2162485f50cb95b632046074bbd9b3605ec04a91a2a353366c33786052345459e3ec8d24a32336dc8c88f56a37f2f748e2ccd7212545b634e8afb145e32447cb50b5a16a366a616ca8f185942d6493899b234545966cd84250a2a468a61aca8905163b527aac90f1db941f62768eb8a0b3416483e8f55189e30d48b2915b15da368c85a824722da47148df919f22ce06d488e91a8986b41f47aa916d237e2a7c82c916522b630d45de8d9f2196133c6c491cd20fa2a7c8b68d9f21963d5461a91bf1b12313c82c8247223947366058dcb15da459c6d18ddf1a17320c6278a9913922a3c7c28eb31f723fcc68589a50a49342e05283d50f06419c76c8eeb1de22c942ce8d0b14a241aa685cd0b15ce09727aad07d22da46fc7aa8d9f239a46a48b2915b15da368c8e091c522ce464c85a897d13d61a941fa8a9f1b7e41648cf89c918d23b648328cff086e167456d912f1b4a2d3435e8d4521b2384c87c5193953e38442f882131eae3a0c6088be9232545b68b68bbd1c2e372c605907d1cee313c8cf4e77a2da385c5de8dcb181625f45768d9b20fa46fc82c8f551b3e473489d8e7713923bac4f5919f18e231a4832906715a22c948a28e00a39b473460b8139054646828b6ce17177a372c605824720fa46fc82c916d23822e9c6278c831ca541f682c8c171672444c6cf916522b62bb46d190b5048e47346b491bf20fa33cc8d48139206e28f4151903d15462a846d7823b18a23bcc6458b37239a305c6b491bf20fa33cc8d48139206e28f4151903d0d4a0fd46db90c717322ce48898d9f15da47148ae916722ca456c6d190b512fa1f0412390591c2217c41098f571d0630445d48b4d0d5e2f7c69e86990f36350c6d691cb1e8e384c68882d90b3a3bbc4b58e7f157a3afa59bc09502f60d448d24cf3a0fa305c59c91131b3e2bb48e2915d22ce45948ad8da3216a25f46b49059239a33cc81b8b5b166e2f7c8df86af182e2ce48898b9d20fa367c57691c522ba459c8b2915b1b4642d44be9059186a346459990cd219e38447ab85f11b7a18f48e491ca9b7b39d42ff848f0712036411a8185155e36f470c80410b3a094a599d07d182e2ce48898d9f239a35a4679903716b630447418f57042617c47084b379c2217c41098f571d0630445738ae51dd533ce679915d237e2cdc5998ba1155a2cb4799811b040a40245a686af17be3a3c7ee4b2da37e2d345968133154a41f460b8b392226367c57691c522ba459c8b2915b1b4642d44be86a507ea416470885f11a8a084c7ab8e831c26304416c859d17d22fb48cc8ef4a3272fb48cc4b2d8d5e46fa8aed1bf182e2ce48898d9f22ca456c5768da3216a27ac8e0907d036a46a48e68d69099e40dc641824720b2457468c9067157e39fa8aecc171672444c8df91c120fa06d48d491cd1ad2133c81b8b4d0d4a0fd46db90c7072641646cf916522b62bb46d190b517be091c35283f5174238442f882131eae3a0c6088ba917563a3c6a3873b1e7a457473f8e6d110e2cb286cc6a507ea30d47158e1321b141f68e68a3d182e2ce483e9193222640f470b8d9f1c2217c41098f5719fe373c62383f51b6e2ef46e58c0b13d636fc8df8ba3174a35342ce84371c26359c8e18b6916ca04e479c913b032639dc6418d3f20ca2b6c6d286bd1aa5470e59b8b331ec637148e54d4d977a385c6e78e75237e2cdc599916d099e3d9c6a691c317e1472e5d18ba5015a472a6a2cb9d17462e94056863d1d72351479d5193a0fa2ef470b8dcb181625f44f58aed1b36) (ReplayFast.packedGroup 6 0x2f7c2c681531c961c6c6c388d308ba0c547198ff712ba38dc62087a509324864683926ca15b17c47088a991c762a7c6088b5f16ba481487f8c151b3e2a747468bad17562ea48ff8d9318aa298c54786a5220a199c8f98b3315ae2b7456f8dc31c9e186c8568bdf153e30445af8b5d21fe305430d8a9d1d1a199c5f78a8f15362cec8fd858d02a61c6c6c38d7908ba0c5463e8e371882341c5038ef324321e0c4e48fb8a15b44bc2ac8dbd1f6e27241ab8a190f0621bc3a492191d8e41bc41892571a0e0ee47069035215a08fa70bd1bb24b9408e8dd8f5724123a0a936cd191db13fde9328fb71cda33d44788da6a50b156461a902700bd47ee66391ef1a9247ea8f9cc55151e2ccc76a8a191f6e1f847dc4b3398aa2a3c0f78a4d1665497692e8f571d06482435283f51b6e431c92e86a507ea36dc6dd85f1184638446cf8dd923e63d5c7418c1116be1a941fa8db71b7617c49028b5d21fe30547088c2f175e2eac5328e8d151a4a147ab8e830be238446178aed17d238bc5f78bad17562ea454691ff0d4a0fd439a8a1900be3fdc9368ff324ca408c0528dc31cda333448c861b1716434438d8d871bea34e4274831510ae38cc2ac902718d2385c7418e851eb2368c1fa89390fbe483c76f8d0f1c5a2f7c22f8ebb1e820d7468c91cd1c25385e90c822b12ba369c7278ce922962b7c70b5285a50a3a0c35283f51b6e36ec2f88e11185e367c5af920516ba43fc60a8bef151a299c8ff816b24e205ac6178e83151a1a941fa8cc9171a49d49378ab71b862b8459d8d8717be16340a98315186631047098a07097e48643ef8ec8a4e3393c9198adf24e23b346e192691c254a16897828b249a49bc56b8dc30c3643441cd8d4324ee33a476451f39eae3a0c6088c230be238446cf8dd916be48145ae90ff182a30bc6c98baf175629947468a8d18ba47fc35283f5220a31442bf8abd1b86186c5c591f318a22a3450c83ab1f6d47ce9398e4f23e62e2c6288a8d198e2cec6a491fb1af2479431083ab189947ce897828b0ab23b1c6268ce1097e188470991e506ba18f46bc91f3132d4a0e7fb80a51dae34648e5528195ba2a3462e8a650dae1cd450c909907563edc6368af91fe949fe5468a631e5a3b5408b8a4d20de3f0c7bb527d86d21624714527b93ea434a93cc48512863bba93bcce1097e384c1ae8a68a4eb24e44ae92189c673d5c7368db71c66359a939c57f191a2b7c55b8f2d0b062b0c9338e54a4e32b7c6468a8d18ba2994640926d24de3cb42c18ac324ce416a937ca8d15ba2adc936cadd151a3174532873514320eac7db8c6d213e2be47fa526b804a3db2725cdf51c9635d40129014a4d32e2c30d90d11b0e11741cd871b0a5639440138e36974315645468af917412e9e5d38f78a4cf052c196909915a94996546801118b23eda931c05f20463b72930c48d20b5497e6fe916ea4bb37f48b58d631b25496e5468c5d14ca0b7c8958735213e3fd292cc5591899495e73f8edd1de6095463e9068a4ab1c6c6a491db1ee53c6678c8f1f0c12378a55ecadd190e3144546857f157a15fc56e8c8718a2298c36b873500be3f047f8901f24aa417a55ecf2d248a2af462686211e6949568f29056a4a737f48b7525185be3eda927c743151e3e044418ed4a49b2a241458ab6a49739d46e78c111d063d5c6b98dfd1ac6364c8208d2f21fe348c73a8dcf18223a0c7ab8d9322d629cc9258e9a9d9b045c25f8ecca49731545468f750fc233a47c052499e5a2b0c82d50eb9a0e1a7c70f8c9523492c1658290ea9c0b00848cb4d239a462c147024d999e3e366478c524798a22a343338f750fc23e02922cadd2255490e6ce839aa4831bf46e5523f998e35d28c1c85f247a3b548c18a87221948de91b8f46a47b1f7c3ad910ca477087c86352398b7231028c9cb0b160e464a91bce3d20a93ff67fe80a4a46b099c16e9128a467123420d9128a46333d47ba4a698c7a29a2917cbdf1e73117c75d4dc59b8a3ce2916cc6d1f6d47b66bb8d791fa33f4471a91eca4570404044910ca45340dc6278d68a44f1cb466a5225a06e26446b44cf399e64152911cb6d16e2334c910cbe31f4d453e3f2914ea1672cd4859521f99164872805cb6f1bea47bc805521d9de6261479a521b990e2bd4830521997da2fa471792179d0a30ac5f78dcd15da368a90ac21f2279484e6f18f16a4230efc7ba520f9a0e3a0c1fa83650b0e40d473689f5194a3c52906c5bb2279482e2dd90c6a4131a941fa8db7240e30445ae8b5f1d3643fc9028dbb0be143fe87f8a6d1ae1481e74b8d9f1c2236ec2f852059a5e480c54f8a991c2230446cf8b5b1bb137766f58ddca40738446cf90aaa403370c66091fc9c1744f45ac8b5721fe305259dc61b23dd3c4e5f78bad175234e47d580791b4d42b66a48ddb215a2cfc59d8f129c6f140c71b8e0b21913e866838d391f423d5c74183f5206a378c4338e6d0af636aa8ffccbb182235b461751fd84c61fc45a68b8f1aaa352400a88c91d720cc479951fb9192294c8bd4afd95fa2c047de51f999a647de5f19012a3eb47d43c151c1969a13b435e91c11d7147d64c8894915da47527aecc7d07163cd2805cb6f165637d48058ca1215947be66391eea12b42547de51b9944e46e2691cc0b0a620f946e58d231eba2f9c5f58b091bd538162988e04a3e7))) (q (q (ReplayFast.packedGroup 6 0x17c49028a651eb23a349438dc50fe22e3c5a6875709da3ae452c81e71a7e351c6d68f6ca4f7359c93d8dc3199a35546a480151aa549ee56d8ba09b8b1a941fa8db7247630427acce2d1d4647fc6fe86a507ea36dc6dd8f591eae17c49029287151a1d0c35283f51b6e33a46e28919199a49ec5d58baf0c362e2c827839b1a86434c6e28b8b199a17c490292871232186c8278d87062a11741cd8dc70e3634e45f78be9175a2eac5d48ce91eae47fc5468a6712fa0b1c3e087430d4a0fd467c92691c66384c0088c59185a045c7e98ecd097e2b7c727895d1dde485c5ef81530b1a38dc75d8a0b21d6344481a896b01023afa869cd67051645847648c5524ee3f4a93dc6a507ea36dc8638c109ddf0b6426992791dde40d4683927a9b8b33a47ab85f1240a4a1c54687430d4a0fd46db8dc51b6e431a6e2cc1117522eac5d68baf185e38446e18add21e247cc7968ed51fa6338425f8cff0516384c6b38e33024a37144694e2d9eb21a941fa8db71b763a8c8ff8dfd1c5a2d342f89205250e434c5ca8263218e30445f78e111b3e44143f8861b1e22359c570c4ed15c1434e67485f1240a4a1c8ff82470d4a0fd46db90d319d22d342f88a8d215e43148ec8e111e22393c6e18d67171e1fc42fb84ed1d7234dc8e950d398222ea45d58bad185e38446cf8dc3220a321c6288f1121e23cd490e8ef31ace339481a8d0721a6463c6d54e2d8be248145328e8d250e47fc54682470e861a941fa8db719d238b46178d931c22367c8828c511e22491c6b38f751fa644ac92291e515ae2b7c6e18d7720a6393a716c6a507ea36dc8638c10a0a7186c13f91fa9c0b46946429065181e38127e9cc231b4237626edcbc91d75483e8f99128982f12dc70bcda91e29363e2e1903399b63c5a751ce831eae46ec6fe90e2a4330a2c76a4ff782d62e2c728839b21a1474e6418c51048e2b6c88e8d0723a53d667ac86a507ea36dc6dd85f11fee48645768ea2a43346ec7ab8e83240a4a1a7acd2091d063d5c5398d7324be497687f8e9a9d473a8c92e8633054633a43ab8ff7153238ec6c98a9f1d4a3d6462a86a507ea36dc6dd85f1151a46ec7088d631eae393c7418b8f0fe230445f48bef243240cc4e48d8f1f72385c27391fd1b86333430d8d55238237d48978857086e483c60b51fd99da32048d84c179f72305a751cff7153e1a941fa8db71b7617c454c8e3b24ba3a8c9028c11237647fc7088ba917562eb45d78bef1b3e44148fe86a507ea36dc3f88b8f169a2a7c6088c55151a02244e48f8724b2359c2fb84ed1d7229640f38d3f1a8e36b47b651fda4320cc43f88b8f169a299c67481b51c9e47f46418b4d18aa0fd46db8adb24ea487479a8ef3206a3394683928b1ace17dc8698ddb1d7147f66e182630c3647f475c8cb319821c4c52c80151b3a3f4c6a38d4920a635fc7168997178a2dec8648bc310213a8e7fb8e831eae46ea945cc5515c62a3462e8a650ab236f4813899321123e3a7b6cbef17be3a3c32b8f6d08be1e2475d4a69975e2eac5344ddb9bb600527fbcff71eae3a0c35283f51b6e36ec2f89205250e47fc7428f5924ba33a49458757054648ec3198e4f22d6308c608921917d22fbc5768e111b3e40cc6ec87f11b1e3a8c6a480151aa54a2e7fb8f571d061a941fa8db71b7617c4902928719d247fc7428f5924ba431c6088be917de30bc5768c231b2638446cf90331bb244146c78c5125163a0c7428aed17de3d648198d8f250e30bc2f88e110fe22e3c5f48b4d19d247fc53386a507ea17dc2768eb90e26296400a8e631fae351c69c8d491bc2046c93281b51bf6393c736801122b2370c30d8d7f03463dda932ce83185e2ebc5d486a507ea48647998b3b1b86321c9328e6d05a62f7c408528ba25e156492c862123ca35dc9459219036a393c8ac92009d472e3c75190ad15b6370c6668d54a15b42b48c08deaa51749643108c510be238444cc8e59190e35846e14f77804a43228accc8d18a22a3462e8a6522b22b6c7bb8f791bd6426457d8ff4a513320c6288a6724ea3cd467291b915de4322943c6a507ea36dc8638c1116ba2d7c619d0ff18292b8675c926b802a34fc6a48d7f034649aa92ccc51151a4962937d1e51af149d66288a8d0c420eac6264ddd961a2c2c5838f59176e2f9c6ee527197b22f5404851cd97b22f542104e2d8fe22e3c5a68ca904c6186c13785111b3a3e9c389891f1d7149b66418adb20bd49966288e7924ca1e0a7fbcdfd21c542b66468a8d18ba29948564d618c36098c3f88b8f169a1abc6b08d5320461c4c6bf82931c89310e30d8263171e2d343579023188636c28c0cc8d151a31745328c0f0cbe0da47f992670cee160c8c04c43852635fa856cafb0b12499c8324afda24230aa8accadb1906323462890cb093a456457e4e1786d216246f550239a92005484ac7f11d7147a65db8db095fb314462e8a67065a139c8148afd23d2425292ed25d2046497454e86a507ea36dc6dd85f11c2e3d5c74192051d1a42b435283f51b6e36ec7ab8c4319d23a0c8ff8a9f18222a3c8f98dbd15be2724727895d2431310e7ab8e8315321a941fa8db71b7617c49028e3b19d21a941fa8db71ace2a7c7ab8e8318222fbc5af8b5d21fe30545d68ba91b7617c470891ff18aa2a3c54d91f316662b5c56e8adf1b86393c30d8ccd1886) (ReplayFast.packedGroup 6 0x494c9048a6523b23f2c7418f5724a637f4904924b24e236c47ab8a731ae643fc60a843119763a945468be5248e199c29891f315ba48147518def1b7a272431a8d21102a371a6d8c5bb1b8949c67418f5722d6458c6c951d982723a32728cd5d1d7537765ef81530b1a2e5c6ba8d87062a472c5fb8eba9887106c8f952059ac631126e2cdc51f5d37261578f46a4133a0c7ab8dfd2376438a751cb8b0c36148c59d8cc7073635246ce8a53132e2fdc82a4fcb9f963a8c7ab92091d053a8e7518b5716b23f2c74d90ff1bfa45ba7e5cfcb1d461a941fa8db71b7617c46e48f571d0648145328c431d1a2d6c6088e111b3e2d645ab90ff182a42bc54f8e8523fe36fc7218a3d151a37747e58ea30d4a0fd46db8dbb0be237247ab8e83240a29946218e8d16b22d5c87f8c1516b6304470890af23fe39446e18db715b647647274ddd9ace377456d8e4f1b6e47626eecdc3043e3c2c8ba8ddd1ac139462188b8f0bee2d342768eb9002a35243898d9d03ce186c6bf91cd034600945e04fcb9d461a941fa8db71b7617c46e48f571d0648145328c431d1a2d645ab90ff182a2d6c6088e111b3e2a7c7428dbf1c8628f47e58ea30d4a0fd46db8dbb0be237247ab8e83240a29946218e8d16b630447088d9f153e36fc7218a3d1ca23a8c35283f51b6e36ec2f88dc91eae3a0c9028a6518863a348ff8b5916ae43fc60a8431171e17dc5a684ed1d721c4c6ce8a5919d22d9c09c92712512393a728c21f1e153f2e6b38fcb215e2a348ba8ddd1ac22e846e14fcb843e3c2a905ca8d14320eac7db4c439d461a941fa8db71b7617c45ad8dc91eae3a0c6088e111b3e48148578aeb15ca2a7c57391ff1b7e390c51e8a8d2496310c5688ad715ba2b7c6e18e4f24163c2c6288fcb0312331c5ac8b5721fe305430d84311d063a141fa850316760e6c6a48ce916c620546ce8a71237239445298db1132e33dc4028e1320aa24e468890351a323b045158ef5205a0bb27e5d01f1acd310e7518b5b1b923d5c7418c11215e1a941fa8db71b7617c4708924b1b7e390c51e8b5916ae481487f8c151b3e47fc6218e4f1f96370c5c5861b191a10c454f8aad203a3c2c27e8919199a43441cd8df514e2215c67b8ff51d462d6c6e48f571d063044742924b1b7e390c51e86a507ea36dc6dd85f1240a42bc7088b5916ae43fc60a8d9f23fe310c7278fcb1b862e2c30d8431155a2a7c80e8f0b21a20e6c6c3831509fa24645728ae7151a3fdc8dc88eb1c26045c6d8850725063f5a7facd67051615647fa8c5b1e2a33a468392632431407e14585591ffe1c8c2854ff585162a349288ce91da949465468c5d14ca494280ecc8d151a31745328c51203a494636b8735143242649288ff49f972c2c6928a9f1eae2a3455683f51b6e4a0480e8f0b1f9631647368fd7203e13f42188e831d0a23ac0b58b071b8e30ac6908cdf0cc6357c81891b9079d407e6b38ce924313f5e49c85071da93f2e9408aad19d249fa80ecc510bf649fa621c6a507ea36dc6dd85f116b63d5c7418c111c22367c54f8c430d4a0fd46db8dbb0be22d6c7ab8e83182238448578aeb15ce314493d8dc3203a2d645ab90ff182a186c5c6818908622ab42818b3b073637946748b631b3a3d8493f8e51132e33dc36b8e131a223f2c08b8ec0a03b359c6749284988716ec785528b9062310293dcc51155a4a04674927e9b933a8c5ab8b59249637f465d91ff1d4a3a0c92990ff182a372493d8d632516310c9458dc91d46494c6fe8b8f169a358c5ac8b5721fe305424f85f709da3ae4389801503ce36746a481391ce22b6c622861b239a35fc0d180251781310e6f781391ce22b6c62291e9099e310a945cdc91d4637f493d8d631b2647fc741928b1b923a8c9298dfd171e2d3493d8d631b2641045ac8b5721fe305424f8cbb23fe492c2fb84ed1d721c4c00a81e71b3a352409c8e71203a127c5c785f7169a13b475c80151bc2296469c8713155a087c7eb8c551d4a2a347d7913521a6407c8f58dfb204e31243d28f88a03f320480f927523c646e280fd03118554076622861b1afe47340d1802517814a2e6f781391ce2087c89a928aa1a7320462a8a8d14c6272493490d3203a407c7438f35243a49b44c69068a1a739dc82d51e9951a099c4e48dbc9b8f47a46e35269811227247c45287a3d23734615527b9bfa45ac6b18d92a3d7156400891eb225d37265468dc924f631547ba87e119d23e0293dcdfd22d6358c6c94dc99d4647746e4927b250e49a456f90d2a50f3a8c6fe927b1ac6364c82091dd1b92315492991ff1d0632ec7528a8d14c62ab492592871f5e47cc5998ad715ba2b7c6228e71198e062492b8189198e2d645ab90ff182a186c2188b5b23de1c6c1cd8d491b3a294c8e6905502f63eb292bcdef0ab249646de8fb70bda188468489c90f4a0d5c50c886f18923b2483792570846205457691e915fa38bc59b8bdf19be391a934cce923e5371e5768afca1a716ec738527b9bfa45ac6b18d929b8b35b48204e2d98a23dd2942ca8d25094a1e820916b0cce3eba92fd1f322d6458c6c94ea39d4648247418f5714e635cc74d925f21fd486654692189eb32be47c54ea38d4a0fd46db8dbb0be23a8c9028a651eb23a3494391ff1bfa38b46e28c2f1c221fc45c787570546393c93d86a507ea36dc6dd8ea31c5a)) (q (ReplayFast.packedGroup 6 0x91c61a8ad715ba43d48058cc7052e490c3338c4f1eba36345b19124a48745ac8b18d92986b3f2c5ad8c111d063d5c6fe8c350cce45ac8b18d92986b05545448b6f16e23cb461a8ce114ee44bc70c90f5172647bc0c49242a3ab42f48eb8b5b177e348c6b18d9322d606245c691d515ba43d48058cc7222a00348bc9054a3ab199c5c68a8916de2dc476a8e5f19fe24e408b8ce121c238ac1378a071b2e34b292fce7115be17ec92f8e7d0dae1cd450c8aed23aa3f3a92fcf2d14ea497c8b591631b25497e6418c4f23ea3cd2921d24304dd45e604a9178a21f2a6c8e851c79b2645aa739d0bd23ae2a243a18e731a46358c6c9916b0cce313c7c389c9102a438293bcc6f1b3e1fcc8ba8fcb16622cac60a90bd187e2cd435283f5232a44043a1815518422a246219277238e37f47ab8e83182230bc8878e8318223d945448b6f16e21a941fa925f171a47ec67088dd1c260d7431e8a69202e1082887ce4f15be443c7968ed514ee237414581952232384c897925b1b85471e8ff8e831eae478292fcea512722574870525b97be406293bcfcb22ea31bc6cf87f318862cc45958c15166a44046109195048e1d0c85e8c3f0d4a0fd48d092771bfa3d5c7418c1117522eb46178d9324b62b746e1925f217a46845988b2b182a2cd48808c21187e17c45c6900b198e046c00688d322f635e48e3838b151208542bf8ec923ca39fc1458c531a0e36aa8e3d0371ad2199c6278f5ca4bf2b7c72752779f9649dc92f8b35166249dc56b8add21ea402c7b18d631b2630ba92fcadf1ce23d5c8ff8e82a4b72a243a1925b206e497c6b44c43a17a310c81b8d6915362a7439b4c4395422a8c39b527795121d0c8e8925f8cce313c7c081ef1da931be7e58c3f0be238428cacfcb1d4a43745768da3232a30447418f571bfa47868f091d0a0bf21dc82f4c67848e1d0c5448f2d1daa29d42c18f8b18ce31bc79a525b8afe08547964df399b63daa8bacfcb1d4a437461f85f116622cac60a90bd166a45d46f98f571d0647fc6088aed16b62fa45f68da31c5e38446cf87f322024684610925b1eae3a0c61f85f1182238446cf87f31d4a43747b28aed1b462fa45f68e2f16b62a3485e86a507ea497c49c895d21c1497e92f8b8d21ba2bb46d18be917da38bc3a18baf17562dbc5b891fb19c212fc93b8e13032618f47f08420a4bf40dc6b48c551eea1f847c0923d24bd496e727924f1ad2496c81b4df3a2ea3f2c5988b2b182a42f459a8dfd1be6477461091d70b7639c456f8c4322d6358c6c9524f95be2a3462a841b249d497e4ae90e0a3f733a476451d79f6235b47a84df39bfa47848e84c4b989244bc62582d313f216340a98df2a4b727ac3a18adf191a2a3492d91d724932b7c2469248a50b2b7c6468a8d18ba29946409281156e3cb42c18ac324ce416a927d24f1ee940666669018a2eb31445468fcb1d4a43745988b2b182a2cd4674917519d231446738a8d1f963a9486e8c3f0be22cc45958c15217a2cd45b792851eae3a0c8ff8c1115da2d6c5f48bed185e368c6c98e111c5e367c3a182471eea1fcc3f08a4d22023e046108d692416407476a90371b86393c56b91e523f54a166748fcb16622cac60a8b3516de2dc46fe928516ce2d948ee8c2124be482c80e8ad71ce243d48f7839b1b3a09ba942cdfd23c247428bad12f0ab245d48138d2315da368c9428fcb187e17c47088d9f0fe630746fe8f571d0630445ad9100a50b30849428ad715ba2b7c8e38ce71f962cd45988e991bfa39c46b190f51b26402c7b1916b102a49a487051fb9af247ea80ecc8d18a22a3462e8a6515be4944939901ca417314456e8abd241649fa7e5c6a507ea36dc7e58bed1ea630449038dbb23fe3f4c54f85f124062aa47378e8d0272393c7088d9f043e42c46748b8f169a382c24f8dfd1d0a2fac92c8d670bee13b475c87132512296292ccc51151a45d492c8f5b0c4236c2737cfcb1fa62fb47a98c110d4a0fd46db92071b7617c470890af00c22aa454f92031b3e382c2188a8d18ba3a1455291ff1cde492c67492871f962fb47a98c1115521a941fa8db7240e2a7c6dd85f1240638446cf8e0b1fa642bc21891ff1bfa2a345758ae5241a42c4628927b1b863a8c6ee8d6715a2407a943ce4f15be407485888eb17220abc94392811b86186c90490d0a50f2b7c6468aa9154a3f5c76a8f2d250e045c2c1906f215148269218996a4f73f2c5f68f5318221a941fa8db7240e3f4c56e927a9bbb33a435283f51b6e3f2c5f68f531822481c6dd85f11c22367c5548a9f2406382c8ff8dfd241a331c8588c51250a37746b34fd39ea61a941fa8db71f962fb46088dbb0be22a9454f8fd2a4e3266488e506fa0de3e2c84f8a329ea73f2c7378e831eae29cc6b98f531d063d5c9298dfd14ca49c474692091e9a3f2c7418f5724a637f453292711d1a2e3c5a691d91ce248245398d7321fe30542188cbb1d4a2a345338aad17ca2fac9258ae119ce32ec5568adb1ac6364c8b591351742434c8978b8f0bee10c45a684ed1d721c4c75284cf16c630ac8dc903095c34814131861b15c237bc8ba92590a623dfc4c891e91b7a18d469084cf1b8d3d3610f8dc49ea73a6c87f8dfd143a39f47a98a9b183a3d326d8cce9099e44744cc8c2aa4e33a0c7ab91d91ce22b7c621916b22c6364a8ecce831eae) (q (ReplayFast.packedGroup 6 0x39f48978f110e6e25f4074824722ea2e547528b6f0d5e31245ef8437133242cc73f8d0f14fa412476e8d870fc20c547ca8ed89893133c8704fb9a1ba2bb46d190bd23ae2e542988d211ac6364c8b59135151e313c31a8fb90f06447468384230fca26645ef86af1c9a312490d90e09767475c2988d2123be39346b18afb1922364c8b59135151e313c31a8bb2a4473cc45ad8c111d063d5c7e591751c1a37f485e91d71aae04e47388b4d225e443c73e8b951d4a488c38d90d91982489468582471e221cdc67484cf21c226648e3ce7f223a0e2c627903f238d489688790bd23ae39f46918d63048e3c446c9873722d6313c91250d9972a2d34911871b221e42f48eb8e7d16de41246878d891a16091c0748f110e6e133c870816f216710dc4cc8e7f14fa3b8a685d0dd15da368c5f290bd23ae14c47018d631b2645ac89a90451c9a108c0cf8d0b099e43826c4d0bd23ae320c8878e7d1a46358c12380e91e22364c39b916b226a313c8da8f3503de1f8453e8ed09aaf3cc470691750d7a3f2c5ca8b6f245200546a4858d1afd48966b18d8d1b2644d47ae522989da2d345b28eb89e6331bc6cf87f31f9642f48d091751c1a31bc6cf87f31f963a9435283f5232a3cc46fe8f571d063d946089229169a091c86e8aed1b462eb45d48f571b3e1fcc85e8c3f244a33e473a8d931b3e1fcc5ca8c3f0be22dcc5b78b2b198e47bc38d839b19d206d469c90e123da31f46ab8e7f1de60e2c6288c42a44b393c91284ed0d7a2fb45f48b9516de16345ef8d7f0e36361c6a48d47062a232474791cb1e660b4c4278e6d234a314c6c45229a25e2fb45f490bd187e48a46748f11188642f485981b521c148a672792251e22310c86e8aed1b46091c5ca90bd216643845ef86af2452108c86c8d0708461f948d2921b1cd948a688e8daf24513cc67e58e751ac6364a86ccccf2349486e42781f923eb336c89c5167a2da3bd48b38d209aaf341c0828daaa44b22c491250b3848e26646d790371a8235a28c5ccc12315383670689eb1f9642cc5ad8c111d063d5c6fe90f5158e42f48eb8c871cfa45d409c8e71191a2b6c5768af91ac6364c8b59135151e41ec6078d569c1b3f2c8598b5b18223a0c7ab8dfd21ea42f48eb8c871d4a45d46918d631b2645ac5478c4f1c1a3f2c85e90b316b630447418f571bfa475c6b18d9322d6313c5478ae31d4a43745768da321ea2b1c643910f1cfa45d467c81391ce22b6c89a91f51e6a4874779921b151e23f40a88ff11d0e461c86c83e9104e39cc798521b9c3229ec39b921b15f22e9a706d12f027239c456d913523ea3bcc4cc84cf21c142ce73490b3225e31bc6cf87f31f963a948ba90bd187e1a941fa9195234205540748f11190e310c8f08f571d063d948ff8c1117522ebc7068bdf0d5e3d5c5a68b6d16e22cac5cf8b991712356c0f3879519ea327c75c81b5015a4384709919113323d52706ce4f15b63f4273ad0bd1cea34ba734cc6f1b8643d46178e691bf93f463459060a3c337f48f04f959a323102859cc6f1b3e1fcc7e58ea521ba45d485e8c3f0d4a0fd48598f571d063d948ff8c1115da2ea45d58baf17d22fb46178da3232a46846e1815513d62b1c64384ed1f2a42f48d084ed169a321c1238b6d16e22e7c5cc8bdf2026356c2ec82d31cda3f446298e591cf2341c70690e09fa340dc6b48ce918593e565c78e4f191a2b6c8308d0f15f20c145ef91a51f2a2b6c6c98c3f0be22dcc5b78b2b116239548fe8cf1040234647e88d769f2b40dc6b48a9d151e26447c590cb20f6428c7ca50b39bfa47827e8cc41198a3f4410e4e75a0722a648b551759f9642f43529175155e39d486d90d50e8642cc5448a7518ce16ec5978adf1fae23ac8704c6794ea30fc2f88e111b3e42cc5448aaf21b643544f586b1048e1d0c5858b0715522a9485e90b118ce30fc2f88e1121662abc86d90d512fa2cac61c90cd1eae3a0c8578ae515ce06245c6924315ba370c663900b19d20034720905521d2346449c8ed6a48730fc2f88e111b3e42c48598a89155e436c86a847302aa1d0c58690dd1b462cac61c90cd1eae3a0c857924315122bac5728c8720c2343c57c8af5060a2f7c28590c3166e33fc6658cf2a487370c663900b19d2003476a8e41248545d67e58b311656305459a917524ee2d6c5568c111d063d5c6fe91dd1cfa3084887873724be38ac92f85bb24ed38ae7388e2b15be2a2473e8ea521ba2dcc5b687430dae1cd450c85311f8e3fc47f98aed1f9e368c20d90d91ce631247268ca519a2050c66d91d521ea41140fc871b1b0e3ea40038cd3186a3bea715cd6315122b7c7eb8ea5217a2dbc6c9916b222235647968cff0516045c6708a771c5644c40aa8c2d223243d46668c4a94eb0fd46db90c698cf2cbc6468c83203a2b7c2fd8fd720b6419468d8ed51e5a319c0ca8a7714ea42648538f351cfe09d40c68c631a3a41ac3fb8f00a48724e48745131a1ba2dbc5b88d2315da43845ef8b910c7a368c6a284211b2e44c261ac7e71c5d475664090cb20be41ac82d4e73990a303c83280211c51417e63d905ea4bf45d47e5927716b630447418f571bfa39f4887873716622cac60a8b3523ba30845448aad217a475c92f8fcb217a49dc5ad8c111d063d5c6fe91d722ea39f4887873716622cac60a8b3523ba30847528e7323aa) (ReplayFast.packedGroup 6 0x38442f88cd5143a36ec5e390470e5a43c46ea4cd59b9a2fb45f48aed1b46469450e8e110be236ec6db8bc71a0e411c1ce82c7036a44ec6428cd50a2e0fb46e08dd518b232540088e1f08ae3484692819f1e7d335650e8ea10ab23c7279fc69b1dc930e622090309f3b17c47088d9f208e27ac6e78b391b2a30bc5ad8d19166e393c91a91fc978f1abc6e68bc71b9e3f2c5768da31c4e411c74c8bed17d240c457c8f9d1a1e1e242208c3923493e767e58dcf1c4e40c422f8f9d1f96373c7139031173a3cfc5ef8eba9f3b2f7c5778b9d178e3aec2dc8f9d1a8e33545364c399926423491d8a55187134de2fb87f11e1234dc75c4f3f9b9e2ce45af8b5d062a23a47f68de11e7d30e66ea8d66a1ab33348254c1f98b2004460f50dba08e2fb45f4894722da465a704cf111acd307e64a88b9183d3cfe2fb8ddb86063c225e3cbc71bb62d3479f8baf175a2ea43578bdf1e3a33d46d38e0910213c766e68bed17d22bb46d191a51926411c78e8d0f23853c766e68bdf0d5e2e745f68be91b9e3f2c5768da3234a389c8188f1d173a324c6e78fcb1c4e40c48238c2f062a361c59791c31d420c142f88e111b86218c1318d7e9e3b117c75d4bc79b9a373c7e58e2720622bb46d18bad17522d6c68b8cdb08822e743578bdf178e2f7c3578b9d08822d6c46984b7024236047f5901b18823c7415b884f19a23cca5e3cf17196e329489c8b37109e2f1c6c08f38978f046c7994c1998322f1c77d4aaf9e2244126edcdcd1b9e3f2c71390311e7e2bb46d18b3917da2fa45d68ba916be2d747d18c15193a16e42b190ff11a6431c6d38d9f19ea38442f88ea1165e469466d8f17196e3c762208b9d0d5e2f7c6ed8f1c965f411c6498807238548ee0e191c294d344cc056821d1a8629a285dc08922512b665c782630c3635fa536cbaf17522d344084f3f9e7e373c7e58e272062039453685f706060b4c8c24f3f89da36fc85c8fcb1b9e17fc8178e27208e091c59c8bef17da2fa45d68ba916be2d745ad8f3f0bee3f2c6e78e27171e1fc481883030f123c2422e80d51a7e36b475c8b871e713cfe7d18c15193a3d7c38d85b90ac6135487f88d31b4e33d44c38bc1171e44843c490c71b3e384479f85f1234a36ec66d8d8f1b6e32dc62d8ca5227e3c748d08da5095648ac643921d1b813cfe6df904717da2fa468b8c9308be3d0c75d8f3f15b242341828da5198e44fa863cd2f1b9e2ce45ad91a6a08f37345f68be91c5e2bb46d14a6d9b9e2ce45d68ba916be2d7464e88d305a6369a8c2cbad175246146d350cd97ba3d1a752cc3f0be242f463c8c831aee3ec46c98f50a2832e348a04de3a00237dc6f18da69d1b3a74746515b9a5e45d46c99040a1c73a9c6e585fea37746ec6fe90e29d0b29cc6b98c1521fe37f48b74dcd87ca37345db8e8522b63f2c8188e269b9b3a148ad8fcb1b9a389a741cb5b21724402721ca3d21731fcc6cf90b91b7e390a742ce851d063d5c7528cbba19a32ea535ca6b14ce287453690469c0f2ce45df8dca96732ce47038fca9aa329cc6b9925ca3df0c0c28191ef03463542890caed224147fe54e90b7a16e42aa8bacd631b76393a787cf0f121a3c227e5c6a507ea3f2c8ba91ff1b6e42f4863923b2175431e85e90c702722cbc55790db21aa25f45958c39219a3d5c7418db7219e2d3461f85f11c2242bc5578b6d177e2dbc5b884ed171e19ec89b8b8f19062abc86d90d502aa2c3486e8da316162c1c5b78b7115b6473c8308b8519a6343c6908d25055e10846cb8ebaa26f370c35e91372451433e6b390cf099e43a2867c4371332433a89bd1370e2636746ab8fdea18f36dc86351cf99062abc86d90d502aa2c3486e8da3165630e48668b6d177e2dc456d91cf20c2359c68784ed171e0c145ef90c31f4e36442dc8c410fce1d947ef51e1951e31548b04d5780c209ba89bcbe319a62d3489b9228a3ff47fc6ab821f22e947fe7e58c3f23fe47847278dfd1eae3a0c608919512fa055475290dd1eca2bb46d18bed17d22eb45d48d5718de367c3f99175217a2dbc35283f5225e45d47e58c3f23fe47847278dfd1eae3a0c60891951d4a43747b28aed1b462fb45f48bad1752355c6378d9f0fe642f45b786a507ea33e473489eb185e2fb45f48e0c9cd339a45ca8ccd1cba470438d8ce90c6634e48708e3309a62b142ce80ad1c2544be8978fd11cd2397438d8d390c66438421b9199221a46745628d6909a61a7481b8e6d1a423294692865f1dea34f4683903323493f466408adb1fa1383686e8aed1b4630fc2f88ce90c6647f48cc90e0a3c3355c1519174a3ff47fc7418f5723c1443616e8267221946f657d91bca39f320456d868b20c1477e29891df1c9a2f948e74f319c9a325469091df08ae380264ccc991c01459e2ce897d1a32459c59b4d579aae44bc7e58f3116b630447418f571bfa443c85e91d71cfa45d47068ea521ba04e473892231f7233046678aed1b462ecc7888737238e44d48b18d92a38f091c8e384231c1e41ec8e84fb9a4463cc45ad8c111d063d5c7e591751c1a37f485e91d71aae04e4738912f172a3a947dc90bd23ae2d6c5df8b6f2482348c6c492251ac6091c6878d93209245ac89a871b0736313c83d8fad1c6a44745898a1b21da108c8604fb99f72312489a91631b2531267e58b5b18223a0c7ab8dfd221e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48f48828b2f16be431c5358b5d1ae23a6c8bb9046965f37542e18f111d4148f65af90c714d62d746b88e9b1b76411c0a190f11ba9347e8789046a1df37345f68be915da368c5c391a521de347c85c8bc7247a436c66a90c71b3e38442f88dbb208e2d6c8788dd50b86050c7508f112341347e6e68dbf21de2fb45f48dcf1f962bb46d18b87234a341c5e3904701d217fc6178b5f16ba370c6d28e11218e17c45358d711d1a36ec74d8a71205e24e468f8ea10b862cba91ed04702aa2b748304cd5a08e05547468add20c1347e2ac8edea1df36fc8778dcd17da2fa46e78fcb15da368c5c391a50bfe347c81784d70d163a842f88e111b3e3352877cda519a9347e6e68dbf21722fb45f48aed1b462e1c8d28bc7208e091c5ad8d1f19aa37346df8bed17d22bb46d18b87234a411c5af8b5d1b3e369470885f11b7636dc57a868b1d42170c34f86c91baa370487790b9208e091c5ad923d2342314c90e50ef94d635c474d8a8521dd347e74690c71b3e369470885f11b7636dc86d868b1d42170c34f86c91baa46846e08c592456487286dce8316be2d7450e90f398423a6a66acdcd16be431c5358b5d1ae23a6c5f68be91b9e3f2c5768da3170e46948238b39185e2d6c66a8af50d1643ca66acdc31c2217c46dd90f11baa170c0a18aaf955e3a825c3cdbf178e3a0c5af8b5d170e36fc6838bc71f96411c1638dcf167217fc5ad8cd51c2217c46dd90db18d232246458da5220a431c7468a851a3e40bc60f8dd511e2458475050db9b7e341c66a8e110be2436c6e68d0715da3c746d150db9b4a324c6e68bc7218e3a345428dcf1b7636dc6838fcb15da368c823839d058e2ce42ff8bed17d22d6c538902f183e45b486d8dd51a423c847728d2515ea1a6c7168dc102fe44125c3ca1d1d3643fc61090c71b4a2b7479c4a6d97da2fa44a38a2f232d3ce6644904702aa0c148304d1f950a36ec823881b04563a8468f8dd49a9b1d6c6a64a719b76411c53890471b9e2ce45ad8f1121e244141158dd494e33a841f68b2fa2ee375266acdcd15da368c6178f1d1b852f1e6e68aed1b4630bc5f68be916be2d745e38d0719aa367c8638a6b1ae23a6c59791a514e2373c7e58b5f19aa367c8638a6b16ba35c460a8e2716722fbc1318f491e7211b4536871b1b0e352418a8015170e373c5d89030970f2e1c7d54a6d9b9e3f2c7a48b5f19aa367c8638a6b16ba35c456c8c1494e3370c78ecc89208e0e745f68be919260c147908ee7163634946908b170756423279ccdcf1f962e747a48b5f19aa367c8638a6b16ba35c460a82631e72435438d8d4717be3c727a4ce27052640c279ccdcd16be33546cf90c714d62d746b88e9b1b9e2ce45ad910518a22fb45f48fcb15da368c59791a5191630541318bc71a0e389c82382470fe22b6430d9031073637d46c38d49070a0c5400a8f3919d21ef47788f4919ca10f45384f1d965e2d7c66a8d9f218e29ac5ae8d71182a1abc78e8cf514d942ee5af90c714d62d746b88e9b1a0e411c1238dcf167217fc5ad84d70d3e40bc8828c51190e3bcc72c90ba965f3f2c5af8cd51b3e431c5358b5d1ae23a6c5e39047165e413c56783ab238643cc6389160965f373c7e58e2720622d7c66a8d9f218e29ac5ae8d71182a30bc3578b2f0d16440c6e14b2f95ea3f2c66a8d9f178e43ce5af90c714d62d746b88e9b151a411c6e78b391d322d6c8798b5f218e29ac5ae8d711d36341c82382c71b9e2ce42ff8b5b151a3024882831f028640bc79f8dd4a1e730246b3869f220930266288f74a2071fc422082632206361c6a48315002a3ce2827cdcd1b9e389c8188441173a2d7c6cf90c714d62d746b88e9b182a2bb46d190471d3230bc8278b5f218e29ac5ae8d711d362a3457c83ab1811413e6e18263199e218c8278df51b0e352408d8315002a43cc5978dcd1b9e389c81884411a2e2bb46d1872d0286433a597ce49165e326c8e14b2f96be431c5358b5d1ae2305474d8d07208e03a474c8e491baa359c5c38cff1dbd2e1e3f88f39973a3ae45c38f38a1e7098c5ce8863199e413c6c383151bea046c2208d1709ae1a7c867cb9d16b61abc5ef8c41166e3cca66acdcd1c2217c45e38dcf1f962bb46d18b390bfe2fb45f48b5f16ba335480180c70d5e2f7c53690cf205e43cc3968b2f234943ce7e58dcf0bfe433c81786af16ba2ce45af8cd52006031c5ef8a6d1f4616e470885f11b762f1c8238dd519ea2e7457c90f31a1e063c62050cf9b9a2d746e78b3916be335480180c70d5e2f7c5368c1521fe3e8c2dc8f5f173a38442f88dbb178e341c5768da317da2fa48678dcd21722f7c6e78e110be236ec6838fcb15da368c7138b3917de2d6c68b8c3918823aec68c8b37227644345348dd500f2117c5e050cfa34a436c5978dd519d229a2597ccf5178e057c5978ea094d342e4823897d17da2fa45ad84d3237a30b46908d691a4a447c81b4d8589a6375266ac6af143a373c70885f11b7636dc5e38d071f96389c82382c701d217fc66a902f17be361461c83ab1e7e37542e189291d42370421b8a691802095476e4f3f875631642698c9b1c3d36166e68a1d15da368c82382c717da2fa48d28c1f1baa37345f68be91b9e3f2c5768da3234a2f7c50e8e27208e324c1d591c320623c7468782d30bee0c0c5368d851d7930e66e78c3899ab) (ReplayFast.packedGroup 6 0x411c3a18b3917de2d6c71b8ebb1d42478476390f1184637546ec8f13097e035c6004b439aea2d0c6668503155d2d0e6e78fcb23063d245cb8b5f218e29ac5ae8d711d362a1460a8dbb208e2ce45ad90d51afe44145a18f111c5a45dc7508cf51baa054c8c251839b7e37345f68be91f962bb46d19183234a30bc7248dc31c2217c46dd8b5f1b4a431c5358b5d1ae23a6c5e38e8d150a2e1c7138c39219e3c2456b8adf22762f7c6658b37209e44e2784cdbf1c9236948638dcf185e370c70885f1178e3a347e585ff1e1236fc6e690cf1f96389c5f68be915da368c8c191a5185e39246e18e110be236ec61c8b5f1b4a431c5358b5d1ae23a6c5e38e8d150a30545c3904f1a3e376c8238777051234e46f09103246239aa6edcddb1b9e2ebc5d5812519fa035c8184ddb822e3002784cea11e12347c6ed885f205d433e6df8e491b4a431c5e38e8d19fe347c6df8dcd17da2fa45768da3230646945af8e491b4a431c5358b5d1ae23a6c5e38e8d150a30bc6e18e110be236ec5c3904715be44ec0a98ccb166e3a848b090cf18e248ea68fcb5f218e29ac5ae8d711d362a14823874319d23b52747c831205d3e76645891d23913c266df8b5f1c9236948638a6b16ba35c42ac8e9a9bb72d7c8638a6b16ba35c474d8a85208e27ac3a18dcf16722d6c7168f75220a31a462a8c231bb249244ae913aa30739246178dc31c2217c48238c932306054c6df8dcf1f96389c8188b5f1c9236948638a6b16ba35c474d8c2f1b8638442f88dbb178e3a345c38bad1752376c0638de11bee3c2467a81e31f39376e6df8dcd1b9e3f2c713903116be39246d290c714d62d746b88d171d362f1c7468a85185e370c70885f11b762e1c5768da3208e0b1c4f58b390bfe2fb45f48b5b07561e2471691051bb63a3c1698dd5183e40bc4ae8d1e9d1f2f7c7478b7f08be3aea8c1cea1100e48ea784cb5f218e29ac5ae8d71182a0c0c74d8a85208e373c59c8b5b0f1238b4784816b2209347e89d8ce91e732b7c7024e499b9a2f1c5768da317da2fa47248b871e720eac68f4f39a1722e1c5e38dcf1f96389c823815516722d7c5ae8b5b143a3a6c86d8fa321fe2b744e083250ac6431c6cf8e110be23ce485c8b5d16be3a6c87f90c71b3e38442f88dcf178e436c56e8fcb208e05543a185ff16b6460c5ae8b5f1d3643fc50e8cd11f962f1c86d90ef221a373c59c8fa30ac616e47af8e2717de30e477d8e5b19b22f045e48bdf02a62e4475d51839d421a2c8c19061205e32044ae913a9e7346846518c87221a41848188d0f0d16396c7508bcd02a63c22724d1a51c92436c56e8f389c93411c79c8ad123e9335613f9054a3eb324c18283ab21193e766d38dd4982f33445d68ba9194a305c6c74d1f9b9a347c68b8dcf1f962bb46d185ff06a2213c8178f9d1b762a345e3904716b63dd48279103096e3fac77b4bb1951a4584638923a9a3f2f1c6e78fcb1c4e3a6468f8e8d150a2ec48fa8cd119aa343c8678d671c9240c266ad1f519a2347c5d88bc71d1a2a1456e8b5f14ce2d746b88c151f96389c82381551d322eb45d48cd520ea31a463d8c8119d63dd467a81e3203633447e58e27185e364c0b58a691b9e2ce45f78bad175242ea534cdd51b7645d42f88d770d7229a40038fe31b523c54657827f183529a66e78b2f2061406e6b38dd519b6369c090901b18723bea867cd0f208e413c77d85631a72440c57a8f74a2072eb45d48c5b18b23c5c6ea504fa08e336c6ea8c5903c63dd28facd1f23ea2f1c7468a85208e321c7168af519a947d65d88bc71d1a2a148238dcf16722fbc5d68ba916b644146cf8e110be236ec75091f5150a411c8278c6915ea3dd2827d0b91a1e373c59c8b5b220a367c542904713d61d0c5d68ba915ea3dd462d8c5518b2309c6ea903719b6363c92481212276406c6658efaa3eb335463a8c691eea33d40f18dd52177336c6d3812120363bec60c86e917812ec65e38e8d150a411c3458cd518d21c3c7ba4d1fa1723f2c8238b5b218e367c70885f11b76347c85c90c71b3e2d6c5d88e110be236ec7e58e27208e314485d8acf15ae2b6c7ba913b002230e45ef8153199647d46ea4bb19762468268fcea11a3e37548278cdb1b9e389c5d68ba919a2329478b812120363064818504f9e2246825d8cfcb1c4e373c61c8e4920613c7666c8bdb227139260a98bdf1b9e2ce45af8b5d1bb63d145e48bcb1cb61c646e88c9d02d63c226edcdcf16722d7c5ae831511d23fb46f0816b1bb542ee643904702aa418457a8a8d1811443685c90c71b3e2b746e7904713d617fc5ad8d1906a2213c89d902f221a4192877cb5d16be3a6c87f90c71b3e31ec6408c3d2276373c5ae8b5f167228747d185631ebe3f2c7138bef187243ba597c7f90c4a396a877c3511df6396c66c87f917812e1e6e68aed1b462fb45f48b87234a43bc59790b918d22f1c7e590470e86373c2ff8b5b190e42ec6cf8e110be236ec72491a1063e050c34f902f1baa3a8468f90db15ba460a724cdbb178e411c5af8b5d14d635c47468e9b150a3dd40f18dd50b861c3c75050bb978e3f2c8238dcf16723a645af8b5d16b6431c85d910514d635c474681431d362a147248f74965f37346df8bed17d22bb46d18b87234a30bc6e18da51c2217c45af90c714d62d746b88e9b1b9e36ec8238b3916b6)) (q (ReplayFast.packedGroup 6 0x47065ca91c0a31315fc8c44dff99da37fa6a6cc571a993db62fd8f6c96772e2c59d500b9726402a711ccc31c45472e5cb91caa367106c8d9513f971644fa6aacb951aa9326622b8c9897631a2c5d84bbd977a1bf2716ca851c592ce686f8b38a37f1d948df511995b64462883ce75220d43f674e90fc97f32b0434f87e717d62fe45c08bdb055e3d0c2dc88e91f5636e474d4bf99582334434f87e717d635c45fc8e4517223c7274dc59f1cb52fe63f3821d039a3d145fc8e5a9ae31f9c4e9859f1e8a360c72d4b5d8d1648ea730cb6f16e239825afc75b1f012e965d28f14a34f469c69750c796a22d4c60d4bc796b617fc6038d29176e372a823cda522d638446e14da5953238446e18e3aa033344c80c4e279c4e3f2e5608fca9b9b163486a4f0b84ce05bc81e5157971633048ab50d593f243527accc5f1eb1438e81b8d68a347366c3f38765234547d657c91f4a357335c5ee91389d4f373c5768ea7180e2edc8d590e2a173373c8714c43a172310a92acdcf24a9440685c91009c87390c7854c059b9e2a9416e8c04a34342e48d0514d9b9e1a94602914d205d42a68548dcc9f67390c7d94b619b9e2d827b1cdcf1ec53f766e78fdca06f42e481b4dbf9b7e36925f8cdcf17e13dbe6e78f6e9ee7373c7b94f719b9e3dc27d6cdcf1f593d9e6e78f66a077390c81d4fa59b9e3e925adcdcf1d4d40f6721903c9b47368c6e65161951a458279ccc8115b6418282cc26721552c160bd8e2e966f373459b8da2977b2ef40bd809516093e465488a951f21373e6e78ce920b1311e52a8c469b9f373c59c8f390be238446cf8b5b208e2f1c8638e8d16be29ac5ae8d711d3636548688e4f24662b7c54287431daa483c6348a4d1ee9483e5e38f390be238446cf90c71d1a36548688e4f15be2d6c6e78b3924662d7c5358b5d1ae23a6c542904713d61d0c924920e9edb2b7c54287431c5a293476a50d199d237348688b5f1e7217c47088d9f218e29ac5ae8d711d362f1c7468cff083a3db48c18cc717262a1460a8dcf1f962bb46d190470e862ce474c8f5717da2fa45d68ba916b63b1c76a90f11a96308c6ec8f4906ba12fc6ba8c011bda1c6c6b38d391e2245846d3910518e231a45a190db234943465e38f390be238446cf90c71d1a2d7c5358b5d1ae23a6c5428dcf208e2ce45ad90d1220a0eac71650d1a3062e4c5af8f390be238446cf90c714d62d746b88c151b9e3f2c713861b21a2361c18a91ef245e40c28f7d1831b9e3d247e54f6da3062e4c5af8f390be238446cf90c714d62d746b88c151b9e3f2c7138f6d02a6186c8f790309edb24346e78b391e7217c47088d9f218e2d7c5358b5d1ae2460c5c98c1513fa2cec38d8d871a8e0c547b650db975a2ea46528cdb02863c5a79ccdcd178e3ce486d8a8d15da368c8238bed17d2413c8d28a6d1b9a42e45f68be91b9e3f2c5768da3209e46946dd9047178e3ce486d90f11baa3a346db82470bfe2d6c74183ed11e2182481791a11b8248ac628921e9d0742e48c18b5f1d062d745e38f3921b6299c6b58c151b76411c8788dd5151a3a345d68ba916b63c0c5e38f390756436a781cf7518a246846668f032306373c59c8bef1716392a781c8d305a6369a536cea10ab2458463891b6968737346e78aed1b46411c1ce85ff1a0e08ac8178a6d1685413e85c8dbb208e2f1c79c90db21e237545468b5f1d062d745338d6b182a3a348c18b5b209e3c0c85c8ccf151a32a48238bad17522d745ad8f1122c2468462d8c631232050c6d48f169e073a8478188bd0b86140c6678bad1752329460b8d8f168241344694f03a34231441d58f74a09b37d48264da991a612dc6fa8da91e2a2d0435c90d11e062df465e4b43900e3c8279ccce91b9e3f2c2ff8f39205e24e45448b43208e1d0c76a4a7197be3d025a1cdcd1f96373c2ff8f39205e2d0c6cf8dbb230632a45768da315ae2b7c89d8f4917be2e7c6638a7114a623a4702815306ba05c47508c011ed2491c56f913b208e2fb45f48b370cda33a48b35247a0aa066c7a04e05a306331c53888e91b9e3f2c7a48e271d76117c8184f399686367c8c18dcf1f963ce47028ad715be44ec7a48bdf1062331c6208a7111d138166e68f3919d22d0c6cf918315da368c82389eb17da2fa47029183172e3ce46748cc714e223a492391cb1d41381689d8e05199e29c411f923d17562ea44f284d71e7948f69238ea0a5172f7c94552478516411c3a18a891da929c66e78fcb23063d245cb8b3916be2d746a48d7520053ce66e68ce91686367c5768da3208e27ac5f68be9140e213c79c913a968733a46e68dcf16722d6c5a18d071f9617fc5af90c714d62d746b88e9b14e240bc49c9247220a2a146dd8db715da368c823897d0e862fb45f4923d21e23b5476391a51baa352c536817f18463bd46e084851bb1491e5af90c714d62d746b88e9b208e373c59c8b5b248e46248944b439b9e3f2c8c18f49172e2d7c8638a6b16ba35c474d8c15208e2ce45ad8b4316be431c5358b5d1ae23a6c6dd9047175a2ea438d8d391c6e10746d390f11ba938de7e58dcf0bfe38dc6c383150e36373c7e58bdf23063d245cb8b5f218e29ac5ae8d711d3636ec8238b3910623aec8788dd508be3c4a71bd02f1272361c18a845d0e362f7c8c18f49172e2d7c8638a6b16ba35c474d8c151b76) (ReplayFast.packedGroup 6 0x3d5c7988ac11f9643fc7ab8a6b02aa302c57690a911fa38a47038f1d21720fd46db8dbb0be238446cf90431cea05447da8e8f1a0e2a4464c927d162a40bc26b872d1ace39b44b88c57184d32665608fcb02aa302c57690a911fa38a487f8f571d1e2a446838a6b1e3a42e41fa8db71b7617c47088d9f1cea381c74387ed1ff63264736872d0b8640bc6b384370d3a3b6413391229e63477c7268f31190a32447368f9b1c0240bc68487e10116461c7de851b211d3ef67e58155181642a478e90b907ea3d5c7368e75205e461c7de8db7205224040298d671e5e23fc1698d050d06378c78288e91a1e05545768da31d0e317c7c78ad717be351462051879f7a055460590a91e3a42e41fa8db715da368c81489011d0e3c846e58d0f100e317c6b38f8f02a60b4c5ef8d4515ae31044748e859bc2378c25e8f069f7b055460590a91e3a42e41fa8db72052240468383ed1e42201c6b34a919f96055478e8c0b1cea42a485c83f515da368c7fd831f028640bc7368ddf193140c692e91069d1f3f2c0aa8c0b15da42a447e8e291b46380c78e8e7517be325c6e58f9b1d1e41626b2ccd1199e3ebc6e19040a1ff2b040aa8c0b15da42a447e8e2915f63a1c6ca908914d62f6c7038c8d14e635cc6fe916f1b8a48146a890ff171631745468c151f1e186c56f8d651d1a1c6c10f8fa494d7055457690a911fa38a45358c9702aa2bb485488fd1c523a1c8188c4f0c6a2a3c7c450319f962b040aa8c0b1d0e209c6418aed1b4642a447e8e291c063c7473a8d9521720fd47038151191a3e6c817903120b6419c56691df15223f3c7de8c5318a228747428f571cda1cb48c34fbd82a22a4481486211f7a47948454e9b9816381c74d4a6b958205546ca8c0b21523c7485c83f51b6e381c81488b113223dfc85b8a6a95232a4454a8fbca06332340a88c8320622bdc0aa8d9521523fc447e8c5f1f7a2a447e78abf14de3f2c0aa8f1d181639d457690a911fa38a47cd902f1b46380c814862121a2477c87e8d071b5d43f60aa8c0b10622f7c78e90591b9543465608fcb02aa302c5768aad1c0e298c50e8e851eae23f46d18f1d1cea42a47148f9b205e380c5ed90b907ea40a43108ffb193239b473f8ac11a0e302c5768e0714c628747428f5721523c7485c83f51b6e36ec2f88da30a623514418857b230e393421181f51ace3aa410c8f3d0bb236048e5904694df187c537503182aa3654854902911fa2a5484582011f9d2bde62e8c511f793e6e57d815515da368c7fd8ddf0d3a3e6a8c3c83117be3c746058dcb20b311046b84bdb95823f2c0aa8f1d181639d46ca90a921720fd46db8aed1b46381c81486211d0e209c47e8adb19022f6c6dd85f11c22367c6e5905914d6354492e9187205e33a4865906520b6380c71491df15ee325c2209031220a43447e58ac117b6416487e815518162bb48548f1d21720fd46db8dbb0be238446cf8e0724ba354473a9187205e368c743882719d2432c7018c8115b641948ef88fd1c522bdc64b8dcb088240c4882905b205218847e38a99189e3d7483550d19f9e2afc73f8bdf1062341c6b8503182aa302c8548f1d21720fd46db8e071ff640c46b3868b0386423a8c3cac117b6416492e815518162bb48548f1d21720fd46db8dbb0be238446cf8c8115b6368c7039235230d41665608fcb02aa302c57690a91e3a42e41fa8db71b7617c47088d9f19022b6c73a8da31c0e41645608d2f02aa302c5768f1d1b96381c85490b907ea36dc6dd85f11c22367c8218bdb143a320456d8da32052240474388270a62434454c8dd922a2158c75b8b13181e38bc4c88fb1241e477c726905d19260c145918f049d6f2b040aa8c0b1c0e2f6c50e8d2f15da42a478e90b907ea36dc6dd85f11c22367c8688a991bb245448218da31c06131c75b899111d63ec275bc1551e3a302c6e58c8115b62bb46d18e87104e419482d8d1923be33c44e9859f1d6d41668179059230d483e1388cd719a20c7c60c50d182aa302c70391129b2b2b0460590a91e3a42e41fa8db71c0e47fc74e525d96b22d5c92e4f1d95da368c5f38beb1c5d3a6e8558a6a97b72bb45328adb158e055474390a911fa32348448a8d1f1e2bec7148c8115b63a1c4138ce9181d40c64f28bf895ff31547de4b4b97ca380c6d14cfb8f12140c4318b9723962c066ae8d7e9c1702248cf4b07960e45b460590b89cf72b94575850aa32f3a9c585cb071616465a890c45f144e401a84ac5f72129351e5ee817b1736310284eccd70e322f7466987891df63bf434f8bc90ff2329c7a28f6b043a2d4c84e4f9f9f3e351c5eb88109e33234c1678f189c4f389c5db912115da300c86190b898af1e9462b8e1e954b0d7406b8f44a427396c77d84ab196e484a871ca9f154a438a689cb8d176e117c7d68bdd02f63d0273ccce718a639e2749cce31a263a4a7ebcadf15123f5a696cb9106ba34b287bcadf0b1243da8dbcc93038646da6a6ca871a9949a65478c4f24d12e8e6668b9517452b4e73d8ad295532aa485e8e0aa14b2a54852508b9602422a84dca95213531865a98c6097af2f5c5a58cfa9a032ba457f8d009b97389c6e590309ceb372c2ff50df933239fa8bfce1122fd34de5c78d369c73339c71c51ab8eca46aa8c5cb8b231548de5cd9236a35b2e6c8d64db580d636d2917cb91245d))) (q (q (ReplayFast.packedGroup 6 0x368c2988c7719b6335c7368d2108ae3eea7e2c719063e2bb46d1920f1f8a396a8c1cccf227d40be66591409c032b6c7004f998a622bb46d18f05169634846488afb100e28bc34e8ecf1f313c164038f05205e1d02782cc0b1e3a39d47828c93100e19b457c81c3212e0d5c7574f059f963c14649880723062c6c6458af7100e324c58d8f051d162a528c1cc0b19320fd46db8dbb1c0e108c57b8e4f22ea37146c988eb220d3c1664988071a2e2bb46d191df190a3c145918af90386425c2738ce920cd3ade1b78b97188141ae7278dc49f8f361c18a8fc69d1728742ac8a8d100e2be47454fc785262e5c22f8f40a05f2be481750fd8e822c6a54acc9907ea36dc6058e0722ea456c54a4b1b9e422c6c77350d1951a15647db4a6f99be22b48494af7981632641fa8db71b7617c47088d9f1c0e257440a9104a05f324c0e190969d2b3a545588b211dad2b068ba8c449863339c2dd8c30a4d72b0493551ff958247fa8ddcac12375456e560915aa2eb2b048ba4d6195823582929cac124a5481e5609206a2a32b048a851479582451a7f6cac11fd9400e56090029b172b046c54fcba05e3f2a873d0e71f9536ee5608dba9c8b2b047224fab95823eaa80acac120294016560900497832b045e04f5f95823d7a64ecac119393a865608ea09f472b047d14dfd958237f2738cac11ce12a566c98bdb220d42de5f19092a3cb358c6c98dd69f5331847d4508b8eae3a326f1cf1d18161e246e54d0591723b92812c827204a32146498f20a2372e2c48c911a9a6b098c1498d531a6a2b62797c5031afd48a62fb9228986b2bb461a8da29f7b2b0464c83f51b6e36ec2f88e111b26370c6b1868b1ace37f28c3cac1181632641fa8db71b7617c47088e071a5e494c8208d670d16370a700ca6b190241827cdc271238938be56090ff18162bb464c83f51b6e36ec2f88e111b46381c7d78d650d3e2fe48d58e2e9d97054c6058f1d1b0248bc6e54ce197b6441a655c6af245d2ed66558bb49c7b2e3415791411c7a3d025dac70b176a2a065a78b531f51339689f8d5d1e812a4e0a9922ea4532e3c914506d9582302c7038c9907ea36dc6dd85f11c22367c82191051f622f6a7e6c41b1d0d3f060d18dca9f870a4c6e54fc58b3e38ba7e4cac11816381c64c83f51b6e36ec2f88e111b3e410c7a78e8d163e39cc610cb5918423052799c0ad1e6604cc6a94aff9582302c7038a731ae6494c619509b95822d645ab8fec986b1d9461a4b0595da368c04a8b04959b302c703875b1bad48e65358f3899333c7464c4f8998aa099c8cf51f38cce47ca64ccc0b215242e2934c8fd02a242647444da59b8636948b550fba0863ec47d78c2724ba43ea548ca9b15423a1a747cac122e938562679106a1cb43947e54b1f9d1a469c8808d2b96562cd46108d2aa4fb301c6938b5a9ce72d5c6d0cda1234d3ed67178da2a19b2b044188bdf17ce249c24390811b0240546208bc5219936966e18da520822d645ab8d2f18653a1e8558c231bb22f6e5ac8b57186542263f08a4d1dad2c265848b0317ce34a2894d0ab24ba44a27c7d0891f1d29ae5608fcb19d205546058aed1b4629ac5898e2f17c642a478e90b907ea36dc6dd85f11c222f6c73a8e071d0e209c47e8fb51ce6346493e91df163e40bc66b84871c2a20c484990f90b723a3a739cac11f963ed4674815518162bb46d18a6b162638bc5f190a91e3a42e41fa8db71b7617c45ed8e751b2a381c74388270a62054447e8c8d1ce63f2c7da8ce914d6055478e8c0b1cea3a1c4138ff1152240bc9348c7518d23264560815518162bb46d18b131c5e1d9466b8be31e3a381c56b8f890bfa46fc84285b90ac62bbc7a08efd179240127c4cad7159e05545768da3162638bc3b28cd71d0e1fb462091ab0b72341c8498d09223e3e247144c99a0c612747148a8f193149a65608fcb02aa3c746058e75152240bc5768da314d62c4c717876519ae3ed46748be3215242e41fa8db71b7617c47088bdb1c0e3a1c3f6882720ca419c56b849d164a38a493489c91aca3bac76b8d0719fe44e2739ce4d190a39cc91c9067159a2b3c56b8adf093a165c5928e2921362bfc54d87ed1f923f147e18fc124d227247c48eeb1dae3154372851b0b3a3f348368a9319ca11ea836d06d150233843c6506da0da33ac251506da0da3b2a57fd02f090e249c4188c410b722ffc8498a1d18ee2bfa91ccfcb1f6a33a40aa8c0b15da368c5358b131c5e2f8c78e8e7520522404743882721523fc447e8c851ce6419c5678ad7093a2c8c7148f051d2a31dc7c28d09139240bc4938831212648e25ffce11062a16e46c38bff1b26370c8ab8d76993327247c24a91958205546058aed1b4629ac5898e2f0eca3ed46748be321523c7485c83f51b6e36ec2f88e1117b6381c7438827090e385441891bf190616e48328e8f95ae31027dacce902aa2bb46d18a6b2052240474388270a62343c87f91df1c9a32148338b2319263c1270acd6519ae2f8c1388487238a1c6c43085631dfa3bec18f88511f5e41046e1913f22ae3852798cd2f1d1943fe78e8c0b0882372a7fdcb911e8138a65608155181642a478e90b907ea36dc6dd85f11c22367c6ca88fd1d363f3a535cfcb14d605546058aed215223f47148da316963c7485c83f51cea365474385311ff632348448afb21fe) (ReplayFast.packedGroup 6 0x38841fa8db71c0e46848ba8c03190a33a460589eb16722f7c8338cf11af62e4461f85f11c22367c5b68b6f16e245b46948cd31c46403c8098b4d163e2d941374e2395da2fec61f85f11c0e2ce46018e2107ea36dc8d09175190a33a460589eb20ce366c8b68d2917ca34942cb8d77093a34346788b73166a2cc45b7811b052e3d8c7118b631e56306c66091b122c946865768e07177a2e446018c3f0be238446cf8c0b02aa42f459a8b3117be46845768e07177a33a459c8c03181625f46cd90bd22da34a45f28d2520f22bb47038c0b180645b46948bdf19d22fec6b18dfd1eae2e4471083f51b6e42f468380930cda22e46b38e6d1bf2420c81e8c5b233d41e683c911f22f635a409c9036a2f72bb47038d9b1816300c8b68d2917ca34946748b3922f641e449c903b1a5546868738815036a25744188b611ec6441c58f91a1062a402c6458c411b86343c5564cc3997e33526cccb911cae365c730508399a62db45b88cdf0cc6420c8428fef200237dc4fe8d989a0b32546824d7b990a2b7c8324df995da0b4c3318cdf1c0e366c5f28d2519a62fec59c8c0b13d638841fa8db7187e17c45b98b6d1bf232945de8d7b22ea31d466190670b2e35da8bdcaed1c0e2ef46cd8c0b180645b46948be51a4a2fec6b18dfd1eae2ce41ce897d1c420fd46db8ed91dea134c5908e6d181a343c8bd8d471acd41e61ce897d1392467c7758c7118d22c84772511f8cbe447c4248ef4955b2b748304bfb95da381c5fd8aed1c0e300c6c9916b1ea23d3c8838aad18162ce483c8d2922ca34ac7ee8c451b362f94692908717be25f471083f51b6e42f44e4875b239224e48d98fb11db23b5c738866d0fb2305c7ab4bfba1ce42d45768d931ea23d3c8838aad1c0e302c6018b3922d641e469491651a56421c5ef8743217a20c42438ce911d62fec7d88f57236a39c40f78d58a10f364c8438aed1c0e364c6018bdd15da381c6cd8c0b180645b46948be51a4a364c7a88f4f16720e744be8cc7220e45ac0c4813913922fb46958d0f0eb624e474a919e97db2f7c5cd8b9f16e22db47038bbd20aa00346c08bed20252f766228f511e9e441c09c8bdca10f439c40a9106a3931d6c7038c0b048e322c62791c89c83108c790516595da3d447038c031816091c85e8d2f207245ac26790e719d2087c7d88c8b189e472283cc635233732448cd4ac19e9e34aa5eecfdd1a552ce65768e07180630fc59c8bdd17362e745608e4f183a3f746954bdd95da2ce471083f51b6e381c5ee91751806366c83c8be51a4a251c8738b35166220544ae8fa522ca1c2c7204bdd95da381c6018d9b20f22f94692894721ce364c5ee8815220d3f766448e071816055456e830520c12f765768b391ce23d5c6c98f511c0e300c6cd907917ca34944a390e717ba346485e8831090e2d048838bfb9c0e302c1238e2107ea42f467488eb16d23ec46458c4f1de6341c1728f3d1cda29bc39d507995da2ce47038c031c420fd46db8d9b1a522c0c5178d2521ce2e4483c8aed17222f7c7038c031a5228bc8738d9b1606349468c8b3516da2cc45b88bfaa0f345d46c982af20f2395a8bdce07236e302a5fdcb9f17f6404c40a8f6297f720c45ef8b3516622d3440a8f631f4a36042d0870b1e8e25745fd916522f52b0671083f51b6e2e6c5cb8ac0a0f30c547f08b6f16e2441c0308b650c0530a66148c1b017241e28b2caed1972381c8b28b9f166a2db45df8b3116e23e947ee8f671ec616e45ef8e5720262fc41ef90869c832bb468c8c3f0be2381c7088d9f181642f459a8b31036a2e347208ce9102a33c48b991071f4a468458f8c031b2644546bc8dc324160e2c6768c7f1825482e9058c42a2e72cd45df8b31228220547b38b6117e22f8c66b91729e8b3d147a04b41a276367c8898d69187e3d447278d6ca117287464c8e211eea31448458dbf04c6246481e8e8ca11742ac84591229c4f368c8618e27180e2d6a5e3caed178d368e5768da29f6b2bb47da4d8f951a298c82b89ab07563eda619ca8912723b526b9cb49168e09ba539ca731ae6494c6194c179c2640646b34da99b0e11747864c25984a37d45364ab99572419284fd09f1ef9392e66881431df52ae655c905c982b1d943f38fac9ad735ac60a4bef96ce4152670d0411a5e3382781c663216d33565c68cd49ccf09fc733521f9726412c35e8ef8a457167c1738e5a996332c47934e8397a6372a6c5cb5916ae362a64ecb5916ae32727d3cb49168a3e9a536cb2716523d8a827ccc71c7947be93e8dca987730ec62c8c53154d436e6528c269687326457691b71c4e301c6d190c316b537b64188bdf1716333c0fc8c41062a361c89f8deca1e728745ac8b5721e53cc68208e151e61369e3128deda4fa2bb46d18dcb17ce2fac8cb526198f208049304f49975a2b625d4cc0b1c0e41046979031075645ac4e48c55151a31346748f86a0d732641fa8db71b76302c7038ccd198e41aa5d6cf1d18163f0a5f4cc51151a15647db4b2d95f62cb25f6c17118813a664ae8ca09a67331c8a08d33227d3f1e5ee8fc699cb117c6724d4799be2f740a986631a8e3d166c090809f7732447dd4b819ace31146fe8d6295773b6455d8eeca1af2bb46d190a91696435c7df4e9b99320fd46db8dbb0be238446cf8a9b1d353d0e7a18b811e893a2e64c83f515da)) (q (ReplayFast.packedGroup 6 0x34b2806d00d1f9e197c24e8ed71ffa418a7c6cddf191a2a3462e8d9524ce418c832849d18d23e344e48f831f0e426456a500d8296043c696ced7164a418a7c6ca8d18ba3a6c6ca90a91f9e3dfc8538f8c9ea3387c767cecf0ca13b2e6f18eca99c32cd46704b718a623e647264b399bea003438d8cd7167209fc7d44abf93d6091c4589067157e3bc26a7cb35172a333c45e8d4f20962d1c7d1871a96df32cc8254f69972232a42c686bd1ed235fc3bf8eb89ca733a4729526195be49828becc59150a45f287ac41b1d1941165c8928a94e72cd453950bda1e62c7a7e6cb35190a2b7c6bd8ab91f99388659a909b163e48cc6bd4e079dea2ad47764f63902a3d8a61fcbe717d6349469050b7868e42da7cdd14d1c4e3e6c5e34bbb9b7617c26cbcbe51a5147e65ef86af18812cd659a91f91b2e36046fa8bbb187e17c47038e1118161d0c71083f5217a468c82290f5166a320456d8e071722365c8078c0b13d62dbc5b88f511b2e36047038bbb234634b48fc900d16562d948284f5184de33c4674905aa1eb370c87a8f511bfa34b47a78f571a56384c56f8a892222045c76a4b35a3f22cd46cb8d811bea2eec7038c0b0e8638841fa8db7217a34bc61f91751ce2393c6c98f57183a3d446958a89234641146968c451c262b7408b9125207245ac76a875b0cce439c4758fb0a3f32d346cb8d811776381c6cd8b8f23f234a45818d2516da2e148d186af1b912db65a68b8f1b2e2db45b88bdf202539565768c83191a499c7c78e5518e608048524da39876368a585cb0b1b45465e8cb8da296972bb45a551a395da468a8efd1df1b452cde5768b36a327464c6d150bf95da42fa8d2d1a51b4545fe8bf8da29a8b35146d14ddf9bbe368a85acaed216934a65768d289c1f383c6d14d219a42368a587caed161d366e5768d9a9c07380c6d14bbf95da42927c9caed1f253efe5768fbea18343046d14e4d9c9a368a601caed1805430e8618da2a3f3365c5b68b7123f12cd66cb8b3516da2efc5988b71173e46a409c8b991f4a3d9c3858ea5169a47dc5f851a99b2e37d45dd8b8d208a365c8078b6f16e246a45b38b6504dd46a65768ce91776381c8d48ccb187e17c47088d9f18161d0c59a8b31163e3e94883870b1b8645cc56e8c3321cd44967038c0b0e862ada6a0c0891a812dce66b8be3090e42026cbcd9721ce00345b98ea5224a33a47308b731b2e439c6748c8e9cc32e445dd8c3f0be2381c7088c0b13d638841fa8db71b2635dc8ba8c791cae0c546c38fe1208a39846e18cf115b6416a647caed1ea2381c5f28d29181642f459a8b311ec645ac475907b1f61365e892800d16e63a946748d971b26323c8b590bd1a5e2a6481c8b6716ca2e2c5dd8b6f16e20abc84890449b2f2bb47038be51a52302c71083f51b6e30fc2f88d7722ea31e485f8d97228a31c48cf903a991f2bb40068b731d4a33a461f85f11c0e384460589eb1c420fd46db8c8f1ea2364c6e19175217e47f2647caed224a2dcc0068ea51c0e2f946948c8f19d238841fa8db7181630fc7a78e7d15da381c61f85f1217e365c63c8c81168139f68ba8e4f1b26311473e8d8d158e31ec5b18b151f2245ac7a78ce91c0e302c0aa90bd1a5e2a6483d919f20723ec462a821f21e61cdc56e905e96c733a47038c0b15f61a747cb8c71233e45aa752caed1776381c8d4902e9b2f2bb45dd8e07181627ac832906715ae2b7c6788d2b23460abc5ef86af1cc2365c7a34b7395da44946748bbb1c420fd46db8e071b36302c85e8d2516e631d46658cd1199e3a948738b6322ea364c7a88fb1221e313c705510f95da2eec5b98ccb1c420fd46db8e0719d244946cd8d2518ea333c6688ea521ce2d8c8ba8d9322d52d8e7038c0b13d630fc2f890cb16c62d066bb8c449d4b33a47528c3f0be2381c7088c0b13d63d3c60e8f511c9e432c6e14ea5966a2cc47b184cf1c0e302c0aa8e2107ea36dc85e8c3f1d4a34ac8ba8e4f1682311473e910f1b1a475c56e905f23e61cda5b9caed1776381c5df8f6f19ae334c6cd8d25224a33a42ec800d1816091c3a190bd187e2dcc59a8b6d16623dac62d8f6316ce2da459c8bfb1ea245ac7a78a9b153a37fc7278d8d234209c447584cf23ae329c695872d115a2a1c79e8f5d19fe1cdc76a8d4b1d8d46867039125177600345df8f6f166a2cc45b68cd316e6335c7b58f6316ce2ce462d8bfb22d633a4605919f21cd37fe6748e0718163a948cf90e69d4b33a47038c0b13d623ac2678ea51a562b7c6074bfb95da381c6cd8d2519d238841fa8db7187e17c46c98d7717f62bb46c98b351662381c7b18bbf1ede366c6928ce9177630fc2f88e11181627ac71083f51b6e20544759175194e432c3968dff1b852fee873917518f22d8a59cc605171a41525b1caed1c0e302c4f590bf0b2e419a892c29717762cd45988cc51ec62d8c8924bbb95da30fc2f88e07181627ac71083f51b6e366c5b98bbb16de300c59c8bfb19d246848ba8c8520ce33c471190e7158246c46cc8aed1c0e388c87390b517222fec71083f51b6e46848ba8c03190a33a460589eb16722f7c4188d811882358c6fe8c3f0be246c42c691b71acd36666cc82970dbe34942cb8d77198230a2560caed1c46439c7038c0b13d6300c59c8ce917f638841fa8db7234245d46bd8f511c2a2b02711caed17f6) (q (ReplayFast.packedGroup 6 0x36ec2f88e11245a33845c8815317be364c6b18fe91c9e2c1462085b915f22e7c76588d320da31f46d28c8715fe3d5c78e8c0b1cea14c471f8cb5196e32e465f8ccb1f4e35dc7268fed060a324c5aa8f1b19262be45828de317be32641fa8d47210239b46848c5314aa0b947a84f1b9a423c6c6498c5308ae29541728ecf1c613c6e73682d31e323c6c30480ab1a0e3aa47e5879d165a1d047734e3f966a32641fa8db71b7648b46708d931ac63fa47278af9160a054c6f1906d0be2384463e8da5190e2e4457f8f571c3a2f7c2988e3f20aa380c7da8ce91af2351c7368c9b14aa43f46298c410b7246ac8e28d070d9234247548e1f14a201d47fc8ef0a1fb393418282e5212e43f27f4cb3519320fd46db8dbb0be238449168ce11d961c646f1906d18fa36946438d9321363fa47f18d9f20863d3c74d8d951e3a302c2988c8d14d62b6c6e58af9204e2b4c83983052232417c7268ceb1aee30d46628b2f0ff21b2477e907f196131f69168c9907ea36dc6dd85f11c222e446c38d9f1b2a14c45d68c7d189a2a54646904f199e39348ef8b4b127a35fc62f8af90d7a3f247108a8915be499a5a5cf1d1816372a827cd87175a3c74605913f1b9531f6916906d19c2364c64c83f51b6e36ec2f88d87175a455c6bb8c7d1ac62bfc5ef85311ace413c6c38bad1e3a302c8c18dcaa09f393482785311c9a477c4038f0508462d2c6908afb19223c84480874120563eec0f787e11dbd413e7828e4f1c062c148274c4d975a361c78e8c0b198e44fc6e5522d966a361c64c83f51b6e36ec2f88e111b3e410c9168c4d1e722e447a48b3519320fd46db8dbb1e722e449168d3f1b0e40346978c9907ea36dc6dd85f11c223d8a697d0411a5e3a348548bad199a35d2854d2051bfa359c8548f791c9d3d267d78dc51f6241046fe8dc31ace3d245d68d751d1a41ac854ca1d151a31746ca90a9191a3e1456f92190dae1cd450c925121323fcc6348e89181e2bec7df4f39989a48b450e8d3f1e7231a462a8d2d201a3de459a8ced19320fd46db8e0119320fd46db8add2502461c6b3868b249a38a483051879bfa358c6c9916a9c033a348ad91871c0134b659a8a1d18aa32641fa8db71b7617c47088d9f22453ce659a8c4d245a287470e8d3f19320fd46db8dbb0be238446cf90431e723de47d88d2d19320fd46db8abd1bfa359c34590d102a22e8255ecb3522de358c6e28e8d1b26332455e4f39966a287479c8a8d19320fd46db8dbb1ce2393c8ad8d671b8a15643458fb702a240345d04f7996522c9c2dd8b6097433a3456e906120ea31ec6c7500d8d5e1d5c8064c4d966a48b450e8c9907ea36dc78e8c0b1cea31446268f39174214c450e83ab151a31447bc8c4d1c2a2be41828c93214138567268b29164e38745828b9b199641545b38b60974339c48ba915b1ace364c5d08add1d1a38545d48fca989b2cd450e8d87245a314454683ab189a18847ff8f1d1816372c70e8fe119320fd46db8dbb0be238442988b91211e2cd49168a1d1b0e32641fa8db7203a311459a8a1d203a32641fa8db71b7617c47088b911b0e314454683ab189a24043108f1d181639d472090ff2212370c8208d2f1d1a385467492711f95390664185311c9a477c64988071c8131166b38dfd24a63a347a49204a11f423c5828c45198e2eb46ba4c459b8631146b1845f144e37f47598d671c7649bc63a8ccb1cb2108c726526f99320fd46db8dbb0be24154674926ea11f32641fa8db7172228741d58af90a6239c48ba8d67188a2eb48848e4d1926201c8474d2d96522c9c09c8b60a45b2cd40a98c9907ea36dc6dd85f11c2248b469790411722378c5ef8d93143a34fc6968fcf1cee31446c38f2f1b863ce48ba8b05188208745948b271fc23c745778e4508be289c7598b60a04f31445468c5d1b2a3e3c1d590269e732a3462e8d95191a29ac56d8f3915e20eac9345095969a4252916cd3f1a5a054c7468b4d173a425273bcb3502a632641fa8db71b7617c47088d9f20863ec47468b4d173a42527e7cd2d02a634fc78e8c0b1cea05ac7e78fcb201a3a3459a8d8719320fd46db8dbb0be23844697904122d228745468b29164e367c2988b61222616ec62a89c922b6377c8bf82671cee46c2806cb4d173a1fc475c4d2d966a34b40a98de3143a2a3462e8d8719320fd46db8dbb0be238446ca8531172240346748a1d15ba4a045468c5d1e3a302c73a8d951daa30cc52685831f9648b48908c6518d249a2806d00d22ea323480e8adf1f0a3cbc6e190411c5e39348ef8d7b15f2499a7e7cb29164e23ac5b04f85966a287480e8c9907ea36dc6dd85f11c22367c20d91231bae3d8e8b48dc2a4d3409c7c751219bc6351482288e91d963c74605853120c2372c1828303224239345b9859f1edd48b62c18a4d151a31746ca8151245a49a2696c1531bc628745948b2717be3c746058e75160a2e6c6208d811a5a4a0456e8f6319d23e12696cd871a5a32641fa8db71b7617c47088f1d181639d459d8dc3102a2ea47e54d2d99f22e6c5828bdf16522c9c64c83f51b6e34b46b38de302a631045b083149a5b2cd48dd4f8598663f2a55ecb3520822e6c582905518622d9c7d78abd1c753ace2188189132d40366228f2f8c363cba7c6ca8d1d3636548548ddf1f1a264c2c1900d18aa3acc7c280a51fe6) (ReplayFast.packedGroup 6 0x3c7450e816b1eea314462a8e429ee72f541578f72a4a736dc60083f50b3a4532896cf1d1ce23f2c8a68e0f07ea46dc8964f6189fa24647b04e9182a62a4c74890949aa3380c6358c691c3d481672792049e2f15ec78b524fa49e3c728ddcb350c4a1ba45e04f579eae39c27bccb9b17be31047bc83149ce32cd47388b67237539c66748b351ce235449298a731bfa45bc6eb8ac916f22f6465d8c5d15b635849024c5da2b63c745468c5d14ce29946468f8b181e419482d8b171326080458791af1ef92de659a92531ce235445398dfd1bae2de45c78d8d23ca49b46e28d8f240a427c35790229b1f30d46288d8ea4db2cd4929821f2375363e6c7926ca13f33046aa4dd79bae494c6fe909f1f96338c6b68f30a13f2cd461a915b213e494c6a88a730fe237f47388b8f2062289c603503184de36743898d5304c61d5c67492051b8a40c456d8e19131a43e2812cc3f204a39d284fd2531aa229cc3f88dfd1ce22e3c6c6836104de36743898d5323cb2cd461a82630eae48146e2926d18a2363a6ebce711aa237f478e8b351f12358c6c98dd6a2df2cd45c78c8319023714902821f184939968ad8e649ce339c49298139166a46ea929cb351aa2494c7468ce922de37f48f24c15977a310288bcfc3188145be78e8a8518aa3e043f08f749aa3354459a8dfd22dd383e6018e0f18062c4488b91a49c1f383c5f38e749f332cd454f90aaa2130a4c5c090b9172e442468b8f990526218c5cb8ced143a2a345a183ab21163a846bf8d87062a2a4a884ce272346442438d8df51b0e0c547e38f6f13a630527cccced16bf17c47088d35966a375c6cf8dc321563a343f88b811a6a47ba5c0cbe717d6465a636c939143a2a146368b8115f239ea636ce031e3a2cd450e8d1918da45b460f8d7b16be2f1c5fa8bf31f322b740bd909f2276375c6c98dc31ac645d48b48e4f1baa1c6c6f88ea0a13f2cd47cc8adf143a2d7c0bd87652276389c6cf8f9d224531b68db8f1c9f3b378c6288f9c9f332e0478e8f99143a2d7c49c8a8514ce29947ba8c6d15f23d6473d909e97030eac50e4f99977e24e450e8a85156d2d7e78e8a85139231545af4d7ba2b6141c6bd511797d639d2818cde318a2321c79a4e099c123c728f0d1e11e392dd64cb8b750cd540966cd8df39b2e349260acbdf182a3d028e8cae323a1368659a8da09cf73c1473d515f9e3a333c654915f21e2316c6f98e6c96e3335c77e4acd873a3c725d6c97d1e39339e3268f1c9c070b1c78e4bf78f823c72782c4731e3943fe0748f1ca2b727ac78e4b058d623c7261ac1551e39378e1238f1c977f1d0c78e4f15969e2d4478a4c73977e31ca6a2c4ed212948b65b39054981706ec51389969e632cd47984f1d9e3a302c73a853117be48b418a8b911a8a3f2c6f18c351c9a2c148ad90ff1e0a3aec5fb8e02a2b732641fa8db722b637f46738d66a2b72c1478e8c0b22b648b418a9205175a48bc6e54b05966a14c46f18c351c9a2c1468c8f1d181639d46a28fcb19320fd46db81530d5e2b3459a86af02a614c46f18c351c9a2c1468c8f1d181639d46a28fcb19320fd46db8dbb0be238446cf90431e9e37f47278d6716e2201c3368559204a28747e690bc959b45bc6b18e8d1b262b348188c5d222e378c61a8f1d181639d46a28fcb0ab22dc288bcd671ce232346428adf222e41926f1cb911bc63e6478e8c0b1cea35147e5915b19320fd46db8bad21fe2e028adcf1d181639d48ad8fcb1a8b20c46a2922d062a2f7c78e8c0b17223d1c22f8dcaa2b732641fa8db722b62e446f18f9921fe359c6fe8d631b262ea287fd0ff03862dc27cccb91245a0c545ef8f1d18163d0422f8dca9bc748b418a8bdf1bc6054c620515b966a14c461a8e4d160a32641fa8db719ce456c2988c351c9a0c1491c515ba2ea39c48ad8d931ace40c42ac8f9899cf48b418a8f1d1816378c0a9922f1b9548b659a8c9907ea36dc6dd85f11c2214c46c3922d19c2339c54a8a6b22fe2bdc6d28adb20da30d4726830520e541b659a8c9907ea36dc6dd85f11c2248b457b8da519ce2a548368ce11e3a302c29892352472343c7de83051b963b2c7e28e4ca46b3c746058e751f962cd464c83f51b6e36ec2f88e11245a33846c3853119ce2a548bf8d9f213648d457b8ddf2362139c6d2906d15fe3d5c78e8c0b24723ef41828dcb1d96393457c871919a21a7c7458c18a22f139c88b8f8d21ad445e273814b1b2a445a57bcd8720da3c746058bad199a44fc6e54ce7966a41b46738c9907ea36dc6dd85f11c2248b46708b911b2638746c38f1d181639d45828cc915ee0a8c82a8ce91f963f246bc8c7d166a32641fa8db71b7617c47088d9f20863d3c74d8d9515ba30cc39a92811fe2417c5694c7d9b4a2eb489f8dcaa0db2cd464c83f51b6e36ec2f88e11245a33845c88aff1e3a302c73a853120da31f46d28c871fd2359c7de8aef15f2070c64f81512052425c3108c7118ee325c7298d21133243347e54c9f966a32641fa8db71b7648b46708d931ac617c47088c7d1b4a3fa47de906d15fe359c91c8e4f160a3c746058dcb08be070c7f28c9f190e2e4484d8d3f17be367c8218f4f1cea3a6c6ca915520c233ac56e8fc9169a1abc75c8f47036a2d1c10e8fcb1fda2dc44cc8eaf16a6332c1ab91ed17d221dc5694fe9966a378c64c83f51b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0c5498ea09b173d3c84fcdbb0be238446cf90429b8b44047a78dc52086427c1fa914d17022a7c85c90bf04ce2d6c6cf919f1f1231c46348a1d228a419c8328d8b204a2b6c1cd85971b7e30f48b79156a13f3d3c8218d9f1c2217c46db8dba9b1f2e34663893d23e137168808dc5227638442f88dbb1b6e0fd48a68d410b763eca6e2cf4f1b3e410a5ddcbbb1b3d41f66d08e8c968b2d1c5a2907c9ecf3c547b34de793f243546f38f0ea4db31745c08efb0e32158c6c08ee923dd47964a390249b5336a48255255a3b6405259ccb9f167249526c9cd9319c12eee5dd8e109b1b37546b34b1782022c5a8d7cb8123de46bc9174f7d98aa3dd28d7c3ab1a1e11048e18c931c1d2c3e57c8c970d3a30da58bcb81160e024c8128947223d3cfe6db83f51a0e135c2e18f3e9f0331548cf516b9926375a71cc2d302a638e28e0c7f123813dce7b98f40a4d72bbc7d551c18c362d348e08cb304c6186c5c58d45195229648ed926a984b2e2c10f8c2499c3338450e916b18aa2a2c7ba87e119d23e0253fc02120493b465c090b8a40b322464292049d5f35ac8b78b0b170247bc820d1831a661c6c6c383151a2535ae5c08d6b1b7e410474b90b91b3649f45ef8b4318ba332c5858b9b08be306471e8f411a0e465c69285b9238a342467480ab229a10dc58e5041a082332c8db8e26a0832d0c5ef90411a0e306662e8b8123de2c2c5cd845f1c7a3d048cb88e919ae36e460c5041968641046b58dc31c2217c46dd8d6197be31745c091ef16162e6c22f8e3d1e82465c2dc8d81238a2dcc3318f3fa29a3cfc6ea4d6b976235ac6358b5c9ad72e048f7868b1ad638442f88dbb1616373c5a18c472476070c6658dd518ee35848a684371d5e3b446838a7f1832451c0034d6b9736367c5d88e971ad643ec6438aef16ba31c463b8c97178e43348a689991ca535ae6b58c6b0d1648ea6b5cd9f20863d3c5d88a1d15221a2c8308add05462c7e58f8b5916ae35aa618d15121c535565948b27198e04e46aa8de51ecd2ed666c8bb4a08333848208a1d1e2230c47d74f8b9d4217c26b8c83117be213c62e8d711cb6465c2b18487237d35865c091ef10622f7c4278c5d19b61cb460c8d710ac629bc8cb4c5d970211048f74cbb8eca1f9c8cb4ee988822f7c6208f410bfa274c8df8fac9b6704948998db31d79325662c8c951dd145be5c0916e96f32e043c491ee96172e045de817b012a2c2c85c4dd78756470a8b7c29323dd37f60bd80951f5929ce5c081a323dd38c6607902497ef28742818ea10be238446cf8a8d23a3287448c8f7518a231548914c8d991a393c8e851b98a0646e25a4cb49168e108262bcb8123de3604549c78915253e5e5ef81531b4e3102566c68b1b7d2eb65c091ef16e6167c8cb4e099c1239c283bcc3514fe41da55fcabf1e39394e6f18e52a4c3456c930517da2fa3c727e6d15b1f9938868ad8e209c0f2eb4703511f975a447a55dcbad15752ae68ad8ab89a0b2b346824d8b966a362a64ccc991f2e34640108e3d1c9d327659a8c9ca423484478e519ba3363c726a0cd411e392c6e5668b1a98672efc6195047966a411a8d3cb35234d39ce59a8e72a19b2cd4866509b966a426a5aecb5d1e39380e7018c5697ff2cd45ff4a91966a2a42743cb351d0d44a659a91289acb2cd46b25089975a42227c4cf891e393d667ac8f1c97f32cd45fc50fb966a43ea8ded1bd1e3930266048f1c9e7f380c79f4c1f9c06307a5d8cbb11e39470e8e18f1ca3eb47d478e4c47988e3c728dbd1b71e3935366a68f1ca4d72cd4935505f986a417a8b8cb3522e148ee91d8f1ca493456c5df92489edb3db478e51fda2b647f290acb352429386661a8e18a4f32eb493c4fa19f4239c28b0d1611e393d766f18f5c9faf2efc7eb5233966a48ca903cb35240d441659a91049c5b38b478e50ab966a42aa90ecde3243943e68ad90f89e233c4478e514f9bc6453a8a8cb3522a143fe8ad90caa28f2cd48a351b1a2b646c28a2d1451e3945b68b68f1ca33f467c78e51b3a3663c72616cc2d1e3944f659a913ca2ab30d48aa4daf9bc636ba8c4d1891e3941ee83d8f1ca36b46d478e5119986a44627f6cb351fd9400e59a90029eeb3dd478e50f1a1e23c72846d08d1e3943de87b8f1c9ef73dec78e4f819f023c72736ce6d1ead303e8ad8c0e9d2f2cd474b4eafa1fe3aba7d5cb351f55405659a9014a00b2cd48024bc1966a2f027afcb351ebd384e7098f569acf359c7384fa3966a3e8a6eccb351bb1410659a9040a0872cd48215113966a444a891cb35224530de7cb8f1c9cf3378c73c4ab7977e2ada740cc351d012c765d68b1c9e6b378c79a4dcf986a41da83acc3520e941ce61a907295db2bb46e7818aa0cf456c8335065a2b64192831d15b20c53cb65df8f2ca0c330d48304f239bc63c8a790cacd1e4141768ad905ca0b7456c82d4f059e0a142a582cb05186d30365668c0c9dff2c1477f4e1f9c06387a77acbad1de939fe6f18e7e9de7378c7794eed975a3bb2775cbad1dd53ba67018ee89d63380c7584ee7959a3b9a772cacd1dc93b8e87f8ee29dc343fc7704edda1fe3b7276ccbad1db13b5e5d68ed69dab2efc76a4ed3a1fe3b4a768d0ff1da13b1e5df8ec69d8b2efc7624ec397ee3b0a756ce031b763a846ea8ead18b20e445e38b191c612aa67cc8aa89c87) (ReplayFast.packedGroup 6 0x43fc6bd8e65157205bc6788597164630f46828dd505a6436c50e8d97235e40dc14b8f1907a232dc5dc4d3b99c23b448d18e27232645345858d19152231b46bd913b1b862c7469d52058be2393c9028ce92361436e0b7826721b640dc84d8bdb096e357c78550db85a6436c62b8f18963b1d6c3ef8e869a772b746194a919ad63a845bc8b9117023b448d18e27232645345ad8a91162e35048558e871d1a3a448f74a919ad63a840a990431e9e2de46dd8ed11702468c7139193229a2c1c5e38b5b204a3cec5fa8bf31b2e2a447d78b1f068634ec6ea84d3117233a458e4d3b85a6357c4788d3b1e19365e6b58ea116f236ec5c88b811da2468c7139193229a2c1c5e38bf517e62d6c50e8c1f1baa46bc4698d5f1f623a3474891eea35f054c6c091aea26735048944f3b97ea2fcc5f191a31c4e464c8a68b0b1a3233fc2ce8f3b1b2633848a6859d1702389c6b583151b0e160c52691331c4e2e048a68b071b2e29344598583043a3f646a185b91a720c546c3914d127233fc6b58b91181a367c708913b0be232146dd8ea1167a2de47468c93211a0c146df8dcd22ae3c2c61e859720cd30366c98ce1172229342c18d391b0e35ac60690431e9e2934459914d127233fc59e8b3f1b263a34821914d1ad6358c50e8c1f1baa444c7c48d411c9e3ec46af8ea0981b36ec6b391750be22de47088c93211a0c146e18f2f1e663882899cc011b76359c8ba85f116f238448f78d9f192642345c883051b8624f47978d7f0d7a388279dcf3b2266364c6708d6b1ac6343c8b78b791d4217c472792051c2246c46e1853d15b630345918e649e772e046b58c011ace2de491791ee967f2a4458f4b3d8c7a2e4469f8fe1169a02b475c8f33143a2cf459f8c1f1eea2dd479d8f371baa316c5b3858123ce3ad2799cfeb1a7e426c7995193a32642d47684d6b9ad610dc8a68d6523263ba26b2cd6518ba3aba6b2cd651c2217c46dd8d6b0406300467f8b8121722f7c6c085d90b722a646b28e110be236ec6b58203180210dc8a68b8114de3dbc47191530e5a2d0a85ccf4301ae47ba54ccd6b086e453423f8b811532359470885f11b76375485c8bdf1d5e345c8de8b1316063a9c75685b911d23e6c6dc8d0923de326c6238b5d241e12546df90f1151d3ab66b28e110be236ec6ea90b917023abc62e8ee917be35ac1018c011ff6035c8f751bd9aca38442f88dbb1baa42e48de8b5b1d5a40928decd651c2217c46dd8dd52172359470885f11b7637548de8d6b0406300421b914d17022f7c7748eaf178e31745b98d81154a47ba85ccd6b08fe2ba457290b91d622a3462c92109ad7359454c8d6b227638442f88dbb1cf62d6c57d8b19204a457455d8e7b1d5e2c645e38cd722ba2d6c8128afb170231747748bdf1aca2a646b5913b1c2217c46dd8db7237e158c3319092a37f392c33191bf210a16e48008df723de070c55292131802341c49487d91b823bd4703825502de448c5668ed2957737544b8858709a635447588b1d1dda2aec54b8267164a03e482e8d0115a22b3c2b08f0515062aaa58ccafb1632359470885f11b762bec8de8dd51cf62c447538b811d5e31747748bdf0e5a47bc4e9922b1b063fea58ccb0f22992bee73d8ed11aca2a646b5913b217e45745888afb16322c5467c4ead96222bec58c8b1519f33a9c7688d65153235ac89d90bf229a3abc62e8ee917be2d6c70885f119f2301c4e98ffb062a23a46dc922b1a0e3ab28aed14d1cf62d6c5e38c0715de3abc66b8c5d1dd22f7c67c883122ba121c8668b731faa2dfc8048d8120222a947fd8bd7179220449138d709d5f46dc7134a7f833e29fa774ced1234646dc7134e7ba1722a342ac8af91cf542e66b28a991ad644ec74b90b91b7d2a665a18b8123de2e5c65d8a9916862e048f7894d1b0e460a54cc31515323ba438d4a99929a460a74ccb97198e06d491f8e99209535966708d931aca367c8218f4f143a2a4454e8ad31d2e3b4454c8eaf15f2070c78e8a99199e2f7c6724f1d9b861a2c5ae90b91e3a311c6358c7722ea386c83088771baa2b5c6bb8aa3198a3b8278ed1491e393b868d1926ca4f336dc6ea8dc109a649e26d7d0431e9e28745488a9d1b5e2b4a551cd071aca367c8218f4f143a2a4454e8ad315321cb40a1914d21f636be6a09129020236ba6b2cce117be2a645d88dc31e223594672cb9722de2e048f78cbb19c92a668db8e269f5f410c6138fb11f5e2a645ed8dd8953b2a7455191289dc73b8c23f8ee09d5b1cb418f8dbb1d423ab46ea8a1d1116387c84d908d18a62b348824a8f9c3e314c87d4e639cc629b27b9cb910e36361c6a491bf062a3dca85cc68b2471440662c81e31936387a6e2cbbb2085362e6c58dc522023d3c8218d9f102a44ea6c5cd8b1b6e0fd45c08a9f217237148808a8f1a522f944758fb297cb264483d4a8f951e362c6db83f517022a7c85c8d9b17ca34946e291011596303c4758fb2951f37142438d8b1b6e0fd45f18b111e9e410c6cf8e110be22e0454f90b91a1a440485a8a8f062a16e484d8f9b238a287493e8b4323ea3a8467d8dbe951f37146c58db707ea2e0454f90b9216a3d3c8218d9f1c2217c4547910115c62d5c50e8c5522c24a2c56b8f58981f320c4c88c0ea2c32de48b08ea096af42d42438be317022d5c5ac8c9d1ebe2dcc8408cdd1782)) (q (ReplayFast.packedGroup 6 0x363639684d71b1939966708c0519da35ac7328dc2a36330146b58d9f1ccb38442f88ea109ae4632602cb8118ba33b46b5914d180a367c6df8e1115b632042f88e651b763a846788153236247bc5c8845f245e0c547f68c3d231a3cfc82f91469fdb3f847f18cc50dc2431c6b78feca36328746b58c051b3e38442f88ea11b763cfc8c64c05a29a2e0462e8b0b1ad6301450e91b1217e1c7c7688f971f322e748fc921511d242c46dc8c510fe23a4c2fb8ef3243a359c6838db71cb6370425591ee9f3345348d890bf1da23e6438f8e8d15be30ca8d8cc05229a3e5c6748ce1143a2e0462e8ced1ad641948d88ad715be17c47508f8921563a448f74f9799c22e0462e8b0b19da35ac6408c791b8630f470885f11d422e441b08f9723de23a422f83030ff2401a748ce911d1930168a68aa91da22d6c85f8c0515523b4485f8b5b20863d3c5508c5d1a82099c4e48faf233e46cc6688c7118d22c7c8a29067173a1abc8128bc7164a46ac6838eea980b3a1c6028b13161e4092589ced1217e2c2c589849d223e3a9c8338d0719ae2e4463a926c9bdb123420d8e8699db2c2c6768ded1b2634c46b18d6b14e63a8472785f1172e45bc5858ced25160c546c38e1122ae35dc63c8d9f17022bbc5a491ef15ea24f4547913f1afe32e45fb90cd15523ebc5e3802117ca3a1c4588c6c969335ac5398b9722de2c2c676928b0b7234e418a8fe11b0e359c5c08af91926311c8b591ef211a375450e893d227e117c67a857b196e32e45a48f1f16aa3e8a6f6cded1c4d29ce6768a7316162e5c9458d5d222e29cc5c08d7f127a47ba88bc6bd0a062c2c4fc9117194234c408d91511e512ff64718bfd20a22dd288bcd81222d42f62bf8e869d0b23fc1f6857b1d09445e58591ca99db45bc5858ced1b0e0c548e58d93229a34c46b18d6b1d42393c88b90bd0a0e364c6b58ea10be238446cf8d311ac6393c6b3914d171633b46c383151ba637d438c8b0b217a2b7c6bd90651c4e31d46348c832326467c8918d070286361476c511799da361c18a8b0b171645345c08493217e2f7c88b8e270bfa3dca85ecd93217a2e2c6768d87062a2c2c8fc50bd8be238446cf90431e9e34c46b18e4f229a3a3485e8f89222533b66c9914d1a6233b46b18d6b22ae43dc6718ad9174632ec75085f11c9e38446bb8d9f1a7631e45548f811da23a1c85f8c6ca1ef455c5c5914d1a6235ac5c090f71b3e384489d8c3d0be23a8479790d524fa2e048c191eea4fb389c93e8fd71d1a3c2c63c8b0b22da124c8338597204a32846188b5aa4fb35fc49e91eea1ef364c8ab8b8b229a34c46b18d6b21ee2e2c8a68f2f153a2aa47688b5b16be389c8c1927ca1ef3a842f88e4f1aee31e487b8a1d0c362a346bf83ab23a143de8218f4f15422c7c5548adf0a0e43dc7188b5a98db08048334cbb97162e0435e8d7f127a47ba6e9cb0b19fe374a650c9c10b72472c6504befa2a21c2c5f7520598c63bfa540cfa715023e92698cb8123de45bc6985193970247bc72d8efb0b3e335c8cb4a9da1aa3cbc7d74dd193223a1a698cb0b1a66331c8cb8fc7227d2a3e666913ea203326c8808a8ea26744cc87d4f458b86341c79f8dd521f6326c7a28a5518a6387a66acccb0ff233546988efc9e8b31745858d0915ca20645e38be319ae3d127c0cd411f0243ea8c6cb8123de369c5858bdf02a641648cb8cd7231a054c38c85631b02374485b8f4317963c1a8c6ce5b179a2f247a185b911d242dc8c64b3584ce30b281dcd631b253e2e7c58b8107ea36dc6dd4f8b8be23842533ca9b1b6e0fd46b58f8b14cd2a6e5338dbb0be1299e5508e111b3d2a865508a67153644a26c5cd8b207547fe8ff85f11d3a36dc1fa8d6b1d4147fe5328e111b3d3a7674e8b3523fd29965328a9c961734645859193240a32ec7138c6d1b2645348718b7915ca2ba45c091ef172232546498e11227617c46428dbb1baa22e47588af51e4132566cf8e9715523e6464a8dd522ea35ec7488e8c992b22e464a50e395ca2ba46b58d671d4237542f888b9192a38446cf8e9698db35ac6368e110be23a845bc8dbb1b6e464c8a68d19161644ec6bd920515d62b9454f8ae717022f7c0a982d323de3c14549831511d2426c6f090e31d1a3ccc9298eed1a0e1b9478384bd1b813c1650e8a8d16f22be41d591f51e0a422c6d9925298db481454f9193229a367c74b8aa918da47d469a5205a40a45bc6548b911da22e048d18e27232645345838bc716b6409479d8bf517e62f8c6698b0b1a3235ac76b8d9f1c2244ec2f88c851af636ec7508153164237541698ef51ad6367c70885f11d422e0416e826721b644248f74ef5a0ce165c5928c3d1dea422466091571a0e35f438d8da91f4e2fdc7d14ed7a40a45bc6768b911da22e048d18e27232645345838bc716b6409479d8bf5161634646b58ed71b763a845488c6d163a2e048a68b07204a2c5c7c08d411a9a38e487d4b179d0e2c5c88f8faf117238e25afcb171a823a1a590c4d3117234145908eec9c7337544fc90d5199a38e276bcd931c4e358c2f88e4f1c2232146bd8d3b20ce12745928ed713922d7c7434d3b85ba099c69a8e86a40b33846c98ed12346389c5858d191ac648145c08ed12346389c8c9914d160e2f1c5fa8bf316b640945858d191ad636ec7508d3b1b3e36fc89d8c8915b6) (ReplayFast.packedGroup 6 0x372c694916d18053de67088d9e99db33b47bc8e969613366c5f58b091a49380e6028d070d3e170c7018c269ef32cdc6db8a1d151a343c6dd85f11c22367c5d883ab2086359c60481531ef2309c62a8f7499b3336c7254e5b9df6396c66b8cd91f5a167c80a4e9799da343c5c68e97166e36dc5c68ced1a1e36ec2f8922d001a37d491f8e26a45b33849168e111b853a5e6db8dbb0be229b48238df5247d2bb661f8aec9c07380c7364ced943a2a341d58dd718e23dd25add1131d193a865e990149a7f0034536922d998e2e4c9164e279b6e33846dd85f11c22370a54dcdb715353a7674e8db79b6e30161fa8d6b9ad630147138d3f1d4217c47088d9f16b633b48b58e9699db364c6708b5b1ad634fc75085f11c2230147138ced1b8632246b191a71c9e2b6c8394b5b99c233b46b58d3f1d4217c47088dc3180a0c1471351a7a34e33846b58d3f1d4217c47088ced1b862d6c6cf90431e9e30147138c8914ce41cc56e8b1f161647940da914c961733845ad8d3f14ce35ac75085f11c22367c8218f4f19da370c6028e27191241cc56e8b1f0d5e2e445ef8d671616301c6498c472386117c6ea87e11e8e466c6c08cdf178d469e6028e2722d6287269fcce11a7e33b48d38dbf24ba360453688e91bc2370c70885f11b762e048f78ae716f2054c5ef8aa11b6a33845508b4d1a7e33b48d38dbf227a3b4492e8d8114da2d6c6e18e110be236ec6028e2719262d7c645914d036a44ec7428cf505a637541728c531bd2380c22b8e87204a067c55f4db59f5e0a8c1a1913b1b6a3c3c786863324a612f4169914d19d249e46ea8b351d0d3a16670925d11d237842dc8ced234e370c70885f11b762e048f78ae716f2054c5ef8c051c4e3c1c74288d51baa3e7c52a82e518a634246f44aa199c234fc67691a71b7e44f492e8d8114da0c545ad90431e9e2a846e18c051c4e2c7c7ec8e2119c23b446cd925d062a38745ad8ced234e370c70885f11b762de45ef8c051616389c6618cc9187a257471e8c7f229a465c69291e51272351c5908dd49c4344ec53f8e209fb32e048f7845f1a7e33b48d38dbf227a49746c08a6d0bb208747ec88e91bc20c547f38fe51fc22d6c5738b7902a62f7c6028b0b1c4e3ebc6518b5f1b6a3c3c786914d17a212f48a58bfd20e149765c08a9323dd34fe5c091ef152623a46f083151a7e16e467691a71b7e2b9c5bc815322a249748558a1d1cd62a2c62a8cf51ee949768a8925d24520c0c7358e8d1e1e33d45428e42a34f2e048f791a71525337e66f86632101469e4748de1062a469c70885f11b7636dc6028e27060a32246498b8123de2b9c5bc8153188e47d48e18dd5228e33d452687b11d0a41dc783914d11aa12f46e78c011b8229dc4548ec2a34f364c6028e27060a32246498b8123de2b9c5bc81531b3e2a4c18a88e91bc2311c8fa91c3143a3a5c67a909b16b641cc78691a715b62b74746834321f62d7c8a68e851baa06d48ba4ae799c2341c5bc8153180a389c6768c9315ce370c6df8e110be236ec6db8da319c233b45738dc31c2217c46dd8db71b7e341c6028e2722da307c6708c051c4e45b46768ae71b8638442f88dbb170247bc54985b91b7e2c2c16988f11aa234340a98bdf180a389c54f8ae515d63a5c55490b11f3a3c126a8cf03178d307e6ea84d3183e29546a88e9722022d6c50591e51a0a40926d1d14d0a2e206c1f68dc11baa29546d191011da22d6c22b8c85204a394c34d913b033e3b92781ccdf1e052b9e6028e271926341c644830523ea3c846238ae71b2630147138c93060a470c3f08c471912341c7908b1b1dce47d457c8b7917be358c28b83ed1baa39b46dd92071b8217c47688b5b0f3a366c8128d771a4a008464c8cbf22e92b9e8a691e516b62b9c57492071a3636dc6ea907711e218245538dc10e12339c7a54e53970239d46428815220a314c7294c8599c22f7c6028b0b1c4e33b463a8c8518fe32246458dc31b7e3ebc89d8c3d173630546798d810c2629b28f2cc051c4e28bc8f24d059a0a1a6c6e04c059b262e048f78c051b4e44ec6cf8d6b1ac6393c75091751b1a45348c68b9108be1a7c7a24da799c2364c6768d6b17022c2c6658da723fe299c6b38ea10be238446cf8dc320863d3c5c68bdf18ba38f48f78c19232e117c6838cd71e82358466a83150b7223a45698d771c3a47146dc8c7b10ee415468486631dfa33c46ea8d15160a326c52a8c631c3d369e8c685c30d3e369c6658b0b1b1a2e045ef8153173646b418a85b911d236048f78fe11c3a3fac6f08db920aa2d9c6b88bcd19962e6c5c091ef08822f7c20e90b71882465c474859f1b723bf25e6cefd1c7a117c5e68bcf232e3af477c909d10562ddc2104d71961646345ef8153235a0c5470e8d811702335c8178f6e9b1b364c6c68c051ac635ac5c08d711d42393c66591ef17be31744189059173646ac8cb4d719b4e36345c091ef16162f7c6b84d8d99c233b46b58d07063e214426b8d8d23fe299c6b38ea11b6e17c46e08e111b3e370c8218f4f1e4635ac8788d8c9e4743ec5698c8718a61c247914cf397be2e6c4188cf2980b3014732831f175939967328adb158e46c45328c051ad648e457c8af315ea2eb46838d8d1c064404878808b21f644a46298e54975b30145c08c5d17be2c2c8f78d719ae22eb45e48d811ff5))) (q (q (ReplayFast.packedGroup 6 0x43e66e890f91eba080484d4dd19162374284dcc4f1d0d384e1008e86a4c3344c9308c0317d63f0c6dd85f11c22367c59b8dd72076393c6d08adf1a262a2455b8d671c26472c18a909b24663b52930cd1303f2375c6c58a891b762cdc81d8e4f0be249846dd85f1153638446cf4a9b9bae362c6898a891b762cdc81d8e4f1536384c87952619ace49847088d9ea4c3344c6dd85f115362b7c145926117be2e2c677915717fe3dcc2fe8c40a4c335dc93090191d0d2ade56f828b156e0a2c56f9018956f2adc7434da19b1636ec2f88e8d1b4239cc610501988363b52709cd131b7617c408b81ef1c262f7c8e5901917fe3de493085fb236a3a1a879cadf1b7617c48798adf22ae1c6c8a892331da943ce6bb92611d0e106c76a4a899b1636ec2f88a8d151243cc83e4cd999b2050c6528e17000d375e6dd85f11bae33ec6388dd699f738446e18a1d1b8a300c5f58dcb19f6186c5c58d0f16522c9c8b4871b1b0e37947d2831508623d845e58a7099f7478467d8d6698e32bbc6878b29164e31c4885871b1f4a10c48858df50e320e6c6ce871b0c36333c5c58a1d239a3eac605835b16d6018463091b91f5a359c6698c0522be3d5a605d1cd16ea302c5e48b711f5931c66dd85f11c22370a8f0cf1123c2309a6ebca1d151a0eac6eb8c711ee92cde59b8d8b1b7617c46658e111b3e2fac6018e0f1e0633b46e58c6b1a1e1a2c6b38a931c3a0a8c54d8ce912ba2b746198fca9c3b362c6dd85f1062a38746618d7718f623a46f081531ef2302470c8ad3153621dc1c581b51f9644cc73c81011cda39fc64382d31a0e2b0c7838cf71ef531ae6658beb1806372c6c58dbb0be238446cf8f0319da31ac151907498d7362c6dd85f11ef2302456991551c3221dc54d845f17be35dc6bc86af197e48da83acaf915362b74544907520c231ac8468dd7149a396a665cb37171a332c7818ced1b1631a46878a7705463de45a7800d1b0247e25a7d05519d233c46048ad3169e321e64388771eba0e2c9024c09951a3022779cd070b863bcc6298e6c94ef33b47818dbb0be2332c5c68bef1b423a3456e8a771e06362c6dd85f119da332c5c68bef1b423a346348d0f22e22bbc5798af51c22367c70c8f791c0636e45448add171a332c5cf8cef20be2b4c8788f7d1cda3a1c66d8e4b156e2e0c67f91389b732e346658d791aee36e482a86e1001a360480a8bd51e8129de6b38a89051633a476a4e199b7617c456e8a891c22367c70c8c0915a629dc85e8bbf1cbd42f685e8f2c9e832f4c7a04c699b1631a45428aef18d2362c6dd85f105463de46438dcf20c233ac6238b4d159e39b42e18c0915a621dc6658b8d17de2e7c6bc8db920aa18941c69255195a47b2542cd67150a2ec45698c8716ba45546388a7b19d23cd2542c2a31ef130261d58c0898d3362c6dd85f119962e345f78da11d1a2b7483a906118d631a45428ad314ee2a248e18a4d1d892a1654283ab1ee9396e5698a771d8936e65c68ccb1af235dc82a800d0e16294c8078eab1b72431c72d8fa3168e38926d7cf11133236ba6e2cdb71b89427e6db909e977736dc5dd911295372a6c58f4d939b6e364c8ad8ce90546432c7474f8f9d3a3e3a8bacdb722ea364a670d1fd19c147b68f68d92a14f3a748534e6d980a39b26ddcdb71b75370e6e18ce09c2730147094d679b6e359a569ce9d15362b4a6bbcd771b253dfe74e8a9b1efd36ae6028dab1ce135e66bc8d929a2736dc6708dbb0be238446e14f0399c236dc6dd85f11e06344c7818ced166e36dc6658d0f171a362c6dd85f117de411c7338db715363a745c68ccb173e2d348c18bb5180e40bc82a82a3036a33a46a78b4f1ef23f2c6b38f111bc5399e6db8af515de343c5c68ccb1cce362c6dd85f117de368474690411b6e301454d8e9d171a332c7338dbb0be22fbc5cf8de71f5e3de47368e2d18a62b4c74c8e111b3d41066b3904122fa38446cf517d9b6e2a6c74e8c051b1636ec2f88ccb17de3684746885f195245c45cf8ce922fa2b4c7638a79042a3b7489985871c9639b2820d041208a4392689ce111b862cdc6638beb1806343c6e5913f1a661c6c6c383151a25460e6548ccb171a2fbc5cf8bb7230634cc38d8fad19ae2f8c5404e999b6e364c6dd85f11aee3d7433390bca08b411418a8d871fca3a62781cb3719c236dc6768dbb0be23c0c6db8b8d1b7617c46658bef208e07e46028db715363a746c98aef1952362c6dd85f1171a332c5f78b9f1cce311c7368cdb1c963ebc7bc8d671c1248ec5698c711d4241546748b389e07300c7088dc317d63f0c7814e75a1ca3f2c5db8e749e072fac6638c031b9634cc89f91a50e3630146238f031cd92fae5f38beb2349378e569838b1bc6437a5a7cdb71b2636ec2f88d789d4332a40068ea10e152ce67ae8d789f5f32a466d85c31df61c642b18ea19bea2a048c18ea0a4ab003492a870a9ef336dc6dd85f11ef23eba6a7cb4d1952332c5c686bd2096353c5a78b38976b32a4006870b176a37d48ed9183202945f6602917d1e2247847368e4b184d2ed65f08bb49c97336c6528e4b1f52158a6f3c8bd1952332c5cf90d50d3e27e438d8df51bca379c42b8f6712ba3e9c5e98be31a522f8c5f08bd313f2079c5a284ad1f563eb40d18bcb17a243541cd8d9d1ade148c77b4d298e3643540d188bd21ca) (ReplayFast.packedGroup 6 0x46dc6b38d3f17262cdc8db8d67167637d45364b939b422e4c5db8d8f1bfa1c6a5c9cd9b17262ef45ef81530b1a372c5ea8f8b1d76367c18a8d8721a934fe59b91b71ace2bbc69f8bef176e068c6c78d331b0e3f1c7b84bef998e2e4c5f78b9f1952359c59b8d1717be472c2c683150b7223a46c38feb1a723eac5408fa72006373490f8be71db62d542bd83ed1a0636aa741c6bd198e2e4c5de858d08da3a0c6e5904b17aa394269fcb93166e287469f916b1bea343c91f4d9b940e2ef473a4df39be6366a86ac939166e435454e8f9d012646248994b8d969a2e7c5c6871b1bea361c6a491db001a005482a91411d723dc44a0922094db34fc5368b9324c20e6c30d8189086236747128f6ea4c337149304f6f82f602547b75261998e498259bcdbb0be22cdc6468dd7151234645548c8115b6338455c8e111b3e417450e8bb11c1e430c5468f59214e3dfc8d282671f9541766408adb20ba2ae45638e8715662be47ac8f8f214e374457990729763375c50e8bb11ace2b2491c8b8f1a8a087c73152399b762cdc6468dd715522a2468c8c8115b6417450e8af9151a2b1c7c78f59214e2ae42f88ce124722bcc6e88bbb1efe3a346938fd7109e39d2564cdbb166e32346eb8aa9151234646408adb20ba28745468f59214e2be45638f8f0be238445648c091b3e410c67090f5184e1fc454f8ab1212a165c5798c729ba32a7c558859718e52aa659b917495132a245548dd11b762cdc81d8e4f1bae30945798d929513370c5444aa99ba2370c6dd85f11c22367c5548b372076393c6eb8a89171e3094579868b1ace33a4276869f1a1e334487f8ded228a2fe48d58aec9bdb13b46878ded1b362fe46924ded8c6639d2544cd8b1b7617c47088d9f1bae2cdc81d8e4f15b632046468da1151237b47ac90a7031a49246f6924f250a3a1a924cad3249230d48ad8adb23a9309656d8c8120e537466c58dc31b7617c47088d9f1bae2cdc81d8e4f15b632047bc8dd1184a43fc82d9239223233c46878ceb1c322e3c6018ceb1a1e36ec2f88ef319d636ec2f88f1115a6417c53d8d77229e39fc6628e6d1a0e336a779cd671de6302479a4c039c1e300c7268beb2182372c6928c090d1616248fc845f15a6359c7e585b911d2417c53d8d771cfe26bc7d084bd200d3e866b58fa09c33375c6c58f791c32368279acad320be29ec6bb8f35198a314c7368cdb99b63bec38c80070ac6403c7f18fc09b27383c6eb86331b263f2c8a290c0a12b28745d88d6709da2e3c84a87131b3a079c5778b4d1d02311c6758e6d239a10842e191bb17822f2c69b4dc39b76375c6e18adb158e2cdc6468a1d151a2ca45938ab517620eac57c8f591ace3e3c5649021172205ac6dd85f11c22367c56d8c8119d2416c6688a1d151a298c91c911921e23dd468790571cda31541008cd9184613f46ec4b9198062fac6e5845f144e2a4c5c883151fc22d842188420956b371454683ab18123dd462a8c26953f2a7c55a8f93192e30da87acdd71b7617c46708dc51812309c7d890f49b872cdc8ba4dd79b162cdc6eb8dc31a262adc6dd903b1c9e34645d18dbb172a40ec7278ccf22861c6c1cd8df51a9238d46ce8857002a35cc7bc8843185a0a347d18b5116a63c544818f269f473e8c5a38d52985b2e546678dbb2076393c8a1871b073638d46ce8d191ae63de44218ce91a9200546fa88570be238446cf8d77185a39b40a18f151f462d1c6a94ba398062fac7e18ba31b0e0c546558dca9747300c5f58fc317462fac6018dbb0be238446cf8c831ba2419c7e191571aee08042cb8e8720f6430255bcdbb166e370c81d8e4f1a26375c68c8da115122b7c6dd85f11c22367c6f68ab720ca418c6b38c7518f233c46bb8b8b051a47c438d8dad07352e8e5d18f789ae7333c6dd85f11c22367c68c8c831ba2419c6788d73190636ec2f88e111b3e3744833828d127a35dc10085971d0e41ec61f8aef1f5535ce6b98fa3218e35dc10085971d0e41ec61f8fac984b320c6e89064a287027c8a14dad9c6a36747e0d0c71ae63e8a6e1cdd71b863f0459b8dad22ea36ec2f88e111b3e300c84f8a1d184a47046b38f11220a309c7c484cf1ce93f0659b8dad22ea36ec2f88e111b3e300c84f8beb143a2a345948b270c363f0438d839b1bea361c7d28e351b3a3f6c42b8315086247445f58a9324d547466b3855923c2474466684fd22362ffc1ad8b75174a3c9422f82af224d2ffe6bb8bff15be3a348898f89234a39d25ffcc791a3233a483251a59336249c8d24fc1971628748b491e11ace3f047974dad964e2ca46678dc524c21c6c7d284310736367430d8b8b239a3eb63b287e71f59498630d8b8b143a45a48f891e11acd370e6dd85f11c22370a6ebcb371b1636ec6eb903b1a26393c9308dad03f2362c6dd8b95166e40ec72791431b0e0c548fc4dad98062fac7e18dbb0be238446cf8beb1806344c5ca8dad1b0e0c548fc4dad9a262e546548dbb0be22e8c7bc8c831ba22d348fc8bdf062a16e46d68bff1a7244fc6598cb719723fbc7d38f5f16aa35fc35e8d671e2236bc5698e750716453c73f8e6d1a0e3c5a89fd13f1b9535fe5ca8d7f0efe3a4a616cc79185a31b474351439b7617c47088d9f199e2e545d191432096455c7bc8ceb0d7a35dc6418dd11ace3c44569838b1eba318c6278e131dfd)) (q (ReplayFast.packedGroup 4 0x2d347bc8bdf08da362c5698b371a2632246dd85f115de324c1828f2122aa024c43b8d9b1aee35e465f8cc3246e00345ea845f2029359e6b3878520ee3b8c211866d1ef225748964b4d9a2647d459b51b79a260c1459b4b95943a344c8fa8b36a2eb2cdc6898c8922ea287459b91f51a2545d66d08add060a41ca689cd1322ea2e545778b370d5e46dc5a68bdf1ace1af42c68b0119523eac8028a590e362dbc7b44ca999522f645ea8ebb062a361c5b78fee9603163449e8b01152545d66898b3722ea362c7e68d19092600840cf8df31cea30fc6e58fc31e5e368422f8adf172e36ec2f888311d6e462c5478f791eda2b4c7088d771b3e43e2797cb9708be46dc6b389e51e5e35747a14fcda2ea3f3459b8a1d236e45ac6b38d0f16522c246898b9715de3cbc38d8d871f560c545494b299a262ca48ba4fcd9f9a36826f9c021033e37ca594cb97143a2ca45938dbb0be2384484f8d9f0c3645a438d839b1b0e3e946ce8315086247347c48e751d6e395c4938e9e9f132cdc7c48d7b16b545a65cb8a1d22d247846b3858d1e5d3ade4188bdf0e36361c18a8eb725163d1c5e28faa9f9b2cdc6dd85f11f9a38446cf51759a2645d459b91b71ace2bbc69f8d551d062edc6c78dfd0e3535566b386bd09da35546638ca9171a363c5f74d3f966e) (q (ReplayFast.packedGroup 2 0x368481d8e4f1732345c68c8d130be22b4c59b91f51a252b4e56991b705463de48aa8ceb10ee35dc6bc8cbf198600343858a53201e3aac7e04da1943a344c8fa8b36a2eb45d46d091b71a262b7459b8c8920c145d650e8d1323ea2cda68bcb371a26322468b8d8b1b7645d45ca903b1c9e2d345698d670546) (ReplayFast.packedGroup 0 0x689917515b62cdc644830520e545d68ba8d8b1b76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040080021000000000000460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040080021000000000000460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,101,102,106,156,161,175,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b78,b80,b87,b93,b102,b120,b121]) rfl
