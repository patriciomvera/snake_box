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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 58384671)) (leaf 44535388905541)) (.fork (leaf 1252872095844639916863203786938) (leaf 53401953))) (.fork (.fork (.fork (leaf 4506029) (leaf 87421711769627)) (leaf 727958917284696619459446849542)) (.fork (leaf 4260169) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53025075)) (leaf 4456879)) (.fork (leaf 70926889607261) (leaf 4243757))) (.fork (.fork (leaf 4440523) (leaf 52228882915351)) (.fork (leaf 132507057627309) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 15971647750865510403)) (leaf 639)) (.fork (leaf 58203051) (leaf 121506840682651))) (.fork (.fork (leaf 110511187370119) (leaf 4407803)) (.fork (leaf 4243835) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 140203907735783)) (leaf 42336097181701)) (.fork (leaf 128106594902153) (leaf 4538829))) (.fork (.fork (leaf 44964896879) (leaf 66528440164439)) (.fork (leaf 54494462076) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 141304224686305)) (leaf 123710025179297)) (.fork (leaf 851768033450251791294590943256) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 657)) (leaf 106114751766697)) (.fork (leaf 583) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 124806046703747)) (leaf 55958169)) (.fork (leaf 443643552467) (leaf 56335047))) (.fork (.fork (leaf 4571585) (leaf 4424117)) (.fork (leaf 139103053652125) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 55040553)) (leaf 58384685)) (.fork (leaf 99509896388629) (leaf 470624609051))) (.fork (.fork (leaf 100616656707719) (leaf 56351433)) (.fork (leaf 473846227747) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 135805726941411)) (leaf 599)) (.fork (leaf 137997098901619) (leaf 226))) (.fork (.fork (leaf 57465681) (leaf 4440451)) (.fork (leaf 52229017165851) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 625)) (leaf 57088803)) (.fork (leaf 623) (leaf 56498907))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 127005338427527)) (leaf 69827243728959)) (.fork (leaf 70927023611969) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 86322064891931)) (leaf 985462536780692576485103419406)) (.fork (leaf 57105189) (leaf 57252663))) (.fork (.fork (leaf 4424185) (leaf 58384727)) (.fork (leaf 72019286728707) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4571571)) (leaf 955748349207967563039883952259)) (.fork (leaf 53795217) (leaf 4522489))) (.fork (.fork (leaf 16079800114231795843) (leaf 35736342700049)) (.fork (leaf 48934106505241) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 737863646672391243276268879882)) (leaf 139105067163771)) (.fork (leaf 4432411) (leaf 17044242358287))) (.fork (.fork (leaf 135805190037703) (leaf 43085619283)) (.fork (leaf 53778831) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4440573)) (.fork (leaf 106115691372719) (leaf 4538847))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4489665)) (leaf 125909315919971)) (.fork (leaf 935920755438411884356153589818) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53762445)) (leaf 861672762837928402911926845468)) (.fork (leaf 693292364427837485998026178580) (leaf 4260121))) (.fork (.fork (leaf 138003407790235) (leaf 698225385127853240133640929290)) (.fork (leaf 5014110) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 97318389293101)) (leaf 629)) (.fork (leaf 4292907) (leaf 4342033))) (.fork (.fork (leaf 43756789853) (leaf 15976151900248694787)) (.fork (leaf 68727329169461) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 1228113899115955198962762645616)) (leaf 85218258313243)) (.fork (leaf 437334549187) (leaf 452637237995))) (.fork (.fork (leaf 56548065) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 114912724066501)) (leaf 139103322218701)) (.fork (leaf 47834058006599) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4407695)) (leaf 473980461859)) (.fork (leaf 931005867408065628105368862776) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1064700371882249584611597336622)) (leaf 138004616012003)) (.fork (leaf 1079557465668652625655670014100) (leaf 41743278143))) (.fork (.fork (leaf 129207851573347) (leaf 127008828055651)) (.fork (leaf 80814775779332) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4571575)) (leaf 4530727)) (.fork (leaf 457201197817) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407727) (leaf 41877512257)) (.fork (leaf 101716973494325) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4571583)) (leaf 4456953)) (.fork (leaf 57613155) (leaf 4440499))) (.fork (.fork (leaf 4424109) (leaf 57731139051561)) (.fork (leaf 668530540958600925356459376646) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 16084304263614980227)) (leaf 136905775440087)) (.fork (leaf 4210971) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 54696447) (leaf 585)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424129) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 693292363247137775041065943048)) (leaf 653)) (.fork (leaf 58022805) (leaf 125906229502117))) (.fork (.fork (leaf 4506083) (leaf 53002939)) (.fork (leaf 35737416605737) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1049843277800703140339202981928)) (leaf 4358525)) (.fork (leaf 464852542219) (leaf 89619526868995))) (.fork (.fork (leaf 70927023808577) (leaf 476799378221)) (.fork (leaf 635) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 437468783299)) (leaf 112707257376845)) (.fork (leaf 70927023825015) (leaf 70926889607277))) (.fork (.fork (leaf 107211712913411) (leaf 47245819920)) (.fork (leaf 46732801122309) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 53328528744465)) (leaf 57730333810761)) (.fork (leaf 53330676293661) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 470893077275) (leaf 136904835899561)) (leaf 970605442699177659059233914888)) (.fork (leaf 655) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 46173003905)) (leaf 58383297)) (.fork (leaf 4407767) (leaf 26941055115281))) (.fork (.fork (leaf 4571561) (leaf 125907840344261)) (.fork (leaf 55401045) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 34636696870927)) (leaf 46843117578)) (.fork (leaf 136905641205941) (leaf 70925010083873))) (.fork (.fork (leaf 4325695) (leaf 141304224751809)) (.fork (leaf 136905372803273) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 58384705)) (leaf 4596271)) (.fork (leaf 29138736029701) (leaf 47782756376))) (.fork (.fork (leaf 140202833862871) (leaf 69827109511255)) (.fork (leaf 57645927) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 58219437)) (leaf 127008023060679)) (.fork (leaf 444985893593) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 51809779796) (leaf 140204577906811)) (leaf 54680061)) (.fork (leaf 130) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 99509896421429)) (leaf 131407143362735)) (.fork (leaf 4473319) (leaf 4473271))) (.fork (.fork (leaf 66526426882073) (leaf 69823216672799)) (.fork (leaf 53331750395977) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4440501)) (leaf 67627683438675)) (.fork (leaf 58384725) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 139104664330421) (leaf 136905641074869)) (.fork (leaf 4243763) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 119311441666201)) (leaf 871577492225609516479488393296)) (.fork (leaf 4506031) (leaf 4407687))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 128108608643239)) (.fork (leaf 58384717) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4440571)) (leaf 55253571)) (.fork (leaf 4243837) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4538837) (leaf 4260113)) (leaf 140204444672231)) (.fork (leaf 4538777) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 112707257475149)) (leaf 4342043)) (.fork (leaf 50601672770) (leaf 55417431))) (.fork (.fork (leaf 48453926946) (leaf 57731139264581)) (.fork (leaf 56531679) (leaf 1030033819615609698665949691936))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4538775)) (leaf 114912455172233)) (.fork (leaf 4276505) (leaf 47830433718279))) (.fork (.fork (leaf 53330676293657) (leaf 4268551)) (.fork (leaf 55530505150469) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 464584073995)) (leaf 55056939)) (.fork (leaf 4588017) (leaf 139104933028021))) (.fork (.fork (leaf 44535523156041) (leaf 4235779)) (.fork (leaf 4407703) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 136903762043093)) (leaf 443509318355)) (.fork (leaf 123709622509781) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4227393) (leaf 473711993635)) (leaf 136903762026697)) (.fork (leaf 88521223397517) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4268551)) (leaf 101717107974313)) (.fork (leaf 136905775308983) (leaf 54319569))) (.fork (.fork (leaf 49796268086) (leaf 5021748)) (.fork (leaf 1064700371365736244199323451438) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 137996964618331)) (leaf 4522491)) (.fork (leaf 34636696870935) (leaf 4276531))) (.fork (.fork (leaf 48934106603593) (leaf 54335955)) (.fork (leaf 4424149) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 633)) (leaf 18144022437905)) (.fork (leaf 130303739076653) (leaf 140204578791547))) (.fork (.fork (leaf 67626206978075) (leaf 56711925)) (.fork (leaf 132507192058031) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 92919001325703)) (leaf 66526426865737)) (.fork (leaf 92918464454791) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4506097) (leaf 53332287348761)) (leaf 1084509830362490931463398277174)) (.fork (leaf 132506789388457) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 106115557138605)) (leaf 114912858317001)) (.fork (leaf 66526426865689) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 58384741) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 99509359386645)) (leaf 45631544647683)) (.fork (leaf 4587981) (leaf 58384765))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 57269049)) (.fork (leaf 85214231748619) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 137997098901595)) (leaf 1153833264669796396540917596242)) (.fork (leaf 120406926319643) (leaf 112705109844037))) (.fork (.fork (leaf 17043571204103) (leaf 53746059)) (.fork (leaf 4506061) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53331750395921)) (leaf 69827243532351)) (.fork (leaf 70927023349823) (leaf 442032743119))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4407779)) (leaf 792339655980340863884071403552)) (.fork (leaf 4424105) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 123705863938201)) (leaf 4596271)) (.fork (leaf 66527500738601) (leaf 132506789404873))) (.fork (.fork (leaf 57056031) (leaf 4342113)) (.fork (leaf 54303183) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 48934106112023)) (leaf 436126442177)) (.fork (leaf 1247920940039705221736103870584) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 94018647187587) (leaf 55827081)) (.fork (leaf 57449295) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4571567)) (leaf 56138415)) (.fork (leaf 68727597867061) (leaf 69825498701903))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 141304224768245)) (.fork (leaf 48934106603603) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 454113813233)) (leaf 52822711)) (.fork (leaf 42334217707533) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 455724622579) (leaf 732911281978543932467369508872)) (leaf 4440493)) (.fork (leaf 58399683) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 141304358904033)) (leaf 673482905652376172523805573128)) (.fork (leaf 53330676293663) (leaf 53188935))) (.fork (.fork (leaf 450892194535) (leaf 4309291)) (.fork (leaf 54532587) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 85221748859011)) (leaf 53332555767885)) (.fork (leaf 647) (leaf 451160662759))) (.fork (.fork (leaf 141304224686273) (leaf 110510650499207)) (.fork (leaf 4276533) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4374849)) (leaf 250)) (.fork (leaf 99509359501333) (leaf 99513654517813))) (.fork (.fork (leaf 69827243728991) (leaf 55777923)) (.fork (leaf 1183547452611514839355532492894) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 461630923525)) (leaf 4555181)) (.fork (leaf 461496689413) (leaf 44025258081))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 112705378295877)) (leaf 463241732871)) (.fork (leaf 46734143692805) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 66524279119897)) (leaf 53942691)) (.fork (leaf 4489725) (leaf 96218744414351))) (.fork (.fork (leaf 134702591025205) (leaf 66526963769417)) (.fork (leaf 68726792233005) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 72018481422339)) (leaf 131407277777123)) (.fork (leaf 64328477483107) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 106115288719541) (leaf 141304358985919)) (.fork (leaf 123710025162959) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66528305913909)) (leaf 53332287332425)) (.fork (leaf 631) (leaf 50467438656))) (.fork (.fork (leaf 130307497500845) (leaf 114909770817679)) (.fork (leaf 54876693) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 67627817787491)) (leaf 45501833335)) (.fork (leaf 21441483431939) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 106115288703129)) (leaf 4456945)) (.fork (leaf 53959077) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4260135)) (leaf 140204578889919)) (.fork (leaf 4325729) (leaf 120406925860891))) (.fork (.fork (leaf 95111044505613) (leaf 452771472107)) (.fork (leaf 4522421) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 56875785)) (leaf 4276521)) (.fork (leaf 57662313) (leaf 4391245))) (.fork (.fork (leaf 62127843418129) (leaf 119311441764553)) (.fork (leaf 871577492225609516479488393248) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1158785629363652716749034913876)) (leaf 4571537)) (.fork (leaf 4325697) (leaf 4211027))) (.fork (.fork (leaf 4424177) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 140204578889967)) (leaf 43432789811215)) (.fork (leaf 44535388905489) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4555257)) (leaf 4301323)) (.fork (leaf 140204713140347) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 18144022454287)) (leaf 30238650343447)) (.fork (leaf 641) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 136901614280873) (leaf 124805778268291)) (.fork (leaf 58186665) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 121510330736797)) (leaf 469282267927)) (.fork (leaf 140204578660475) (leaf 58384657))) (.fork (.fork (leaf 4571523) (leaf 38655893521)) (.fork (leaf 80823433846787) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 1129071441495734758279226654792)) (leaf 69823350956087)) (.fork (leaf 141303956250817) (leaf 53328528793617))) (.fork (.fork (leaf 4276601) (leaf 42414448713)) (.fork (leaf 4440531) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 72019286745091)) (leaf 98416693764227)) (.fork (leaf 4292909) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4424189) (leaf 56515293)) (leaf 53331750412365)) (.fork (leaf 138004481728715) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 35736342732825)) (leaf 123709622509769)) (.fork (leaf 117111747322053) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 17044108140551) (leaf 132507191861423)) (.fork (leaf 86322065793051) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 136904835915945)) (leaf 35737953542169)) (.fork (leaf 141304358985951) (leaf 466194883345))) (.fork (.fork (leaf 435992208065) (leaf 4309293)) (.fork (leaf 4358501) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 120406926254107)) (leaf 129207851311203)) (.fork (leaf 439213826761) (leaf 66528440148023))) (.fork (.fork (leaf 35738356211743) (leaf 4522493)) (.fork (leaf 136905372803303) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 62126769446957)) (leaf 87420906365063)) (.fork (leaf 141304224751841) (leaf 478410187567))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 53975463)) (leaf 67626341195803)) (.fork (leaf 101716972740661) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 58039191)) (leaf 4210959)) (.fork (leaf 1143928535577249675705230868558) (leaf 5014111))) (.fork (.fork (leaf 4391269) (leaf 69825498701855)) (.fork (leaf 434515632827) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4358443)) (leaf 130304007577645)) (.fork (leaf 4530727) (leaf 97318524526737))) (.fork (.fork (leaf 476933612333) (leaf 673482905652448238364382052360)) (.fork (leaf 1059748007188411278803332268172) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 118207768879239)) (leaf 123709890928845)) (.fork (leaf 58384693) (leaf 4243797))) (.fork (.fork (leaf 132503030849709) (leaf 4473289)) (.fork (leaf 4587977) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 767577834835439091427274276902)) (leaf 4309253)) (.fork (leaf 767577834835412069279418597398) (leaf 4227345))) (.fork (.fork (.fork (leaf 53598585) (leaf 7129)) (leaf 455590388467)) (.fork (leaf 16079734143533146123) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 812149115899509319876720754696)) (leaf 445254361817)) (.fork (leaf 4374789) (leaf 12645390409731))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 172)) (.fork (leaf 138004481663099) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 577)) (leaf 136904835801289)) (.fork (leaf 55528894341157) (leaf 4456873))) (.fork (.fork (leaf 56367819) (leaf 121510062301261)) (.fork (leaf 4432411) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 132506252353737)) (leaf 95115071070253)) (.fork (leaf 4456905) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 55614063) (leaf 66524279119913)) (.fork (leaf 29140078370853) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(limitC h true)⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 445120127705)) (leaf 4587989)) (.fork (leaf 124802288099427) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4489723) (leaf 55531042086981)) (leaf 46440415236)) (.fork (leaf 4497955) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4440525)) (leaf 99513654485013)) (.fork (leaf 127007083520135) (leaf 54628696190))) (.fork (.fork (leaf 112706183635021) (leaf 460288582399)) (.fork (leaf 96217938911367) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 68727732084829)) (leaf 110512261111943)) (.fork (leaf 137997233119323) (leaf 734096635537178628))) (.fork (.fork (leaf 4407775) (leaf 136904835915977)) (.fork (leaf 1228113899115955198964373258352) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 57432909)) (leaf 132506789159081)) (.fork (leaf 121509793800269) (leaf 134702322327605))) (.fork (.fork (leaf 4374801) (leaf 58384695)) (.fork (leaf 137997233119347) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 43435608825863)) (leaf 965653078595662189055595044870)) (.fork (leaf 453979579121) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 54499815)) (leaf 74225826193411)) (.fork (leaf 100617059360903) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53332287234073)) (leaf 461765157637)) (.fork (leaf 53008689) (leaf 84122371432583))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 55024167)) (.fork (leaf 792339658304644129070137081888) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 649)) (leaf 123705863954577)) (.fork (leaf 4522423) (leaf 4424081))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 767577834835439091427274276886)) (.fork (leaf 593) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 47380054034)) (leaf 1049843277800734667185996464168)) (.fork (leaf 132503030833297) (leaf 38521659407))) (.fork (.fork (leaf 4440533) (leaf 1005262323854377006304043515926)) (.fork (leaf 645) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53332287299657)) (leaf 58006419)) (.fork (leaf 812149115309177476872504115208) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4260137) (leaf 109410601984131)) (leaf 139104127393965)) (.fork (leaf 48856629288) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 643)) (leaf 111610833232003)) (.fork (leaf 4235779) (leaf 476665144109))) (.fork (.fork (leaf 4538769) (leaf 1064700371882245078263190896686)) (.fork (leaf 4538839) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 58384737)) (leaf 51944013910)) (.fork (leaf 99515801968661) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 128108608430249) (leaf 4342019)) (.fork (leaf 35737953558581) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 112713163448397)) (leaf 4227333)) (.fork (leaf 52212482138) (leaf 124808731320451))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4358465)) (.fork (leaf 129208120270947) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 130306155323469)) (leaf 56171187)) (.fork (leaf 469013799703) (leaf 54483429))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4342031)) (leaf 53582199)) (.fork (leaf 112711552868493) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 443777786579)) (leaf 4399639)) (.fork (leaf 56187573) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 117110136316053)) (.fork (leaf 24740152582149) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4407755)) (leaf 4260161)) (.fork (leaf 106113677861009) (leaf 64328208916533))) (.fork (.fork (leaf 54352341) (leaf 35737416605713)) (.fork (leaf 101716973658265) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 130304812884013)) (leaf 4555235)) (.fork (leaf 4522431) (leaf 54893079))) (.fork (.fork (leaf 53565813) (leaf 106113677893785)) (.fork (leaf 4407731) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 53332287348821)) (leaf 4407783)) (.fork (leaf 70926621024345) (leaf 39192829977))) (.fork (.fork (.fork (leaf 55450203) (leaf 841863304062557166928214392852)) (leaf 732911280207620468745741565960)) (.fork (leaf 4555177) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4465183)) (leaf 56892171)) (.fork (leaf 1005271995260933923337441165334) (leaf 43354087511))) (.fork (.fork (leaf 136905372803241) (leaf 4210983)) (.fork (leaf 99517413531813) (leaf 112705378295821))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 5021876)) (leaf 822024830477183337389646970892)) (.fork (leaf 44) (leaf 4260217))) (.fork (.fork (leaf 123708011454609) (leaf 4522419)) (.fork (leaf 123709622493385) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 89619258433539)) (leaf 671)) (.fork (leaf 4227417) (leaf 432904823479))) (.fork (.fork (leaf 54663675) (leaf 100615582834823)) (.fork (leaf 98) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4358445)) (leaf 53332690001951)) (.fork (leaf 51407077454) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1105924)) (leaf 4456865)) (.fork (leaf 132505178595533) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 88521357615247)) (leaf 66527500640329)) (.fork (leaf 99516339658901) (leaf 4555189))) (.fork (.fork (leaf 55530505183301) (leaf 48185458718)) (.fork (leaf 4309265) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 457335431929)) (leaf 439079592649)) (.fork (leaf 132506789404841) (leaf 4243813))) (.fork (.fork (leaf 57285435) (leaf 55433817)) (.fork (leaf 4473315) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 29139004465157)) (leaf 4391251)) (.fork (leaf 88521223381137) (leaf 123708011454621))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 693292364427729395758477246472)) (.fork (leaf 457066963705) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4292891)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4227457) (leaf 55990941))) (.fork (.fork (.fork (leaf 4563499) (leaf 103916265447477)) (leaf 89620063739907)) (.fork (leaf 56908557) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4555261)) (leaf 53332287299617)) (.fork (leaf 124805644050563) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 55531042021381) (leaf 139103053717709)) (.fork (leaf 66526426767385) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 1247920940039705221737177874552)) (leaf 1158785629363639204299945443412)) (.fork (leaf 140203907735727) (leaf 136904298930389))) (.fork (.fork (leaf 118211661586583) (leaf 96218610196615)) (.fork (leaf 455456154355) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 110512261243017)) (leaf 112713566560333)) (.fork (leaf 1158785629363652716749034520660) (leaf 4473299))) (.fork (.fork (leaf 4325683) (leaf 46732801155093)) (.fork (leaf 464718308107) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 53221707)) (leaf 70926620958785)) (.fork (leaf 53205321) (leaf 133))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 70926889590881)) (leaf 31339772813337)) (.fork (leaf 136901614297269) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4366867)) (leaf 931005867666333555936184696888)) (.fork (leaf 141304358969569) (leaf 141304224751857))) (.fork (.fork (leaf 122) (leaf 18144022437911)) (.fork (leaf 940910596906454227163330347068) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4563499)) (leaf 4407743)) (.fork (leaf 827006209980988204657079271438) (leaf 437737251523))) (.fork (.fork (leaf 106115691307167) (leaf 1064700371882249584611865968782)) (.fork (leaf 48933703852101) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 836910939368709853920291733522)) (leaf 4325755)) (.fork (leaf 464449839883) (leaf 59930430972003))) (.fork (.fork (leaf 31339772813353) (leaf 4424141)) (.fork (leaf 123705863938193) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 127005338443943)) (leaf 693292364427837485998026178568)) (.fork (leaf 113811198697607) (leaf 57826173))) (.fork (.fork (.fork (leaf 4325757) (leaf 4456849)) (leaf 4522465)) (.fork (leaf 58384761) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 57629541)) (leaf 52231030431771)) (.fork (leaf 53823291506) (leaf 55810695))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 681)) (.fork (leaf 4407759) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 117110136348821)) (leaf 53330676293649)) (.fork (leaf 1049843277800734667185862017064) (leaf 4505999))) (.fork (.fork (leaf 53926305) (leaf 43488321625)) (.fork (leaf 106114751783085) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 99517815234611)) (leaf 136901614280857)) (.fork (leaf 1228113899115946189564484649072) (leaf 123709890863261))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1158778375661147563935220793428)) (.fork (leaf 1247920940039705215139034103928) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 42334217674757)) (leaf 35736342749201)) (.fork (leaf 4571573) (leaf 4571545))) (.fork (.fork (.fork (leaf 42817151055) (leaf 931005867666333557036501762104)) (leaf 4473301)) (.fork (leaf 53332287348809) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4473303)) (leaf 140200686117039)) (.fork (leaf 112707257344069) (leaf 4334095))) (.fork (.fork (leaf 4374827) (leaf 1247920940039705221737177612408)) (.fork (leaf 732911281978543928618877485064) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 139104664461493)) (leaf 136904298930377)) (.fork (leaf 4571529) (leaf 139105066262651))) (.fork (.fork (leaf 4325659) (leaf 435857973953)) (.fork (leaf 138003407855771) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 54843921)) (leaf 841863303177095435342177665044)) (.fork (leaf 136904298930329) (leaf 4505987))) (.fork (.fork (leaf 53017886822) (leaf 43432789794823)) (.fork (leaf 4505993) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 673482905652448238364382052364)) (leaf 846815667870933741150711365654)) (.fork (leaf 673482905652448238364382035976) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 58384681) (leaf 56924943)) (leaf 14844816416771)) (.fork (leaf 55073325) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4456841)) (leaf 134705544077493)) (.fork (leaf 135804653084887) (leaf 141304358985967))) (.fork (.fork (leaf 40132468775) (leaf 141304358969537)) (.fork (leaf 139100905971885) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 97318390292525)) (leaf 454248047345)) (.fork (leaf 127008828317795) (leaf 463107498759))) (.fork (.fork (leaf 70925010280529) (leaf 4325657)) (.fork (leaf 437603017411) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4292941)) (leaf 70926889394241)) (.fork (leaf 110511187435657) (leaf 116008879808643))) (.fork (.fork (leaf 120407060602907) (leaf 4374825)) (.fork (leaf 4210987) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 469148033815)) (leaf 69823350956063)) (.fork (leaf 1064685864255900868649226977326) (leaf 4522487))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 871577492225609516479219892256)) (leaf 470758843163)) (.fork (leaf 473577759523) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 140204310323383)) (leaf 85214231765019)) (.fork (leaf 45636067449) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 14844413698051)) (.fork (leaf 615) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 46734412161093)) (leaf 114912724066449)) (.fork (leaf 575) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 812149115899509319876720771140)) (.fork (leaf 665) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 70927023824991)) (leaf 452368769771)) (.fork (leaf 4358441) (leaf 58384719))) (.fork (.fork (leaf 88521357598865) (leaf 136903761928345)) (.fork (leaf 99509627953173) (leaf 118209782145159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 70927023808609)) (leaf 1084509830362490931464203714614)) (.fork (leaf 100617059377319) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4473257)) (leaf 72018749874179)) (.fork (leaf 95111849844781) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4506057)) (leaf 1109271653573455062324326301760)) (.fork (leaf 31339638497305) (leaf 29140078338053))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 475322802985)) (.fork (leaf 141304358985975) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4505991)) (leaf 39035280089091)) (.fork (leaf 4522451) (leaf 95119232573485))) (.fork (.fork (leaf 52228882915343) (leaf 4538755)) (.fork (leaf 1129071441495703231432567619656) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 132507057823917)) (leaf 54122937)) (.fork (leaf 76425118900227) (leaf 112706183602245))) (.fork (.fork (leaf 58384665) (leaf 110512261177481)) (.fork (leaf 124808194449539) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c9e15f8ac6964b1cac5634b2388862b1a590c111158d2c7e28b8ac6963b075c5634b1b86d62b1a58ccac50c7a2b1a58bcac506462b1a58ac78b158d2c4e56384b315892c46563885515892c3e563826115892c3656386cd15892c2e56283df158d2c2656380bd15892c1e56388b915892c1656382cd15892c0e56388f715892c06563825304f52bfe56386bf04f526464c88ac695fb2b1c1358ac495f70fa45634af9918e2b1a57bc5e7158d2bd616c8ac695e7185c0db4af18b9a128427a86a1045a1f1c09c87790fe20f1c03a4acb9596044a577c72505092ae655c8ab5122600dc28482a9056e09040b18623157d2bae56884ad0f0222c428d88e915852bb653887dd0bca12ec571851f07b22bb455a8913157229b4120816315be188c1758abf07ce0adc19385090822097408c8aea95db0aa41b089b3056d2bae23e81ce95c71ef45368ae295d3093435d8a5f14c61f0a573ca6f15cb1ef4571c81f039d2b7e55a8913139e272c12081630c462af2570c97315c225c450e8a2115be161a570ca1f11952b7e56d8635042e22c428d88e895bb155428f83d913660d8415b4adb91022b6c4a089430ff2116403d840c95b72acc3db80e70df601ec3fc894708b12b665688ad9095a22c428d8781158623a410b807b1442116256ccad10f0225bc56bca1d0b0d2b462ea81db15ab1d4c10b888115a62b544a1894715a12b5656a828b0d1a1d4c1788217119601ec4f9845895ab039c20687b7156625043fc89eb13da116446585a905e21a32569c94512922b464838ab30ff22b3e37d87b6959b0aa41b083d895970f4418e80f90d4a242c29c80cb10c203743d64ac987461162562c87b15892b1e2d28ac58d460ec2561cac312da287c4654ac3943a161a560c3c1138e1aca55fc9c9139a2af61e08a950d652aee15b89c90fba2a5c1e04ab991462ade41c8ab592260c32559c6170a652ac624e84cc955f20f42664aad8ada1332555c24309992aa635784cc954f0efc2664aa580721332551c5f509992a8610084cc953f13341c98196953b133413e8196953713343728196953313343d28196952f13342688196952b133419e8196952714ac2c94a9183da164a547c3810b252a3602b8592951723fc2c94a898dc218342664a878dc20c0c2664a858dc21d842664a838dc212242664a8183a21b8253fc0410dc129f647086e094f717e43704a798e9e1b8253bc46d0dc129d632486e094e71b8426183fa94e31b840c483fa94df1b842c483fa94db1b8413783fa94d71b841f583fa94d313340d880d294cf13341a780d294cb133400e80d294c71b84375833894c31b841ff833894bf1b8406c833894bb1b843d5833894b722542c94a598596164a52bc7350b25295608d859294a71fb42c94a518a42164a527c1e30b252936331859294970ddc2c94a49809e164a523c3630b2529162c988db04f5290e2c982e504f529062c9846304f528fe2c9813104f528f62c9867f04f528ee2c9886f04f528e619c80a30dc128de19c88a10dc128d619c85bd0dc128ce19c82a70dc128c603f80d2945f221c0694a2d8c82034a515c32501a528a63c980d2944f034c46187a0944b034c16a87a09447034c0f787a09443034c1c187a0943f034c02c87a0943b034c48087a09437034c37783389433034c2018338942f034c06d8338942b18cc2c94a138636164a508c77f0b25283e19c84ab01a5283619c817501a5282e19c884d01a528260728338940f1ed419c4a05803e0ce2501c92b0671280631f833893ff1e3419c49fd8672048400049fb86721fcc00049f98672149c00049f7867207a400049f5867219a400049f386720df400049f18672014c00049ef867223ec00049ed8672182c00049eb86720bfc00049e9886a065a4f3c511032d27960e6819693c700ec0cb49e191be065a4efc2e9032d2776439819693b70a040cb49d98dd2065a4ebc197127213324eac1970c9e13324e9c331032d27460cb88650999273e0cb8273099927360cb83f30999272e0cb88d5099927260cb82e10999271e0cb8749099927160cb875507f5270e0cb847907f527060cb881d07f526fe1d6827a937b023413d49bb8b0a0fea4dcc26d07f526de36b83fa936b0fec29886e093670fec11986e09363065c08e87a0935f065c3f787a0935b065c29187a09357065c0f287a09353208c13d49a78ab609ea4d2c69904f5268e1d4827a934309ec0398592933f09ec4388592933b165413d499b84f6134c2c9499984f606742c9499784f60cfc2c9499584f600242c9499384f603342c9499187a609ea4c7c4b70f4126360bf87a0931721643d049898b021e824c3c2650f41261636887a093070f843d0498181821e824bfc8bd0f4125f63d0869d01a525ee3d0808b01a525e63d0889101a525de2d887a092eb1e8438380d292e71e8407880d292e31e8427880d292df1e841aa80d292db1e8401280d292d71e8424f80d292d31e8422a800092cf1e84091800092cb1e843fb800092c71e84297800092c3203c13d495f841a09ea4aec39b04f5256e00080770f412566000859f0f41255e23f800092ab087400049538d2600024a8c0010fa60ce24a7c0010a160ce24a6c1c70001252e000874b0671252600088030671251e000853f0671251600083910671250e000807106712506000886d0671) (q (ReplayFast.packedGroup 6 0x326415b4cb394de104455d81ce99632e7449d4caf896a0682656c46f0dd932465248b490b0613cc648804a99572b8c25d4ca9975e1a9a653c5610e12081a62fcc5f0fb9312625c8a4f189132963d686f10989328e05483c1156a16fa624c7db0d6a312402a4ca197ba175a64fc2b300a932762878333016d326e57384ba9933249454d8c9788561acc64ac7710779324e24c824105520d8415b4c7f977a155420883270bca0f9c25d82eb0f7a31fc3484c77973a31da612c4df1849308e0c68c2295732ae40104aeb84722baa62acc5504d12aee55d847c99232fc413b4abd89322af263ccc790fa130e645b8925056d2fde0e98547080a0cbc36d8743071a124c5fb8c3905421a1428d8513050a2fa45688bc89903320447e4c8f850a3236289868499172db45498b790fae2fcc1568c898666143a643c763190b112400149e1974e18ac4f081be99070d8462f4c8187c630644344c7f95322a7c1e082b70fba15a4330842b124a22da63ec8bb03962fca63dc779078d31e635987710d5531de4e089c3000931d65a28ac5011e0b9c4718c73973630ba5fbcbf715d531c619985e298c7273454c8a9d153e0f043598c630fb92afe24c83bd0ad21dc455f4c6f88562af61de85690ee22af2636c8f30436073a635cb950cd931a6199888e977b2ef415b4c67854218d2618cc31056d2fe6245841a9887189c6214bff95d62ffc56a8bf90db1319613188be98c72ee428f856907b210ac31b4c618cc21a4262fc3d90a3d2fd65fa886098bb2db43eb4bf995922fe41954ac996922b2262dc3530531316609480691065315e462890298ab24bc55cc291028e2aee55d8ab904b9314e22386d8987f02bc3bc8c3f0f8d314631386b6989f0f4418e82a1186f30dc2b24c4d8c4e0e14625c561083531260258c47982a178a622cae50f2a00fa621c24900e92ade1b08ab70151310642b8732987f1584416841b0272189c5638249050601d261ec4b50c1d2b1e46e8ac70bed30ee36d8742987322c42568425106630de03487ad02521bc426283ec986b0fb4094806898670d4c0a44c3195322a7c1e08acd8fba2ad4566851e97ef2fdc11c4c2f9436298c533819e985b05241a981dc98572184614c6a5019614e44854abb83c2046455d83d8984f07245234c258b16308e46781fb0c360ed45754c21920e1fe260fcbb7084a1a9448585390196218406e868503a6144c2a384050de20cbc26286db07da1d0c094838d00d2056c2b2889b054200d431a83d11162044c28d8ac3102e2b4c46588e9042e2fa41424c1d827201d441683c718371f1c3bc4c19896a066260bc71d05a5305619987e89827112408a4beb94262faa608cbe10a39303e5a48192981b1a1c0938104981708c4604c7ad034a1bc43cd4c03980625043fc840d15b21094352890b0a72032c43080dd0f59301e4ea8396980b132c500827692ff05544bf822e98072acc3db80e715b21094352890b0a72032c43080dd0f59300656888ca97ff22c4256842517fb1a943d6890b01ba14e443080ca97f727ac22c4bf984722fde4858539019621845fac0dd0f592f9e38782150ace284c5a583150be22f9c0c94bcf979e24fa5f9cb9d05061fc45a2813497cf0cec5f3818a97e32f8c3f44bef975a20842c188f095932d943cf4ad392962b245694ac38c020dbc28d88b10c6a2b0a5f6c5670f3d2fae2f8818a97d327c44fb8ada97cf215c0d54be5973203ec4788583040d2f8e199893e97c31c744594bdf8c962f761a983b697b712d426e4bd98be21cc25ebc2d317ab1c740e54bd383961c742644bd18bc62f3e1998014979b24fc5e5c33312612f264fd89f71196252c569845907462b0c40b86350c022f1e458851a95a323a410b4aeb89fe2bac3e5817715a12bae5758185042e2f164f789f515b52aee3ee8a9715362aec5dc86b3138e27345e14abb8c6e10ac120856905520d8455d4bc387820adc55a8bc185520d825dfcbb90d652ef612082a906c20f641ba851f116e1f744928a97177710ac2b483c09773244c3114ab5956a058a55bcab701492ede3c08ad095ab1f9c56a4bb58c2e20c25d9c09711312ec62db829e975f1c3420e4bad81ee1f225d5c4fb03812ea61af8030974f24843164ba586321df25d1c4a902e12e864258576973f093435d4b9d879602d25cdc8ab0ba12e6615e8728972f11040874b9586d201125c9c8e50bf92e461768750971f11c409e4b8d902215225c5c2110d112e261cf8078970f03843d84b8589c206ba5c1c34b00312e06494863a96ff0c843c44b7d90a615f25bdc25f0d952b162578ac496f305e45624b77909e2b125bac57915892dce12c8ac496e31b145624b6f8c2e1a0a5b6cac5075e164a5b5cac50126164a52dca5b15892da627b8ac496cf06f45624b6586b62b125b1c02d15892d8648e8ac496bf18a45624b5d862e2b125adc77b15892d662528ac496af05b45624b5585122b12563cac50de62b1a5a9cac5035a2b1a5a8cac506922b1a5a7cac5124e2b1a5a6cac50c722b1a5a5cac50d52164a5a4cac50776164a5a3c87715892d162cd8ac496870a1c5624b418c2e1f9259fc6170a312cf630b845106712cee32d8ac696730dc45634b3780922b1a59ac8ed158d2cce3018ac696630bd45634b2f958e00cc13d4b2d958e18bc13d4b2b915a2b1a594c5d3158d) (ReplayFast.packedGroup 6 0x28745f4821713f627dc3d686f1098a0fb4094818500d2313c60f85650226161c1508cff179223a42238bb917662f925dcccbd08562ee42b483c1165a347c4df8d229a3f32f42158bb90ad20f045318a5d137e347c4ee83dd0272348456380a917420dec59284970e4601d2692c6b30f5a1bc426283ed025206140348c4f183e15940898587054233fc5e488e9088e34944fe8cef101a1bb45d98be49a4b349459188b50db1349620f8b2d170619d256cc9f119f62b644fe842503092f965d68b83116a0f5c36c85e9134e257c66f898b149e20bc5478be49a472e8c0718c07167204e268dca2d1a3532fe65f83bc9a3b0a344d3838b131e347268dcd1b13fa33bc34280430b9a128427a80910c22288c56e82eb05ae29c43ee8ab5055233343ca803f0976231448186a10f8e1de405781d3101a151c116885d197a16fc2158aa10a820b441b28be9042e27ec4fb8d2313fa33bc0e9880d0a8e32f421583bd143a2fa410b89fb13ee2ee43b8856903fe21ac1e085dd09de245c3d686ed01521bc469084c507da2e0c05c85db025206140348c4f183e15940898587054233fc5e485e911d220d422386d901da2bdc0df89890b8d348e35989c7107e0c441e087ad01521bb42b486f11a421264262844d10d60fb45c180b90bb604a40c28069189e159408982a119fe2f242f488e9106a111c4f080ed0db1346e4fe8cef0d0a010c2e684a109ea02443088a2315ba0bac16b8a710fba2ad41548ccd0f2a00fc25d88c512061a843e38779015e08b442e8cbd08562a842a082d106ca175c68d8d2313fa074c2a38cbd085628745f489fb13ee271c1e087ad0ad212644358185189e307c089858719fe168c68e85e914222f62691c6b31772347c2b489bf07812f665308a5d17b134865318a5d02722d1c5ba84669a3f0ef45318a5d17721dc42b4865507822cbc6038b19167204e45a384669a3b1bf441a802e9a3727f467786850086173425084f5012218445118add05d60b5c53887dd156a0aa46668795007e12ec46289030d421f1c3bc80af045a217465e842b154215041688365143a298c52e89fb13ee17743ab844d078204e42b48ac709322ee45d0886b0d661eb40c28c1f0b0e168c5c1891e95bb28744fe89cb078233bc34280430b9a128427a80910c22273c3d686b315ba2ee442e8569085632f256eca231442287c39e82d712060bac3508971030a1f1c2c38779015e307a66bc41119ae2b743ee4d198b3a0cba67bc9d1139e272c67b4c539712204a561cbb30d352ffe5058a0d0aad343e4da8aff161a343a5fbc9f1050a144c3428b8113de06145fb8bff102a0caa67ec0f919fa0c741e881131586205c4f789f513f22b6c56988cb042e23a42ed8c5299fb061421284ad11622b542ed86d895cb27f41428ae5021a272c4e786b719fa33e45734cfd99fa189a68bca35146606ec5b384ca984703746114c2f97361e9c6174d1594262a3c52c85f103160bdc689cc4103553446474854e9a1f1e6458581a315e6126c1494d0d914a1a044ce4d0b8a7a1172684cb890a9530ae39e890295c32b843d68c2b01f1341e35087c6956f2adc15b4c1b815e1a8460d4cf38bca0e142b0841b0c4e1adc54e894f050a04340c2854718061a1428980af0ef21f1c3508903118a0bac5708cf30f5934165cb8a5f14c20a8a681c4371616171a5ecca8f17b134064b78ad701f21a9448585390196218406e87ac99ff011c23a814315a60dbc4654ae38aaa104419380c703e2054c14d802b0aea1f8439286b7050a189c5718cfd883612ec2b085e5070933ee073840d0f6e1fe44a08ab299f326cc67bcbbd19272b345df4ae593fa29bc6598285064e043435b8627083615841c285e507ce12ec1758a9f15c92afe55f8c9299eb144c1054abd936a2e1c57f890d025622943df864715e62c4c3cc4adf885626ac4d789cb139e2b7c55e85bf04f202a459a819a99e71bc415084c5186b30d42b24c83972623f4501852895af22c431a8ad6999b33346418ae29783274456f8bc1056d33c60e9854699df27c4601818499db01b4586876895832a7454c8ab584822ad45dc8ac0985703746154ceb984a1eb2674c2670d29339e51b8a3513de288450e8695043e18645bd849099cb0fdc5a9886699bf2e345968cde99c71c7c2cb810699c32eb45478267111a23c266fc7b9164614d266ecb81020d336e40686ec99b309042df4cd788222aec53581ce99ab297452f81ea99a70b4449a8a7499a3056c44d4c4d86661e72577c2eb18aa07c40a9829b005615d43f08aef0d6e2bb46264acd952a2a6c1e08acd056d31ae4a18c6a999f0e1c34782dc982b30543ce4ccd93660ada665cb8d14b6123c0438267097e23c4664cc1300192ede2128bb70b0d30366068b54998f1fc45a283350ca6000c19d82d11176098c42b80d503961d8c0618ac7011e07ac5cd8167185d30c6013859911f9326664c89c71779327e0b58c9e953f2a7c3ee851f18620f6262cc3ed18b20caa662c353016130c654e8c31138e272435982b71772318e1b08241055130c66318c3099872ce449d4cbf893232fa60bcc171165330621583bd197f15a43b88ac0997b29c43ee8a6d036a26cc15b8925039e22dc65dc661043532e635080f2996f0aac00589d2996b1ef425d4c9180d6324264ccc9307b20dd428f88b70fba))) (q (ReplayFast.packedGroup 6 0xbac01f8ab907cd333617584111999315e62b82ea92a3254416b82ea95df2bbc116813897f304e466b8bf895832b042d9820699d7081c65c8cea93d70a1403a89eb108e0432612c2850dda33d46124c51850a31440864e558b0e03e431a4e53806a161a728c3c1015215a438c4c7998f20f0264ac0a90d66325438c4cd999b202a262acc550a5a11aa727c66f08d531ee03a8c7b191932ee3ee8cbb039d318663087dc9c9b1f7402680809c97207c0e74abb9576073a724c03f0822190a601c03f0f7a1e52656cc0319592676347854313392bce347841315e5391e3478744962b14f41a68b149c8b14f40758af29c8714f40fe4e418a7a027a71fc53d048929d609384db14e9291e093842d148d38f6093893c9c7711240d48a749c7311240808a46929f112443f894e967b11243678b3c9c6f112401e4e3588920be2719c4490ced38c622483ce9c5f11241ea4e2d86660ae40854e2b86660d1c53a4e29866602fc59e4e2786661b9a4bbc0c90ebe25da712c0c905262bca711c0c91199388606485ee9c3f03240f949d3912e1ea44e94e1d912e201c4ce4c07912e11a46034e1b912e17aa70cc89705bd2d5626c820f16a9385e26c871b148d385626c817d1679384e26c88c89c23136438b4e0f89b2093a706c4d91091382e26c88f495430d4c2a08aa09c130d4c21d810a9c0f0d4c37c894e9c0b0d4c0b94e0386a60352700c35310b537fe1a984569bfb0d4c1e24dfb86a624226fcc5c5045225da6fbc5c50fe937d62e284a29be7171436e4df18b8a16ea6f7c5450682274a6f6c54500362c526f5c545040a301a6f4c5450f7e2bca6f3c5450dc5379636c82510585378e36c83d1088d2b5636c88b115a9344646585e906de050a67dc8cb0bd2344467d4de18e3a20145504ddf8e3a004c53a4ddd8e3a21e45aa4ddb8e3a14345234dd98e3a178459e4dd78e3a0ff26eac71d0301374e3a68c069ba304dc6034dcf8caa301a6e6c0d713a5372e26b89d29b930b8c58a4dc7840626726e2c3951339370e230899c9a5f20046974dc1904e25da6dfc14f12ed36f624289769b771c045794db989d62bca6dbc06f15e536d60998aa09b6711945504db18156042a6d7c7af14e936b62d08b549b570e745aa4da98faa291a6d3c57f167936963c388b69b4723cc3484da1836a21726cfc779015d367607c831c9b370f440894aeb92162baa567c475159d366640b8acf87462b3a606cb9d181a04d255ecd0f157932465c38c9097932e1c5e44c31972630c2671cb8119c525fe5be897e99872e746614d97973e10ba6cacb9d0009364e5d688f09b232eb432f4d8f975a18126c6cbad06e5362e5d380649b132e5c1514d87972e109a6c2cb970f99360e5c088a89b032e841104d7f9742052a6becb7d0ec935ee5c485149af32e0438f4d779762125a6bacb9d08cd35ce5ce81349ae32e741734d6f9702023a6b6cb9f01dd35ae5c9837e9ad32e4c47e4d67972607aa6b2cb9300a9358e5c98528929f253c2054d619762243a6afca39017535765c482129ab72e2409f4d599762163a6abcbb1019d35565c187849aa72e9c48f4d519702041a6a7cb81056135365d381be9a972e9c27c4d49974e0d726a3cb9d033535165d883089a872ec430e4d419726224a69fcb93045534f65d3862a9a772e9c0174d3996fa08ba69bcb930abd34d65c9869e9a6726d43cc4d3196fa20ba697c97b0f1d34b65be848c9a572df42b14d29972e095a693cb930cd534865d6804a93bb2df40c54c1f965a307a597ca65174a1af256fcb9d15bd33565c98cd495932e1c5644ac7973a2b1a672cbb119c92bce57f8af2980f2cbc6034ced976233b2681cb811a05348e5ce87a31626133a63fc9b318fd32f665e83889a3f2e4c1dc818711252f965ce89ab135e0cb457d84ce97732eb417b4bc993222c9c4864cff827220b43e34c1f971a018c11a853495af2b4c28d89fd15ae0a840c24c4f97121c9a573cb89087d2fb65a48b87042a2fb25e5cbcb0f3932ce65983270bca0f9c25d82eb153e2b9a692c3330d712fee11182971a35308623587c70cde1a824a3c0e901da041a67dc5a90516103467d89471286308267dcbfb19f5334636d8743071a33424f5c02b05362b060a98cd783e2315662a80c7064e335c1548ac1082227ac2aa4c25984a1eb2666c32707cd25463088ad181222bbe27a8ceb89421734646cc8d073233aa571c13b1807300c5718cf715dd27ae67b82ea98072a7c5714c8d80861a141b38c8c95672acc342851313f60a12559cab313da300a559c9f9030932366778284957f18dc55f842a93ef27dc6468ab293ef27dc1424ab3956627ac6014ab393ea0612567cacf1565340655a8d010a352ad655a8ad112a2250c65f4ab5929632f44654cbf920e2b6a677c9fd19dd32f665e8cbf01a620a419c4cbf997e1e843ba80d2997f00044208338997b32f465f80010ae20ce265fc7a10626034a65ec0d302a20ce256ecbb104e92b4e5f4821713f627dc30088e9102e2b4c4654d1b9a361b1c68d89fd19de1a1402185cd094213d4048861114462b7417582d710ba32f42158cbf0caa0cdc46c867d14e21f7455a82a9199a12ec46289030d421f1c3bc80af03a620342a383c701e608b42df8aa10a820b440ee8365143a2fa410b89fb13ee1bb469289fd19de074c40686ed0a8e) (q (ReplayFast.packedGroup 6 0x341c5118aed070a312c5d084ed10761f046218e4f156e04b471880890ca22d545b88d1b0f9e16bc1ac8ce496ab2d8c6b687cf1a3615641ac8d569c6331947188a5f14ba27c45a0ccd51ac60b045a04cf194462bb41c28c4b143a2b4c4fe8cab1e8e26cc6788f45197630e45118aed070a312c50e8ba119de27f45318a5d158e2d5461b8ecb1b3e24540428d071d9238f47274b55974229745318ac70fb2288c56989fd18ae341c6cf81d30a8e329461a8cf51bc6222c63d8e2f14c22974547812d0e6133c652180ed1d96378c62b8cf51a0e30d46cf8cf11949290e576838519de2bbc67f8edb9db6315a71ecb7518b70d9462d81051c7a32242198b6b13f62d8c6b682a50f9e346c2ac8e8b14862d526b6cb631ada2b7455585591a353d1e7a28a6d1c96300a7a2ccef185625446838eda9e87298c52e8b791ae93d0657a8ea1898236da6adcb23170a08fc60481c3097a356c5828d4e96ab2d545818ea09e7f1ee45918af71aa132ee6d08a6d14e232ea79ecd831e7738fc3a04f39847e29a26b6ca6314be35b279bc4e30ece362a79acec312e625c47578a1d1ca53cce4d98acd0aa93cc667b85549e5f04bc2e48e93161a39f2796c90700c232f470a4f2b8bba13bc6e74f29891e398a59eca21143e2cf2757cde31d5d3c9e41b8a689e4b32b46524f239aae30545dc4f21949e160c6904f1f8b06364a78ec215102a378c67d4f1b98f6341c5118c569e33312c6214d8192ba24b44bf4d95996236546c083f505f637cc72c4d81996236541fa8d809e2f138c3fe82831ace2b1c3908c72983b28745db4c8d991a00442608c1c95e32bc46464f0d9e1a2b2278acc3918c13c4e6838ceb021231ea774cb391dd13c462d18d489e1f2c8c6a84f0d9c0e0cd2785cb211cd13c2674f807d1a193c1e51a89ef115e194c72e8a6905822cfa782cd171e072f8c6d44f01937e32da75ccbc7081e3ae277fcb6718093bf64a28949120e395a4a8ca2312a13bee46c89bf0bba11dc6e78b0d1cdd3be65fa8aea9def2cec7494ef592c22bec6db4cb38bca32cc67b8c9a9de728e451a80fd15cd330624c8cc09de32eec4e68bbe9ddf3b747718eed19ee315a776ca6f1dd72aec7244ee99b2a330c1fa8e589dcf3674772cbf518513af64f78ab51d7a25144a48e569dc7300c5378e4a9dc329cc5668c5f00462ada76fcda114de29cc65d4edd93de30ac4a88d0715c23b6e6cf8c369db3236424c8e23177633640118b311ba53b5e5378a731b423acc65d4ed395ca28747654da39d6627444e789cb1b46318466b8a97153631e2759ceb313a230e276acec312e625c476a8ed31d793b564b88ece9da7378c50e8e529da326ac4d68d4d0cb2352a767cad5143a319a75dc97312e23aec50e8ebd176d30de0e98c8f0a8e30dc75a4ecd95a63af46ef4ec59d8a2f0a765cec312e2394c56a8de318ce2b4c75fcc3518a23afa764c9cf13963b1e66c8ca31d8b2a545df4ebd93f23af24f9ccad194a30d44b88bc71d7630a45fa8cdb15ca27b650e8c6699f733ec4f685e90c02050a4f6c9ed13e62b6a761cd190e22334461a8ec195ca3afe2a38ca49d7b30045e24ebb978e25c475cca1d1ca93ade5af8e5c9d6b25c456b4bb592ea25cc65e867303ee2ed2759c9cf139612646374eb19d6225c450e8c669d6325cc5e38eaf9442287c6008cbe98eb1c444b88e531b3625cc67d8d11178e2f146334b9d973a2e0463a4cc797262e746634c8197262d246404acf80c211643fc88cb0bd209443978657159d34765c68ba71a3931265d68b9318912ed648380611769333e2a88b7d134e337c667876497cf2df45c38be69b33018422c87f911960dbc6cc4ead80c211643fc85e9008e2b3a665cbad149e332a64fc4731726327a5f7ca8d149e2fba699cb010d1e003c6994eab93261a3c2c688d09d532c0c29e86650c0d31764ea8127114e3172753c9930192063c4684ea59602225c1a18d329d47264c44b886311a1357e26c88511abd3a861a983db1abd3a7e4c985c507de234274ecb010a8a191c6994e9b960615141bc86069d33275438e843118b93a5e38e86c91abd3a5658081a31a653a4e58081951a653a4658181e70c0d3a3e4c9827111a13a364ea810318b93a2e4ea82ad18b93a264ea80a718b93a1e4ea85c318b93a162bd8d5e99c31d1c5278ce0991727542d38c8a9d07285c5bf82ba9d03285c5bf85ca9cff2ebc0af4e7d93222e1c1c74e7b93222e1c33c4e7993222e1c4864e7792b22dec1e44e7593562e8c2584e7397160262738cb2d171a19d2737cb2d171a018a736cb2d171a0e2a735c991170e2432734c991170e14ea733cb2d171a07e2732cb2d171a14d2533cb850a012e6e5cd8a6709a9398e5c68a5b097d39865c581f494cb2e9453283cc9cbf2dec50584909cbb2d245c3879e981f2e1c6074c05970e2d246024e5b970e2d2413b4a69970e2d242654beb94b22df45f54b9594c22e5453486d29cb32e6c4b488d69caf018422c87f90c02366268bcb8714aa345a5b7cb8f14ba2dba635c9b118d52b8e3d681a515c616743264c238f5a308c0d24d198f5a2b8c68c4c3b865630ec1c6849295d70cac57580cb0a71319e0c28c670b0d2ede5db818499a333440c24cf5830a0a8418e4cb9830a10942564c6398c60ada66bc2b7063e0b22568c2eb08d62b44462805a9573) (ReplayFast.packedGroup 6 0x27f45aa8f55195626cc62b8d071b3e074c2a38cdb1c1e2fa46348d9a96ab33c45118aed070a28b450e8ba119de298c52e8d5501fe141c5ea8ac716aa32ac5368f4901da222c61f81d315553d264fe8a2315da0e146258ba115a6378c67a8c35194a151c0e98d9f1e923d327b6cc651ac53dc66cf8c4b1742298c52e8c7119122b1c67f84ed0f82310c7b88ab69efb288c67b8ca50a8e074c6cf8d0718ae29b47ac8f6111b227f468c8cd1143a2b4c7378b231bc63d6c7294f7b974233bc5698ad913fa29c475a8cf515ae378c7bd8eb515da0e146258ba119de29c4076888b010a3df47ba8f1b188632ac0e98c5f19b62afc5918f5911b221ac67c8e709efb3d1465d8cef15b2298c52e8f7d15b230a46778a7118be18dc55f88d91eda29c462f8abf025e2bb41c28c4b15b2297c5318a5d1b3e310c6838cff18ae2b1c3ec8c6519aa11142ff8d6317522f2462c8f5b1e49335622f8cd49edb074c2a38cdb1646337c60f8e6f1eb6070c5d984ef14863c6c5268c091d8e117c5478b5d1ed93df665589b318ae290c78d8c391a0e2b1c6cf87d903a631942a38cdb194a2c8c7b78f7317522f242798c589ef73d1c5368c5f18ae2afc683812f1b3e074c2a38cdb194a3ddc78d845f1ef202dc6388f73175213cc62c89a317913dde5d08a6314ba1c0c5218ac70fb238bc5ec4f7594e2298452e8f751956317c4d98ab706b23dcc1698be108be3dda7baceb519de2b6452f8a6314ba315c5218d07158e367c3ec81d318ca151c66d8ca51346316422f8f749ef3298452e8f77951e1cc27bac5ff1acd3dce52f8a5d1ad611146b14f7194be29742ff87c51ad53dbe0978d0b18de1d047374f6d96ea0d647914f6b92be25fa7b2ca7118be2afc33e8d9f14be298452e89991a5a2a3c5bd843d194e160c1838d8719421cc27b4c96f12be269c5968f6912de25b44af89a7165a262c4c681d51cda07dc09282dd1c362bfc74f899d0b6a3d927b4cd310c2619c44828e1f1c36025468ece6f1a3a2c247b3c8851e113d964428d3a9ec7269c61a8f610cfa34e27b0cf4519763acc5a04c6f893213bc1888c6e9ebf29c462f8abf0cfa269c69c4f5d97862adc34b8b7103763a642648d5699f33d64655841f131e34ec2ee8cf89eb73d64655886b11b239b420f898f1a76177467c4f59995613bc1888cf89eaf27f44918d1919a12d065118a71157e317c6528cab0a8e306e62b8c1b03a53b0e7a28cbb15a625c476189f31d66394c33e8d9b17d2269c4af8d389c1f383c608c9fd143a2b4c5e38c67194a30d2707c9a71e8a32ec61c8ad313fa329461a8cf51bc62c8c707867d0ce2386c60f8c97182e30446704e0f92be25fa7aaca2315da0e146258a1d17422b4c4fe8a7114c629744f88c5f1a322afc668867d11b2248c7a781d31b3e341c7aa8f4f03a6367c5388c5f157e288c57683851742298c52e8e81186a3c9462d870319fe2b1c3ec8e2f182d3d566f18de519ea394c5f48c351e4a269c7aa8e2f182d3d563ec8537158e33fc7aa8c43082a05947278747182e3d4c12a8b1716362c8460c8e0f15c630ec59f8a55047e39727aaca5f14ba27c43fe8f5504aa02dc7078c7116813d564d38a2315da0e145308a5d0e622a4c4af8d1b1a62262c21e8e6d194e2ecc3f18d8a982f298452e8a8f0e8e1cc262dcb231b3e341c68c8a7118be288c576838518962e8452f8a6314c2297462187fd18b61f6461f82950ee6393c7a989a318762a3c2798731182e358a5f4c9fb17d227c4756cd11128a25244a58eac9ea714dc55f88d90c6e307c7378bb31b16076468d8bbf152633647a8cb711d0d3a0633e8c4b13fa27ec5318be913e233d456b8d9b12da25bc688895f14ca310c62d87d9187e2ba46cc81d51a592ba60088ef494cb257c4b7896d0cfa34b40ea81f71adb2bd47504c5b8ffa38c27a7ccef1557151c5558cda9e9b33fc2768c4296ab288c6778ad313fa315c5218d071b3e074c2a38cdb15563d1c0768de318d333d46528c3495572b4c4fe89fb14e22fa462f8ca5157e30d433e88d919ea2b5c6cd8de312da34444d3895f19be262c6984cf1945628a45168a2314e21b1c2ed80b919e233dc62f8aab18d229b45aa8cf71742298c52e83510ee63d325aacad116aa2d8c5118cf7155631a45368a4b1742298c52e8f4b158e290c3818f1b1e9e2dc468d85af1e52316c0064f4f943a27c47a78d1b0ab22a4c62e8e8b1d0e21141d58631189a38c46b68495054a29947408ae896ab2d5467b8ba114c629741d382951e992d564d98ab69e9b3c6c5218ac70fb2316e0968e3098d329c462f8a2315da2e845318a5d1116245404289b3156e31a45638b750fb2316c7278d0718f604b47184c6994e2317c0428ab7122a03b44458a2315da0e145d08cff15de31ec7278c6914962d8c5b88d1b0b5e3ca47a6800c98d33d3c68d855915263a2c6348c4d16a93d3e5258b630f9e16bc56e8bcb1e513d360968e309e97292c5b1843318b632bc5b88d1b0b5e3ca271ece3d158d2aae67b8a2315a627f46f18cf5186a32942a381d31b3e341c62b8a6d136627f45698de319ea30d4652854703a6367c6838a7118be288c576838518962e845318a5d155633fc56387d91e92310c18785ad1c9e38f455b4a6d94da3baa7a4c12d1c612aae5388c5f13fa2b4c6f18cf5186a32942a381d31b3e)))) (q (q (ReplayFast.packedGroup 6 0x394c3cb8af71a9d3dd65928c1f1cde2efc0118acc9eaf2fa44d3895f1a713e0e4fe8cf51f063d5a7c4cc57194a33c668385471b3e074a7abcd9b17d13dc64d98a2319de2b4c7b88cab1eae3dc46558f45197630e45158a2d143a288c6788b991f120f5c1638f4710563dd4576838518962e844fe8a6314ba3b2c0768cf914853dd662b8f1b1a0e367c0e985471eea329461a4f579eae324405c8cdb13e6306a7bac16f17422b4c4fe8a6314ba33d47ba8de311b203b404284991486336456387d918ca0d647b94cf999f2327664e8ac69ee3288c5768385189628b46788ba119de2b4c4fe8a7114c6297467b8c5f1ee229c462f8cf7145628b45118cf117322e8456989fd14c629747c483d7058e316c0e98547194a30d467a8de3149a3ddc0d984e9164629c462f8abf11b22e645d08ad902de02147b68ab716ce2a3c7ae8f491b9d3dde5368f811eee3c6c7bc80b718e232247b98ac706b2324c5774f719eae32441eb82c70172336c79281d3186a367c67a8d071bc6315c536882b01da02146218cff156e2b1c7b887d899270a5455b4c5b99ee2bb41c28d9f1a0e315c5368b9914be29842818ca717f73de42c1809d1ea7175c5ee8d869eeb2e345d08ad313fa33d46f18b2301da02147ba8e6e9eaf27f46cd8cf5186a2e845388a23143a28b45148f571a323c9466886c70bb6394c6f28971194a151c0e98d9f1a0e315c65589b314da317c0768915010a38f455b4c9199e23e245f48c91136628b45118cef15a627f47a98a7118be33dc5118d9f1a0e315c6cf8d0714462bb41c28c4b145a2e645d08ad313fa298c52e823d106a03ec6218a6d194e22d43638e311e4a1f6429b8c35158e33d467f8de3052a1dcc55b8bfb1c9d3d4e0e9854719b6329436385db186a33d47a98de2992333bc6488cab14462b4c6cf8d0718ae27cc36388351e8d32460e98cdb0d8e20d47a349a998e2358a71eca2315da0e145318a5d1a0e33fc71e8e4e9ea729c462f8cf717322e8452f8a6314ba08f441a8a6d1f023c6c71887d90ca22b1c57782950ee62adc5688b6305fa0d646b18ce51aae0b4c3e78b711bc13e264d98f8914463dfc6cd8a1d1ca625c44fe8cf5186a32942a381d31b3e341c62b8cab15da0e146258d19145628b44918b8d19e22e647a989a9134630ec5478f7904aa38446488d9f14462bb41c28a2d174229745318a2b19e22e647bc80b719122b1c67f89fd1b3633d445a8de50e06316a648ca6d1aaa20ac2818b65188632446534f5394e2288c7bf8d9b143a394c4b889fd19ea30d4652854703a6367c6838c571956317c6318f6111b233c47a98a6d02de02cc7368e6f09d2107c5868dcf192532464738c909ea729c45118f7f1b362874729897113fa33d461a8ca50a8e074c6cf8d0718ae32ac62f8aed145628b44918cf117322e8445a8de51646316c1a883a71c9e3de47178f529f132fa47a28cbb187233bc7c48d9f1a0e288c5768385189628b45f489a71e8a32ec6788b991742298c52e8ed317d233c46558f8b14e2317c55f8d9f14462bb41c28c4b145628b450e8be9134e3dfc6788b9917422b4c5318a5d116a3e0c7c2823d18b53e166f18e53047a310c71887d9158e3e1467f4f8b906a29b2769cf8118ae3ad47598c3511b232942a38ed31b3e341c7c08cf1116a20d47a34ed39da62c8c7378bb302de3d1c11e8c431c621f6429b8ac71b16290c3b98e4f06da03ec6534f8983a630dc2a38f8919e229c46558c5f194a2afc61a8f83116a20d45364f899f1229c462f8ca5157e30d47c38ad69f13329461a89fd19ea2b5c5118c57145a2fa46788b9917422b4c5318a5d047a20d407d8f871e363d1c6758499116a378c71887d90a6e2b1c57782950ee633645688bfb97f60db46c54f8791b219f44d3895f1afa262c66a8e651b0236265858db697df297c5308f8114da160c5f78d890fc6346a7c2c67d12be35f466a8d811de93e0e46c867d134e2b4c4fe8cf515ae378c66f898b12be35f27c0ccf7153e315a7bfc9fd1a3233425e4cd9f18ae341a66ac95913f627c44b681d51b313d362c18d869a5734ac4cc8d2c95573d1465d8a71157e3acc62f8ca51956151c0e98a999b3e341c62b8a99153a33027a4cc63138e2efc58c8b31156e1c145b381bb1e453d561ee8f639672373a67cca131ef13d6e4df8dce96832bd40fb4f6d9cde268c6528c589ee331941ac8f729efb318c7bdcf7b17852d566518cd91ef7271c5df4ec3977e2eea678cf451976288c50e8a2d145633c476183d7058e3dec61a8f2516aa30d468c8a2315da0e145388cf718be32942a381d31b3e341c62b8a6d13663df44d18c3b1ee202dc5ec4b55995626cc7a38c3916aa2bb41c28c4b174227f452f8a6314ba367c6838c571d9603b444580851486310c7648ac707e20d647b687d896ab074c2a38ca49d8733c45118aed070a28ac5168ba119de2b4c5388ec3116a2d544fe8d1919a228745118a7119ea30d47928e5312e232945a0854711b221ac0e98d9f1a0e315c6558a6d18be3d647ad899b134630ec5478b6519f239c45868b251e5626cc7ae4b559b362fa45aa8f451976269c7b1895f1ebd3d8e4d98f471872257c7b18ad71ed231bc33e8d3896ab336c79289f303a630d46cf8ad71a0e315c6558c5f157e19f47b28f6a9d8733c450e8ec319e228ac5168a2319de) (q (ReplayFast.packedGroup 6 0x3c3c6818953168138c64d3895f1eca3dc456989fd14e230d467a8ad71c6230d47c38ad69c632afc62f8f47116a378c7188b23131626147328f3b1a0538c66be8ccf00ba261c71f8d029c1f3e0c41a895f1ee22b4c4fe8a710d8e176c7a38c5f1f022afc68381ff1b3e074c2a38ca5186a33d456b8de312da25bc681818303ee2bd44968db69f13288c7c44f5f9ebe367c0e98547194a3d1465d8f4f1eca2fa47078f5f1b3e26cc61c8a2319de30dc62b8e3112be3dc456989fd186a33d456b8a2d145228ac2ed896d12de378c5d284991ea6184c482805d1c3e38fc04a8d031312060c3cb8d4d1aa607dc56885dd089a2bd46f48bbb196e290c260883f1e863c6c66c855d1e953d4e52f8a611a562dec21e8f5319d53da66448f429ebf3d3c7b28be91c1e38c47b88f451976341c6f289b3186a30e4555886b19aa288c62b4cd5935a26ac6a64e319c623e043638f469c63341c6cf81d30a8e38c43638f46974b19f40ff8ba49c633dc456989fd14e2317c55f867d03fe329461a8cf515ae176c7184e0f9e9e3d945f4895f1ee23d1465d8cef1f06269c7078cd51e8a32ec4d98c391bca30d4555886b1da2288c62b4cd59a0e367c61b89b31872335461a8aab0cfa34e2707cf4f1eca2fa44af8f4f1eca2fa44d38f451976383c61a89b318722aac33e8d389c1f3d3c7b28be91d6a288c5168a2b18ae341c6cf81d30a8e383c7af8be89c1f26cc7a388b51c1d33567a28cbb18722b5c66a8c6f1ed133564b789a7165a257c33e886b1a62263466a8f691a9a2bfc18884ef110a37347538dc29bcb3ad45118c569f0733bc5698cdb13e6074c6cf8d071446315a678cf8119e232927b2cf7f13fa366c67a8a23143a30d47298f8992e23e227a7ca1d1e9e29b47b28835145228b47c18f711efe248c4fe8be91b3633d47298c351e4a176c6f28cab13fa2fa46cd8cf5186a32942a381d3153e2bb41c28c4b0772310c65589b313fa2fa46cd8cf5186a32942a381d31b3e341c4b7896d14e2317c55f81ff153e2bb47bf892313f627c468181830f2e2b3c7278af512c235446db8b2b00222adc3048e3c9ecb28ac5148a2d1e9e29b47c18cab1ee23dfc49189fd1eca366c67a8e53186a329479285470bb6074c6f28d9f14c632ac61a8ca50a8e074c6cf8a9f15da0e146258a7118be2afc67c8c4314ca25bc4b68a711956317c55f886b03fe26cc7bf892313f627c4681898903061e5c6a68acf089a2bd471e89649ecb2fa45158a2d1f0632ac54f8aed070a312c5388c5f157e19f468c8f711efe2b4c4af8f65186a329479285470bb6074c4ac8cab186a32942a381d31b3e298c5f449599ca6378c4ac8c431a72267c4d28c3b16be2a3c279812d1ef2332c3608d1b188229727b2ca7118be2afc0ff867d1ee22b4c4fe8cf515ae38c45158a2d19de176c66d81d314e2317c55f867d153e2bb41c28f651ed532765898d4e92cb25946a84a659a0e29c46558c5f157e21ac4d98c63153e2bb45324cf992de25b40ff8f7f124627ec4f88e81159e3dd657a8c1792c23a82740c1831a0525965958ab692b3257c0ff867d13f627c46958d0312b225944a98d6d1b31299653285a3080e2efc7278acd0c12177455b89171a7929965388cab18be2afc4358a9f15da0e144d98c631a9a354c2ee844d159a33fc5df8525107e2ada718cde3174b34ac4c28d0297df114c17e8bb894bb05345dc4a6394e2317c55f867d153e2bb41c28a5f14c234ac5bd843d194e3d4e18385831ea63de27a7cf831e9e3dc46778ad313fa28b445a86c719b63c940e98c3519ea366c6f18be91b3e2e646558a9f15da0e146258a7118be2afc4d98a6314ba08f45f78c43156e2cac5d28cff06f62b1c71887d89e9f3e0c6558a9f15da0e146258a7118be2afc0ff89b31ee22b4c4fe8a2d116a1b1c7a78f2503a630d46cf8cf515ae341c6cd8de317d229947408c17188534160dd8f38974b07fc57b8cdc982f0dec241844f19fe393c55b8af70f2e2cac6a74f83943a3e0c5368f5914e232ac62f8abf10d62a7c57683851366318c7b88f7f13fa28b45158c17173220d45f48d9b19ea394c61a8ca50a8e140c3ab81d31e2235246cf8f79177e2e9465385d704ce341260bca6d1eb229c46558c5f157e21ac4d98c631efe34f46a98c1717d2366c72985a31e7f2efc2ee8acc982f3d645388cab18be2afc46c89b318c6269c73689e9177e3bec5664f8399562a7c5768385189629c462f8abf1ee23dfc4918a2d145622d47c18c35194a151c0e98d9f182e2e6479f8cab14e2317c55f88d91366318c4d38f7517de2ada79fcbe91b3637947298f3f084233e462181c5194e3de42c18d050bad3cfe6cf8cab173229c462f8abf03fe2a7c576838514c6297479f8cff193a3de260bccab186a32942a381d31b3e305c6838a7118be2afc0ff867d153e2bb41c28f7f12463d5c6cd8de51ca63cfc67f82251c9e1e5c6814c17986a32942a381d31b3e29c46558c5f157e07fc33e8a9f15da0e147bf892314c629747ab8d9b1bca394c79f8cff158e1f647178c169a0b2f746824bef9732367c6838ba7153e2bb41c28c4b14be297411e80fb1886329c1ac844f1ac6030c39d8c4117ba2fba67ccd0714e232ac62f8abf11b207fc54f8aed070a26cc6318f7f1246113c241837b156e393c67f8b251eea269c5f48d9b1bca) (ReplayFast.packedGroup 6 0x341c6cf89f7156632e45e38cab15b6323c5db8b6b142a3b4c33e8d071b3e27dc5598cab197e2bd44b08aff191e34045938dc91b6e265c5968d81184a02e467d4ed39c1e2d24524856708e6376c32984810e7e298c72e869516b23982649c63718bd3d265af8c049bcb273c4e58de49c47388c04a4f5d951e0f946904e83961e37a26fecdfd198a3a0a5b7c66716dd3dde5198a3716da32765498dda9da3273c4e5888b1da22e6454789731939316e4fc8a1d18e932566a888751b05335e4e88c9519ad3dce3b18d6e9ca331cc6b84b4586ae36da727cba11a0e0e1418784ed1c9e33fc4718b451add289e2b38e5c944b17941c28c4b18f2315c5128a27197e32ac60d8c510a8d30066288546995732ac4a58c0098f33ac461a8ca518a2151a636cc7918d9325624c89cf1396325454a8e509837288c62b8971194a30d44f64c9f9442287c6558ada94c7159c5314c3188e630c464f8ecc99231dac69c8d4d1c3e02524f6c9ed178d3d5e7af8a2318ad332e4e089c51bd93de65b68a931c712b5e509845f0bfe2b5c4ee4a6396be298a4acce9b1bd93da64888f689b4b2f446b34bbd957e12641ba8c5f177a369454b8a9b139a31e264cc499193125965478dda94c7298c75b4a659c2e0b146704cf99cba298e1608a689c7b2a3c6ed4e8395ce313c0568e829e2f0dec78b4acf937239aa4f8cd730f4e35d258fcb1f097a360a4fdc7b9097a3cf65918f3d1cc93d2e5dd802319b1290e4b68b409ea7323c79dcee51d7a3b9c6f14ee59dca2b524b5c96b191e38c24a7c109046e253a7c3cd9b191e3b9a74bcb031d2d3e065478f809c0f042411b8e0696832fd46148e5492e7376c28e4c11978e3b967728cb89f132924555c8150ace2b22678c815159138c65fe8bb69c1f2fd45754989865a36da5fdca891506376a6ccc9071b312f7e547830717712b360b48c969a933b7c5398abf18be26cc7718c6f187131b666b8c6c9eb304bc6db8e6b171e2ea46b44f698566381a770ca7318be318c55b8ee102d22efa7bfca8f17712bb673286591ccd32ae77e8c0099f73bf467d4f5f97fa3aea536cb8314d93bd60088ef49e7f1c8c7a0c9bd1d253bde4de8ef69e9b172455e4d5b964e39a2530c0851aa13e0609684f317713d1e2d6883f1aa53a362048e8c96132c245838dc29ec72afc7b18bc29a373a8c70e4d05949e30a458b8b2516362c8466c8c091a0a3162603c9bf1ba532765d98417177206ec7634f439646399256cc88d10423302569cb111c39379644688211d852b5e5e78e5c9d6b26fc7954ed9937e3b62762cc63062213bc7624f8393462c8460f4f6198c605340438f7a9e8b318c2d785591ef532866538c7a94bf2a3476dcb711d3133be2ee89bf122e2cc46e74bd998c620844468f7a9ee3257c11e8d3894e331946b34f4f810e053417e8b5494db29b47a78a2b145a288c5388f710a062e645ec85e5070a33bc6758ca71db52f665ec8ca114bd3dc65388a6d14463dc47a28c351ec221ac66a8c571a0e367c0e9854719493d167a28cbb136630e45388a6d1e9e02e47c182c71ee23ad456b8de51a0e367c0e9854715a62b646374ad395a627f467a8de316462b5c75a8f511e8639bc7388d531336107c4c380f50b6a1c2c65b8e3f0bba32746034f51824a386c2da8d531a7a168c2ee8cb695b33d3c16380b91f0629345158a2d1ee217c45478bd904aa1b047178c1918822b645d98311082e13bc6c98ec704ce3d4468d4a7194da3d3c05c8f83058e0f5c5158a2d1ee229c47a38cf718be3e0455f8d071b3e074c2a38ca5186a2b5c52685f1151e2f6412a86c11c5e30646208ad91366318c5d98d9304ce346c5df8a611d0d2b6656c8ca515a627f461a8cf51bc6236459185f303fe30a47b68e6f1ce2356c4cc81c31e9a2b4c4fe8cf515ae378c4b6896f1a06060c7a081f69e9b302478d8b5909e629a2530c16916e22ada52fca5f14c202747a64a6d9e9e0f5c53680b91456287479f8b991ebe32ac54f8aed070a312c5388c5f157e21ac46c89b31a323dc47bf8ad30a061d5c1dc8f69194a3c942a38f5903a635246cf8c43194e3d0c5668e531bc62c8c73789a3187617fc5ef4f69995629c479f8f4f07ae29b43ab850301722e647af8a9f15da0e1462f8abf10d623647b88cef15a627f461a8cf515ae378c7b48a2b145a3d3c52f8a6117f53da66538d9f03a6336c7ac8b231ed12b363ab8a7118be2afc4358d4911b2318c788898f177e39c42748acd161a3caa7a1cad313fa33d456b8de3131e2c8c7384f699a92263c7384bdf94b2297c530809d0b0627745ef8d869e7f3d3c05c8a711956317c55f886b153e2bb41c289b31e9e3dc45168a2914560f5c5368f3f194a3c942a38f5903a634f46cf85dd089a2f645e18cff1ed202da79fcf4f07ae29b45148a2d1ebe29c46558c5f157e21ac0ff89b318c63dc46778ad313fa30d467a8ad71bc63cfc7ac8cdb03a6367c7a18d4d1312340a7a1cbb319562a7c5768385136629c462f85dd089a2f0c67f8b791e8604145468c5c9ebf0b1c7a74f3f9aa634f42d18f3e97d32a3c78f4f4f943a3d3a7b2c44d19613d3e7a78f6517d23d7c7078f4f1eca2fa47af883512be38c46788f471e8a32ec4d98c39155607fc33e89a71ee23dfc5698a23116a3e247298c111bc6151c0e98d9f1a0e315c4b989751afa))) (q (q (ReplayFast.packedGroup 6 0x3e4a7cecc431f3a341c6158da312c226947ca8f929f3b31645b288150bb6159c5248cdb1592269c6428763170622d46018e4f19213e6e7728d9f1a0e288c62b4f999c3e025469d8bb31f0129764b08d07185626947c98f95934a258457f89430c2619c44828e9f068a37a458789bd1c393e4e5c188b51a7220d46014f978bca0e146258c510a8e329475d89b1135625c44be896115ea3e5c50a8af51286367c68385e5070a312c62885471836327c5b58f571f263e5457a89a5170637d27cacc591f2a29245a48a630ca60cd460c8bfb058a29745504f97988608f42608de91c8a2414477847b13362e0c6fa4f9599b615444d38df494bb2a4c279812d14b937d64b089411afa34e407d892d1cee37d46dc4f9395ea258448283451bd13e4618884ef196d3e3e2728b2d134e25fc6be84e913163e3466f4ee593ee2acc6fb8cab197e250c67d8d1b1dc93b4e0138dae986320d46984e079492159c6788c1907c60cd432984951c0e00a46184b899712269c596823d12c22bfc4a18d390ce23a8c4de8e1c9e9b13044b089bd1e99346e4fb8ab31bee32ac65f8c8f0bb630945c489a7165a3d7c4b08aff1286346c596896115fe250c3098671120a386c74f8d0d137e0a3c6f48b0b183e26cc4e94d1b9a7235f449684e91f1a265c7328b0b1a3636ea4cbc98b1c613e3609282dd1d3e2672709c96100222bec6f44b89881e2edc5fa8c28993b194c64e8f849ceb103c7324df7991e3042772c943191e3b9477e8cfb191e37dc5fa8c2898d7258457f8943051e36043388ea31c392fde2608af29bef323c6f889f715663bf46558adb1ebe288c57a8961176e383c2728b6b142a2d242b38a491bee2d2450a8b6b18ae2bd44b0890500ba37a471f8b8f0982004458f8f1b15de308c239887d168e2d6472e86531bae2f545fd8de116f2359a6fbcf3d1336269c6128b5f1bee29245a48a1516d6315c4a28b8f125a13040088d2b1e362bbc21e8a6310fa2d1c675865318322f8c24a8dd717aa2fec1f18db518622de45fb4df79b7239145798e251bee23bc00b856f163e308c635823116be29245a48a1516d6298c3298be317f624c46f0814d1cc531ae78d823d1a5610f44c28c6b1b06340c23d8b0d11161c0c73a89d51f0a30145d48e949f0b194c5f18bfb1b693cf6524856709ca2bd4647896115fe27047b58d7d1b023c6c2748b7b131626146dd8af31e7a15bc6128b1f1b06298c6118b07066a08c470e8c331326087a6b3cd7317ef35d42ae8c729be338c47c5c9a5164e2bd44b084e51f1613944d28b2715ea2504309867100ba37c470c8e3f170a39a27c5cd7d1f162614579856f1b052e1658f8a669dfb323c6084f13851e37a24e0c95f047a25fa54fca1d19ee2a7c62b8d071b3e323c5fa8c2919722f1c68089c11e2633dc54f8c571a0e367c77e8c8f170a383c5fa8c2919722edc5de88d90cfa27dc5598bc7195632fc4b08adb138229242b385db17ee309419a840f134e30cc5788ceb046e1e444448b8b0c2a399458d8c229e270b1c67d4af181f610f46984b8599ee2a7c62b8d071b3e3bf46478bf5185232e44e08bc71a022e145fa8c29176e2ef4097867d19ee2a7c62b8d071b3e27dc5598cb9178e32ac65f896115b626947c58ef512fe36dc5778b99047a03ec5858f1b15e233ac7898e6b02820a0c3c88d671752030c5478a4f1f092e161638cfa9f0b31046904efd943a33dc54f8c571a0e367c6478bf513ee2acc6148cb9178e32ac65f89611a022ef446c867d176e3bf44cf8a4d1496292467d8c251c1e103c5908c989dfb33dc54f8c571a0e367c6478bf5185232e450a89c116d62edc4fb8ab3178e32ac65f896115fe2b6c6808bbd0cfa3bf467b8a9f18ae341c6cf89f7156632ac56d8cbf1f0a258457f8941177a04bc33e8b8119ee2a7c62b89a51f163bd44bf8db715de2e64274823d01f62c3c5858dc31e362bc46758f131cd2264c7478141050608dc5c28e411ace299c1f18b891c16384c10f8cfd1cc13e161638cfa9dfb383c5a485670bb62fdc612865317c62cb45fd8de1152636a4163899319f6269c6e184e912fd32666be898b1cc93bc64e48ef092e72a3c4b98f80977b2ef44e48c98938333dc54f8c571a0e367c55989f713822a6c6478bf5185232e45e38ad5195632fc62f8abf1eea3c6c50e81ff1a0e367c4fb8ab319722f1c6558cbf15ea2b6c6478d011dfa2edc50a8f851c1e29242b384731f1a33ec387845f13ba2b5c49b8015162e2d7c5ac8c71184a308c61887b9097a2e846a749c199ee2a7c62b8d071b3e323c5fa8c2919722b544e08a1d19ee2a7c62b8d071b3e27dc5598c8f17ea30a465c8bc719562b6c65f8d01176e28544cb8f751e363e147078a490ace11cc7c68cfb0e1e117c4ee801517c613cc60749c199ee2a7c62b8d071b3e27dc5598c8f17ea30a465c8bc7195632fc1ba8c9315122a145418c39138227144e48bbd1eea3c6c50e8ed29c0724dc5ea864b1c0630be6ba8c2f1ae53e362398f7503fe19f457a896109ca36dc58f8b8f125a308c5d28d2d16b22e8421e8e5d19d63c4c60c849507c6359a7c2c1ff0cfa28546838d9f13ee2acc6558cbf15ea258456d8c8f1a022c9c6db8ce317423e2c67d8a4d0e1e153422f89dd002a02e46388c2513463d627c5c9a51b01265e66089d51779372661983349da7) (ReplayFast.packedGroup 6 0x27dc5598cab15b615343878a1108be27744b08cf315ea02e461289a317ea30a45db87b9145228b45c287b9165a192c66280151a0e367c77e8c8f13ee2acc6558adb12c22bfc4a18a9b171e00441478aef1f1a380c7a18b53169a2b145c581c31c56308c488889f15cd2e166f4889d02561ac45c28db89f370b1c7a94df1944a341c6cf8c8f1be23d4c7cd8c7b0bb62e246124df1944a341c7cd8c7b0982367c4fb8ab319aa3bf46558adb191e25844a2894312d62bd45fb8de9120a37c47078f710ace15bc11e8f5f091e292c5af8dbf1ebe2a742728b1f1a5a308c5bd843d130a33ac681879106a22224568875901421f7c6928d7a9ee330944d385511ee13e6e6838d9f1f36346c7a94f9b9a0e367c6478f9b17ea30a27cdcbb7144a2bd46838d9f13ee2acc66a8efd19562b6c6478f5f12c23e2c7078f9b1492159c272848f14c62d7c7db833517c62dec5028237198a24c46758e63154e03ec6bd8d2d1846017471f8b1e9f37309459689a718d63e6c79e4fb79492159c2478a6316be0cd45f18c33126222245548e629eb3258448283451bd13e7e11e84c11c4a197423d4f1392c22bfc4a18f12993b2cb44b08aff12862bd464e8f138c2619c44828e9f1e2638727c9c83508ee34e264ecaf50aa237d25e8c747177125ee57a897b1f2a2e0c6fa4ae992c2311475983451b6d31166228c611805335650e8cd497fb2ff465c4df795ea36da7cbc9611f2d335666a8a25944a341c6cf89f7156632fc6fb8caa9f7725847dd4ee5937a370a66ac5e5070a312c628854719aa306c4a18ee519f60b1c5744ee595d233547ab8c8f0bca0e146258c511dca2a7c2a38c1b17a2288c5b28943193e20545a48b831eae258457f867d16d628542ed8cdb0ace292459689a71cba32744c98dc309d234e25e8cf57185617941c28bd11706367c2a3896111b219f462589cb139e274475d8ca5177e176c45a8c5919b626947d18ef51f2634e45d98cff1c9620d411e8a6b1f3e310c6458bba97a3288c62b4ae99dca17941c28c4b18a233547ab8c8f15d2250c2a38c1b193e31b45e8821514a6284c4a28ecb16d63dd4621870f0ace117c7d389dd126e00545f18c0f02d6009c7664bd19446315a636c9430a8e306c64f8f570bca0e146258c6d1706284c2a389611d763b2c05c8ca51eea336c62c8c43149a1c3c2a6845f13ba2f447ac4c6d9446315a574c5471836250c67d8a231706367c4a185471836327c7ab867d0bca0e146258c5712e23aec7658ca516d628a450a8a2d15ea3dd45748c4319fe37d4141899f134a269c62c8cdb169231b26b8c52516ea35c266acd071b3e33547a982c71a0e367c66a8f531dfa250c67d8c8f142a2dac4fb8ab31dfa32ac56d8a2312c22bfc77288d90cfa2e0c2ed8c25165a269c7db8e0f169229242b38cf1193a264c6e1828f1f713eee11e8d389f73236433e8d7d1b6e265c5858e649f6f2c846be89971cc933566838d9f191e3d7c77e896112863b947ba8f1b19aa33ec05c8d071b3e309422f8efd191e29344fb8ab319562b6c2a68a110e1e277400a8c7117c624dc5b58b831eb2383c2b38fa7181e05ac0138dde9eb32c8c57a81ff13463c3c5d08f5899ab341c6cf8ae915de2bd44b08db7171e323c5a38b6b13ee2acc77e8cab15b6288c33e8b83145a28ac6f8892d1c1e34e45a48a49134e3094636ca630ca63e146eb8bd516f230ba772cee5144a341c6cf89f7156637dc7daccab197d3e8e5c38b211ed93b9677282c712863e8c6cf8d070bca0e146258c510a8e306c64f8f571dca3ed45c18d9f1a0e30ac6d180b91d960f5c66d8c031f5a31b4621888b07722fdc14e8cd49f6b288c62b4c6d98da1c3c5268a130a9a277432589371f672c8c57a89451f5e360c5bf8f69136a3b327d8ccab15b5321e6438e4e9da700545ed8be3181e05ac7694bf795ea25845fb4c0b963e302a7d7caf512c215bc1a28af298db27444e789cb1b4229ac54b8c6c9f5b2bd44b08b9908be310c260888b1c4a025466a4fa39dca0b1c7d14fab95122a140414fa995122a141d24fa39f463d4a665c70f149a284c5a482150ace087c2408c331bb6192c40d89dc9b732c8c4d18e689f431ac47874fa39dca27dc5598df719562b6c647870f149a2dac5098f5f12a22a7c5c180b907ae30945918fa3188a3e9c70789a31f4226cc5968af517ea36e46148ccb176d3e8e7728c8f017230941eb8b831bee3d7c4fb8ab319562b6c4d98ee51f463e947074fa7950a2a245a4856717f612041d24fa1965a258457f89431f413e962b382150e1e293450985f117ce2fac7cc864b181e091c6694fa396462cb457a895112c22bfc4a189a317ea30a45db8ccb192e3e7c6dc8fa1937e13bc7d04db992c22bfc4a18cb71b9a372c6dc8ea7051e26727d0cf8d1cdd3e7e78a8c029997268c5918b2d15ea3e0c20f89fb19953e665f180151f3b1c3c4ee4c4594d631124acc16116b233e2665caf515fe251416e845b1c8e332c56789589dcb25e47724f9789823dc47cdce4500b93b967728d9f1a0e28947728d9f1a0e3d5c61585e5070a312c4a1896118a2151c60d8cfb1f3626b44b889ab1d76368c6528c9f186a319c7cb8ad51f3a151c6528ebb12e230d46338ad5135626b44b08d071856050452e8c590bb6159c5248cdb116a2b244d38c03183220d423b82c51f32)) (q (ReplayFast.packedGroup 6 0xd146fb4965976a25944d28d5b12aa2e0c6be496598b22d7c4b28f06961327cc5968b23193a269c2a88f931cca39bc5da8d391afa2c240ae895512a63a7c7558d831a06089c0ac8b05158639cc3898d5c93eb1c146604d2981a21b7c69a86d51a5139a658e8e689adb35b466a8ebd178e27d44f78adb13f2288c62b8d071b3e323c7c38d0114863ab4339895f199e19f477385db184a3e3c5fa8c289dcf333c46c867d19aa27d44f78adb13f2288c62b8d071b3e3e1c756895f191e3af45e38f531dce30945918c9916813e3e4d38bc71caa3ae47c74ccf99aa27d44f78adb13f2288c62b8d071b3e3e1c756895f1ada323c6808ebd178e290c339895117ea30a472a81d5199e176c61289a71d7235f43098671120a387c70d8095116a269c5968bbd1dc6352468e4ccf99aa27d44f78adb13f2288c62b8d071b3e3e1c7568d6d191e340475e8bc7148619cc5fa8c291caa07544d9895f1ea63b9c2728183184a2cb459189a7199e37d420f86130ce2017465b8e9f1c7e26fc5698d829dcf296c6b68cd512a23af45e38a33146e288c62b8d071b3e323c6808a431dce19cc7578a15149634b458889a51df22d7c7838a8f1bb52c4633e895f1d7a2f1c6fa8e5517ea30a2696c95f1d7a2f1c5de8bf51852395427281d5030634b4680895f0c26241402e8e9f162229445af8f0714b628cc51b8a15151e376a588ce3f1df226444d28b271b062c3c4de8d0c9a5b34b441a86c71dc539a63c18e68961307fc33e895f1afa34e44a984e91b862c245888d829beb13947c7c1d51af935b66b68d9f1a0e288c62b4d6d943a33546b689f513de2b6c4fc8f8f1ea633546478ebd178e176c6128df51b1239545fa8c289beb269c75e896112a22ef44d98bf518523ae46fa8b2d12c22bfc4a186130ce23c4c74f8e1b1616387460f8f009beb3e4c45a8ee29b13236433e89a7165a25846358d891933269c2078c989f2f269c596896115fe250c5908f9512fe35f4274898b1f1a39926b6caf512c233544a88edf13ea27bc56d89f9170635b47cb8d9f1a0e288c62b4f9799aa27d44f78adb13f23e5c52d8cd5191e288c5c18b8113ea27bc56d89f9146628d47c38ead142a37d477c8b5f14a233e47838f77066a3e146fd8c331eb13e5e6128c9d1f1d35b678d8d6d136630e47cb8acb191e367c6838a2318ad3e5e7568f97133e26944d38a8f15322e0466a8a33146e323c6128ef914b62d7c7838a2b1bb53e3e7c38eac993b2cb457a896115fe250c4d38f131f1e32727acc48f19cd37d657a89a51f163d646fa4cd58bca0e146258cd5153a289462b8c7918a23d5c7cd8547183625d46798cfb022e336c6528c3503be3b545c18a4d1426327c2118c8f18562a6c5fb8c430a9a117c4ee864b1f6624da5fbcaf512c235b45fb8da30ade300a679ccd51f362a745128c570bca0e146258c7918a2151c6528ebb00be25d460d8c35193e0ecc4b08aff185625c47ab8cf3153e2e0c6228cd5153a289462b89750bca0e146258c7918a2151c60d8ca5186a327c7cd8ebb07663d5c6478961136226ac2ed8ed515ea25ec62c8fb7170a310c4cd8f9e988b336c4d38c9d1daa1fac5278267188a3e5462c85671b9233c2622c9a7165a25d44b88f931a7235f462280fb09d239dc7594dc99b9222224bdccd5153a289462b85e5070a312c63c8f9b134a25ea5c2cb830bca0e146258cd5153a289462b8c7918a2151c6528c3512ea306c64f8f57191e176c5af8ed515ea3e5c5c28c429f3728942f283851896335454e8c571f363b2c2f283851896335454e8a2518ae31e47cd8c510a8e329475d89751836327c7ab8c8f153630ac6d08e4d153e25ac7ab85e5070a312c05c8cdb0a8e0f5c5168a2917062bd45c08a4d12ea306c64f870f1422367c6158b871f5e2ba46368f0f1f5a3e84042888b19fe335c621828316ea153470189dc92d73e9462c4ecb858e3b2a648c88b1e1d3e8657a8e1301da3e827cdca250bca0e146258cd5153a315c63c8c510a8e25d460d8ca5193e3d5c6478d9f185633cc54f8cfb1f363b2c6488547194a3aec5c185db19b62cb44d3896b12c22bfc4ba89711f2a297469c8d7d1b4603ec2748e7692d731645b28b849923310c75d8961135626b45c185db116a336c4d38fbb0cfa3e547598c59188a20545b28a490ace3244643cc8719e139de73b8dc31d46246a7cdca2519aa17941c28c4b153a315c63c8c510a8e306c4ba8cfb12e23d5c7cd8cd5153a289462b85e5070a312c63c8c510a8e329475d8af5183625d467d8c9f1eae323c4b089b1135625ac57a8971134a3e545c18df492d731644b58b5f170925ae621823d09823914477847b1706266c7cb4f9b99b6269c64e4a25943a2892601cb8308963c3c4458c02970b2a3c09684f314aa301460c82c51f022aa46904e0f97ea2baa5fecbfd15a938c60e18e309be3099c6c94ee987ba3ba2512ca2519aa341c6cf8c8f1dfa250c6f88cfb1536383c6838d9f144a3bf44a18df119f62e145128d071f3631ec2608cd51b3e3bf44a18df119f6323c4b58f5f12c225146798af517ee37a4722856f113a04ac5a68db914ce37045c18b1e969b341c6cf80b918492e161638f529c1f383c6838d9f13ee2acc77e8cab1f4a2b6a7cdcd071b3e289477e89431be233ec7cd8cd51a0e367c5128efd128637c467d8c8f149a) (ReplayFast.packedGroup 6 0x357a742cb031d093aa64b38ea8938b271474d4e91938a3a425cdca1b14da2e6a74bca191d2d2a1e5438a0f1729270e4d789c31cb1317e65a8c5f1c953b8662f85549a0b32946824cc79702331a640cb8719013c8e34b8f229f4f29247d34bef94ae2fba624c06b18913d765278f5c95af294c56b4af192be2bc24fdc1c313f52e962728ba497cf29545f34f038aa23c0a531ca4914c53e0652a8f809e4f29247934ef396ba3bca5f6ca5317d92ce61ee8b389d4317247504f619ec218da6fbc95d1bed27f677089fc94bf1a5c52f4eaf98563aba785c9a31e153ade5288eb6985730ac4a44a43956a327a557ca6d0bbe1c1454d8aaf14822a2c1338d8f0a3a1fa46ef8c4d14852abe5368b690bbe1c1454d8ed1155e334c5278b72948714146724aaf8e0a07740c88d91155e3392768c705118214146c88c1519c93bbe2e4895099d328d451b8ce89efb3df46cd4a17942e28646274edf9dae155455d8bc314d6317a4e8c38519fd32d665a8cd594da335261dc4f314f1394e14681451efa378a615cde312da3df650e8ec09e7329245ac8f3894f3239c53c4ee596023b92650ca8f17722f7c0968ca0999b318c38286971ef527ce4de89f29e472dc45468f229447288c4d98ccd157629ac7be8c2a98c3288c6154f8594463e1255cca2312e20a3455c4f319446179455c8f311c913ace7598c609d833b047294d199a3230ea6d9ca231b6536d65118db49543288c5504de19446378276bca23199930e661c8c609dbb2c844d18e6a92fb0a344f64ef1829a33027a7cc611e9e30e27b0cf61029a021c7784ef792663bda781c9a712ba19f46fb892d1a712f465478bd095c31d1c7244a61965620645304acd8462398a4f9cb33056a0d147494ea192c23a84589895096e72dcc5458f2292972bd46db4e57889a2fe27afc34515f6113459d8cb094f32d9472d4f6595f6004459a87c11ec92b7656e8a791aad25460c38f409a0f293410a8567181d33465468d929e53292c7944ac79c4e32246398ac699f72ad467d4cbb978e316c6148cb89857333462f8554995727dc5598adb1956323c6084c6186ea31845358c2b197633547258cb498c330ac65d8cd518c232d2760c711186a3b0468c8cd0985730ac6838d9f12a230de61b8f5e929325244a289071296395a64dc9fd14e6317a4fec9fd193633527dac9f715663ed278ac9b31e2926764b78ebf9d7e27b262dcbf518a2336a600cc0118b535ae6b588091ac9316e6338ca5186933562f2838519aa316c4ce82c715ca151c6528c351daa3aec5728547194a312c5b58a111d7a02e44f98acd18b227bc5708c371e06310c5298a1116d625f476e8ed710d6274476f8c3913de2b8461b8d9f1a0e26ac4d68a33146e2e0c1eb8eef1da20ee469d4f0394a628445b585ff1e052b36591897d1dba3b5c09789d11dbe30e44f78ae1186e28cc5398a3713462b347358c431752117c52682b5151e3b246ed8c270a3a2ee4382869715413d564df8f54959b2c844d185c91cd53d2e24c8f4b19b22a54566499d933a0b1c62d4bc999b22cd45dd8f4b07ba301a59ccb39180d267650e899d1ea6288c5e44c5796ea3c8a6f5cba101da30fa781ca33146a28dc781499d933a316c6f58cd514462dac5088c571a0e367c64780b9184a2c8c75e8bc71486340446c8a53146628dc5fa8c291caa1ee45de8f1b1eea19cc78f8a39146628d451b89ef1716070c6118b591bfa2a3c6134f1f9ce22ecc54785f11c2e0b1478f8bb91b2633ac5d48bab038a173c4058d28977b3af45e38bf5185239543dc8b23146628dc5de8e71176625ca5deca39146a27bc5c581c318462d646fe833519f1267662d8deb14a633544a88edf1d7a2f1c5198a37093226cc5118b6b142230e462b8d071b3e323c5fa8c291caa02e46128b230f72267478d8a8f184e376c61986531a2e33641d38bbd146a28dc5c5841f0d2a099c64b4bbd87ae25445de89b31a923b8c73883b91ea126765088b6b14a628cc51a8a370bfe3c0e2798a8f1e06303a784cc33184d37ae50e8deb1e123c6c62d8cd51446315c6838d9f191e3d4c59380b9184a268c4ce812f0b9239aa4cecebd178e2c9c6808bf5185239543dc83d7133937ae77c8a231792323a784cf091b3e341c5118c569e13316c66a8a23191e3d4c62b8f090172316a784cc2512a23af477c8bc71e1237ac4d18b27025e39ac64989b9056a26f476f89b3187223640ff8b6b0f72337c7c181c3130e308c6c18d0315fa2bdc5d08aef050621f46068ec71e560f5c7714deb9caa2fd46144f09964e3af45e38d0117ea30a472a87b907ae2672649c9a3164e04bc73588d903fe2dac75e8bc714e6324c5fa8c291caa1ee466f8e6f1f06070c4c38c231b06340c57e8af7174208ec577828310fa303477089c91d8d303651c8a3316ea2d74606499d92a23b7c5de89b31872268c59689911a923b8c7378f6f024a0b7422d8e1b1cd63a7c2da89bd1372267478487bb1bd634ec2d18cb69b2b31dc6ca4c5b99aa316c50e8d6c98b72b942a38ca5186a316c4af897d1dba3b5c33e8cf71d7a2c242ed89f3134e3e4c45a8ee296132b942a38ca5186a316c4af897d1dba3b5c46c85f303fe19f44e789cb12ea25c475e8ed516122b942a38ca5186a3b5450a8ebb16d6316c4af897d1dba3b5c097867d146628dc525896512be))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0e7258abf1d663182654c7fb02563a7c6864eaf99ea3aba4f1cde314853e464b68d0a9dd73bac66a4bc594da31424fcc9ef13f23ab45e24df395762f0476b4e4794da323c6088fb499a3330461c4a7794da1d1c5478a97104210247438c131c762ee453b8cd09a1727b45214b958dfe24b469d49cd939a271c54b8bc29b8f241c4f68a429d1f3a3c6e34ebf94da33545c1812f157e26cc61c8ebf13ae33045498eb31c9631841c28c4b18a2151c6528b951dc2326c68587410ff6391c6f98bb31f223d2c4f18e4916e2102465487471d323d0c28e8bc89be704bc4d98c39093237cc66a8e4717063afc0978e4b157e3b8468587411bce39245708b1712fa29b40978abf136630e44eb8cc10d2e2dc45498e4b1936267c59c855314be3a2c28e84c9136a36346ac8a7d1c552ce64cf812f136630e44eb8cc10d2e2dc4685870b17723c8c28e8ba11d322e8c7888979196d25f6736841f12f232da570cebf1706342c3a08e71083e25e465b4df399b22e0c75f8d0b0e822c94738841f12f232da6f3ca6d025e2afc4d98c391d7e275c66086971c8e2e0c5498eb31c9631841c28c4b18a2151c6528b951936342c3a0840919521d1c52f8b230a3a39bc5e4c99f1771391e5c1812f136630e475f8e470ffe342c3a0849917522ef47a58cd9164a39c44f38b331ac132a64b18b711526088c2048edb0ca61db42648d591aae0b3c3ae8ad5197231647938f3919512ef67258abf0786317a710ca4f1b1932de536812f157e3acc7258c61070a312c6288547194a30d461587fb1cb237e275fccd51d7e04bc55f89b31d661fec65b8c39141e392c63083851dc230ac68584991c422cb474789bf177a367c5e48a6d19aa2ef46cf8ebf025e2afc4d98eb30ff632dc64d8e4b18c20e146258c510a8e329461a8cf51dc204ac6f38df315c225f459c8f911c92113c3338c4319fe217c4e48afb1d5d2ce65368cd5025e2afc4d98eb30ff632dc5de8d9f15c225f45d08ebf1c9631841c28c4b18a2151c6528c351dc2326c685870b1c422ce467f86670a4a20947248c4318420ee42ee8d4b080e3b3a5e4cf4b19b22f245928b3119fe374c6038e4917461bfc03e8e1912ce121c74a496799aa04bc55f8eb31c9631841c28d9f19fe3b847248e1912ce312c72387ff00a2310c6bf87fd05062e7c2e08ac71ac21fa45d4812f136630e46858b011b8e267c5478ad9177138664b3812f157e3acc7258c61070a312c4d98c391c8e1ffc6858d7718be2ea43918b011886371c0968283151e2b644cf8bb90fd23dbe6388ac70872358a4b3c12f157e3acc7258c61070a312c72387ff17420dec6bb8723188525f666a812f1c962afc7708eb318c20e144d98c391c420b3c08f8e4919fe31bc59c4cab920e290a570ccd5025e2afc4d98eb30ff632dc61c8c971c963b845478b3718be374c5708b729d2330546c6496396d22d9c4cacad518b232e25deca6d025e2afc4d98eb30ff632dc4df8d0b18563a3c75f8c9b165a323c6088bfd1f6a2bfc4b08dc7134e0b1c67d4ebf825e26cc75987fb196e3afc59b897919aa29b40978abf1a161d0459189b318723acc3fd8cb7192e392c7708c2b18c20e1464d812b165a374c7248bbd1cca39c44ca8f4b12c637e47488af715ea241c6558d9f19fe199c4be4e918256258c723856f1bda2c7c7484e59957e326c72c4ebf94da04bc6158abf1d66392c63083851896326c72387b9110636fc75f894892c7258c4b38dec9cb325b472c4bbd965a04ac5918bbd1ede04bc6158eb31c321fec5808ded12c637e44c3894d19aa04bc7258abf1dc226cc75987fb196e374c7248c39192e391c2b78d8b1e962cf45d08e80967b04bc55f8747151e392c5b98c5e9b1729b466a812f157e26cc64d8941120e32ac6cf87fb1872392c7708eb3196e374c7248c9718c20e14723856f1c422ce467f8d0314da2e8455f89b3193625044838cab1b3e3acc7258c611872126456c874709c625f466c81b9184207646c58b3d0a6d25362b5894c977b04bc6158eb31c8e1fec4b38e91038637e27b7caff15ea37b26e9c9bf025e26cc61c8e2118de17746e9497d8e8e2a3c7258abf18be2dce1e18ed0972b2e544838a4314da33540978abf13663acc7258c61070a312c6288547194a30d459089a31dc230e464d8b731c9225f47b74d0184462dc45b482cf15b92dce536812f157e326c5ca8907136630e468587411442287c71487e917063e0c6708c96985729b455f8eb31c9631841c28c4b1936267455a4e4b936630e454b8a9b198139664f68948972b26cc4a189a3132204bc6858eb30ff62cb474789611b8e26fc65b8b211346342c3a08b83183d283e54a8c9718712866594808519c53a6e35a84730ede29547c08d5f97e2303a4e5c9cb19de2afc6304c9f935626c423d49cf94463b0e4e589cf1d8532f61f289111c593c565d087c119060a0c5fc4f9d8a9a3e725f0ca8d029a295c5dc4dd59baa2f8454387309acf1f6413f8d66996b32d45358f1513662adc7648c609a2b0c1c0628d909ca333946ab842916a23942774ca4b14d60f946f08a8d029a3632703c8151292381a567cb0d159d27264e489cb1dd1251e5c08af7128d2eb65be8bad1a293e4e4d3895f1f252fa6527830717d13bee4d384ef1df53cfe59981871e7d366665e8d9892eb25d464f4b039606) (q (ReplayFast.packedGroup 6 0x26cc4fe8c251b3e30a46ce89b31cfe326c55b8c63152a2efc41f8eed08121d1c5468b6d17662afc19b8cb3070a3af45198a37142a38e470b88b51d0e0b146f18b1916f22ee45958cff17520a544ef4e7f9366326c55b8c63146628dc5e189c7122e2efc7768a8f149e39fc6704ec199363cfc55f4cd599660e146258a5714aa335273fc51d16d6313e50a8dda95cf2b9c62780ad1cfd36466c88d8c9cab287472a4d8b920e25147a18cb31b6e2bd46c58d191e3a28747604d8b93da362c7674ec998723b2465a8abb1dad27465a48a511b5136567988d9513a13b7e4d98ede959f30e44b08aff1286236424c8bbb137e3e324acca4912b130e64d98c3899a326cc6684ded92c22504533889d068a37a24e2cb2715ea2bfc4a28941165a3afc4d18db914ce22744e28acf1bd930c64af8c309567257c41a8d3893ef27dc5598efd1f613b8e41a8d2a930326047374ea39d4636f250ccb69023e355a4c0c9811ccd36c66888ada95630e8459e4bd39aae2f4c6b94b9d934a20d47b54f8599722f1c5214f0d8b4e2cf2566ca4b15992e464af86fd18613506282829719c9321e1418c429a7f1ddc5dc4ac99be6317a56fcadf15f62bdc79a4c5d9e8626cc79f8cb5157630e47648ed6991b1d1c5478a4916ce06ec5dc82c518323c9c6464e2b8ae632366f989b31872317c54b8a9b139d39d658d81c31ce92aae5558e4913de241c65c88b515aa0d146fb4aab9d763b5c1c289ef120e32e450e8bb71b123bd4555887d191a33fc6fb8d9f16722b52555c90712ba3aec76b89ef143a2edc37e867d1b1220d44bf899f1a56263455589071dea0e144358a93074238ac6db8b8f172a323437f8bb316f22d1c6a68c5d17422b22555c43d130a2dec1c28aab120e3aec76b8385189631444f78cb91a7e2bd46434d3f920e0d146db4aab942a241c77a8c4b18a227bc65c8b6b10d603440ff8d4d1a061bfc56a8aab19fa309466d8d9f1886383c67f8ca71a7e35045a485671f4e2d9440a8b91175233c47868653066a321460c8f851bae30cc3b1879100522e744448ddf156236c259cc5db1849321e56a8cfd184a336c6cf8c431c1e159c5b28815190d2aae4f78cb915aa1f646428cfd19b62aac7074ac9820a35ca715c385189627bc4838cb915ea2b5471583a1070a312c2b38b65102a176c5648c250ca632146cf8c430ec633fc7278b791672354a715caeb0bb6316a59ccbb316792b1e55f8c9b183a285465c8bc714860e8465589611366283c7a183851896314461c8b7d0be21c3c1a28ac715ea03a459c8af5068a25844d98a0f1e860e146258c39093224dc00a8e2b14be2f8c66c8d611886323c5fa8d4915d628646f486b0967327747ce821501722bcc2b782dd167203a47a1838518962c9c7c18ce3184a222c6214b399c1e336c6378b231a1f107c7384d499d3a341a715c94d1c5534a67a183851896314455f8c9b16ca2d7c6944e9d9c962afc4be4bcd96be3ca45e68f2697572a345d54c2187ca30825f0cb79151a04b42d38be11b23304c7434a4198862bac6478bf4930734f44c18d4a9db326cc61c8eb3141e3b646f74e599e860e146258c510a8e329461a8e589b1f363c5208d9092cf3d0c1c28c4b12ce310c7a94f1b96ce3c9a699cb631e51301e4d18c069ba312644d98c391ac2283c5dd8b31137e1c8c48b85dd1a6637426b0c7231ac23c6c33d4d61957e392c7708d6116661c8c2d689bd030e3a741808d1e9ac339246b08d490d8e1c8c59989df1ac2343c59c4d49957e3d0c1c28c4b18a2326c1d386c719b622d45fe4d6196661c8c5d889b318723d2c5928d6113ce26f40c38e9d08b62e0c7384973862a29545dc4d2999b62ff25d5cc19058a33aa687c9070982258439189bd1a1d33ae1238a5507ca363278dc9bd1e352ce67a183851896316c59c49df9aee277c6a24dfd92c213046f4496797262afc7a183851896314464d8ad517fa32e44b38cda9e3f2de43d98e989e372ccc0c38e9c99ab316c5754a6d970233f2769ca6d1da52676536899c997729b465d4c5b94da316a600ca6d18013e965368fa49dfb29b477e4c7994da31e27a9ca6d1ea53cb65368f2c9c2b29b470a4e2994da38a2724ce4919a93bb67768cd498a329b46284daf94da36ba669ca6d19a5377e5368dde9c7729b471d4a7594da29d26d3ca6d1b4d27ae53689ea9bb329b46ec4c8f94da323a612ca6d18492ce66148b38967b2a4c74c4e9797ea30a460e4ddd9d2e37726c5c68b19f525367258abf0d6a317a580c7c11a85390e3a08e43164a2ccc6bb496794da3d0c1c28c4b18a2151c6528c5912ce301a563cbc715aa0b1c67d4f0d949220547864b9f842a091c5f58bcf979e341a6bfc473181d27d64d989f51871259e5368f43070a312c6288547194a30a462c8bf50b92310c6474e1994da2afc7a18385189631442a38ca519362f1c77e8cb91886172462c4c079d7e2c847354cc184463b6a557ca6d177a2afc4d98f43070a312c6288547194a30e464d8ad512c6177c5578f231981374e0968abf1c96304c7ae8c5e9993292c1338f2919923632610cf2717e236324e4c12d1eb938ae0d58c4108be2afc7258f5d18bd2b865368ae096732afc64d8cb9178e290a4bec24718bd2b865108a1f1c2927d634b89f49de326cc61c80871de1379e55f8c9b0dfa30725e4cebf1db9) (ReplayFast.packedGroup 6 0x27bc5178e5e9b3b087c5c58b831cc93be662c8ef91b3a323c5f48d9b1b3e27e465389a712be3ae407d8d3894b73de452d8b6d182632145378c9b19660e146258ebd178e2b9462d8c2519b630a46cf8acb13f2257c6668d1717d22bac65389a501f63bb472a4f7994262db46098a6f1936318c5268f791786271c5df8a33148a33342f88df09467284c5268b6d146628dc5478e38936726cc5918b2d1f1a3a3c66f8b1503863aa261ccadf18713b0e7618c38939f273c61c4a0f9366283a666c9b319993d2e7a58c389e9f26cc7a74de59bca30e2762c9b31d892d565aa8c389a0b341461c4ad995b230e27a2c9b31e8931be6378c3897b326cc5ec4bc393662f0a651cca318712eee5dd8c3893a726cc4e94c639366318a64bcc971871372e4d98dca9b9b26cc6e64def936637ba763cec71871336666c8c38956f26cc55b4f7996da28cc51b8f7894b726cc52d8b6d1c6a38cc64d8c63146628dc51580b9149638e47ac8a931ef53bb664d8abf0cfa25fa75aceb518493c265b88a9308123a1a5b6cb6d1e123bb45278a33146e2dac5158a8f14c93c265b68a6f1e1229247798bb304ce345c0dd8c19058a2a3c6c64ef39366326c779800d16da30b45c18f7d185233a46128d9f1e1229243ec8947152a2f0c5378cb3070a28e45198a3716d628a45158dab16ea33fc39b8f6313423c12674c9b31b3a366c64d8a9517862e0c55f8ec519d22c3475a4f7d9366326c55f88d919660e146258ae50a8e302462d8b1b1d8a33a473881c31ef93c264d9800d16da30b45c18ae50a8e326c6528abf11b232cc1c28c4b1e1236746148c5918b63b147d14f0993661f647798b6d128e00346168c9b152a2f0c5c18a33146a28dc4f78d9b1e1226cc64d8ae50a8e3b146748b1b16423b02784cc251b3e3c245278267151e2dac50e8a2b184e376c6fd8c330a3a0e945d98a8f149e364c5f485ed1cbd3c265378c9b157e32cc1c28a3914663d5467f8b7516d628a46d54c2d936629bc64d8f451a6533a64d98a6f19362afc46c8e6f1ce2267c4d38b8b13f233341338a8f0be233a46168d92928f26cc64d8b8314de2afc46c8ae50a8e28cc51b8b4f162e2d9c4a38ec51eda39bc7388d9d133e269c5c58d9b13f22a3c6748a131e11251e5378b6916c62c5c5a98b511706326c55f81ff19660e146258ebd178e2b9462d8c2519b630a46cf8c231b3a378c72a8a2d097a251c6818cff1742222c6438d7296db26cc5378b6d16c6326c5c18ef318c62efc58b8b6714e636cc5b48e891dda27f416d80ff143a28ac7308d55149a29bc5b48b6319660e146258c9b157e3af45e38ae5146a28dc62d8cdb18523cec6118e550b4616e425e8d2f16f63ddc240821e93fb326c55f88d915ca151c7c189fd1d8330245754e8994de2dc41118a2d15263a1a5b6ca6f14e636cc5b88b6d147228cc5148daa9e0f15645258e6293fb26cc64d8abf11b23b1427e8e709de7092c5378a39146629cc5ae8ef31b662db45b88a291b553bce53786151de529be4d98ae50a8e326c55f88d919660e146258c63147229bc51a8ab713fa3c1c5c18e8918b62c947388b8b1d823bb45468f6d19c226cc64d8ec11dda2f645278f0719660e146258e8918b62adc5928b83157e23644fe8a8f0e8e304c5dc8bf5191e2b942a38f6d09e63cfc6214ce199c2092c30f8bbf09fa30245ac8ae6951b26cc7608eed19362afc46c8ab713fa2e0c7838cb3070a312c7448c5b17c236741eb8a8c9d8326cc64d8abf156e3c1c659838518963a2462d8b25170623644fe8cef17862fd46478d9f066e39c46318a95177e279c5808cff16f22b942a384fd1812107c5b68a8f149e3af45e38a39146628dc5148a2b1caa38e47b68b591b553a2674486c71dd93a264d98c9b18c62afc55b8cef17862a545df8a8f1ec22e0c7838bf5191e367c52789fd10d632cc1c28a2901723a2467f87c11d823c4441a8c3e99c3293c6708c2d19d13a265b68a33146e2de42d38e891d16385c7138c8911d630ba580cb35160130fe7be89f897c32c944d38e6e9d8326cc64d8f6118c62afc55b8cef17862a545df8f0717ea323c6cf89fd066e21ac6598385189634f46a9844d13ca33fc6768ba91d822f846214f079366326c55f8ab71e0e3bb46778bc3187e2a8c6318a95177e2dac5198a8f149e28dc50a8ddb0902019c71c82db18523af45e38e55143a33546ce89fd10d628e45c18a291e2236ac0428de3058e2d6c7308ce6987f26cc64d8c63157e2adc7838eed19de2f0c54a8bbf074228dc5478a33149e2dac50a8e390fb209fc6148ebd178e395466a89fd10d6236465983851d0e2e0c5bc8b9b1e222e842d687c1187e30945928d0e9e23168c78887571aa53c1e4d98b6b14662a3c5278a37142a376c28e8c291d7a38e46ce8d9b19362adc55f812f14e62f643a386f719c22ee46d98ba91d0e0f5c45a8b5313f2378c7838b2b15d626947354cd599aa26cc64d8c291b3a366c55b8abf1d7a2f1c72a8cfd017202144fc8835174933563638eec9eb70e9c6bb4b3196623d6a546cd9b13f127f64d98c9b156e2b944fe8a8d14ae296466a8cdb159632d44fc4a8d936627f465983851896326c5468c5b156e318c73f8a95177e20fc3638eec951b26cc64d8ab718c639fc54a8bbf107e3bb43638a8c996b2ca464d8abf025e269415a8e6a951b))) (q (ReplayFast.packedGroup 6 0x241c5ed8ebf16162be44b38cfd0bb6296c5c38f43070a312c6038f43070a312c4d28f951c32310c2e489c1196e39aa70ccf951c962afc7708c251f2622d47244c0799f632ec70c8c0692cf296c5c38f43070a312c6288547194a30d467a8ad51bc63b3c65c8c2912ce392c55f8ee101721b1c6fc8e4892cf316c4d189669d7f296c6dd89fb120e32bc5ed8f43070a312c6288547194a30d467a8ebf0bb6378c05c8f43070a312c5b08c8f188617246fe812b1cf52d8652d8c1117ea2ff467d8c2916c2388a75fca5b120e3afc4b08f43070a312c6288c2519b632ec6218bfd098217246f4812b19fa39ee67d89a51cd639ec58e8dec99fb17c43458cfc9b77296c4fd890712c23d0c1c28c4b1c962afc770849915ea26f41a28dbb1c4a3afc7a68a5b120e0d144b089fb15ea38945938af30ade3d0c1c28c4b1c962afc7708e5918563acc5c18d5112f202e43638dbf1c92222c6fc8c431df93d366128c5b1976310c6148a4f1e9a17244d28ea519f62cdc1eb8bbb158e3922712ca5b120e30644fd8af512c20d14579856f1c4a392c55f8c5f195e382c7a18385189631442a38ca50932293c74a8a5b13f6241c60c8f43070a312c64e8d3b14b6241c64e8f43070a312c6288547194a293c60c8af512c20d1457987ff0ade392c55f8ee11e962ef477f8c5919722f1c67d83d7170632447244f4b9646126466c8f4b16661c8c7ad4d3b9886323c77e8cfb1a92383a74ace951de234ec5af8e9d180934ee62c8aeb17ea0f944888c8f1a76310c5db8c0b162e2d8c67183a719b1302e7a18385189631442a38e631706302a74acf43070a312c5278907068a26f424c8c2518b6310c5758e9d1dfe336459987231d2927ee52d812d1e860e146258c510a8e32944fd8bc71972293c4a68a8f1852241c5ed8b391a7231bc57a8c191afe316475f8c5b1de22ee43f48c7103ba2c9c6e987d904fe3bf45c989611c16392c55f8ee1136a0d146698af307ca24442b78d3b1802338c5d086c7190639241798283173637aa75fc96115fe30ac5968ebf13463b744db83451c893e765098f9c93f72f6c59c812d19f6284c52c8f9c938b27144d189fa98df296c0968f43070a312c6288547194a30d467a8de319f6284c52c8f9c9a73296c59c812d120e2f6c60c8f43070a312c6288547194a30d47258abf1dc2050445a8e4919fa33ec5e38cb918523e244f68d391e860e146258c510a8e329462c8499165a31bc68289a3051a3c1c7b68a0f159d34e62ed8c5a99fb284c52c870f13b92ce652d8b39025a2534483896115fe30647a18385189631442a38ca5185612645278cfd1706241c4d28f9512c22bfc7258abf1dc230ac69c8ab3125a13a47248ca91d7a2c1c5858e4499fb33f462d8b2d193a269c7418d7f18b232e45578cd91e962f844de8f8c9d07296c4838c9d1e860e146258c510a8e329461a840f1d9e307465ecf8918b139167228e8e9d7b253456c8ebd0fd2374c7258abf093239ac62f82b5056632f466c8f090a0a36ca654c4e9125a258457f8c2b02563a0c6544b39920e392c55f8ee116723e544d286c7170627fa59ccc19129a295c67e8bf5191e367c50e8b931672296c4a68ef114ae2a3c0968bb903ba38145ee87e918e20b145ed8e0b183214744838af51e860e146258c510a8e32947258a1514c63e7462c8cb9178e33ec5db84e517be2e5c07d8e9b142a25847a183851c2637a467f8b8f10fa375274dc43d120a34aa5efcca7021208dc2c18d851b0e139c6418d2708422804444848f165e26d41578e2d19a52ce652b8ef1171a2a3c7a1838518962ce46218bdf129a04b45cb8bb90a3a077474d8a15145a37525efca5b14ae3bc47a18385189631442a38ca51b3e310c653894d025a04245ef87e903ba31c474d8c831a4e1cb4239899496732ce47a949ff95663922711ca5b1972295c7788e6314da28c456a8f8b176d34ee1d98157111133f65758d7f8ace35fa74dca5b1de23d0c1c28c4b18a2151c6528e4b0b32334c74d8c5919f937e64838b9d1f2a33ea783c28d1b8b39646158eb318de371444284e912f23c1c6fc85a3083e34ec7118e6c9b8b31bc596896115fe30ac7c68e6d083e25e46e24f07824a03d469d89e91cd937164b08aff1cb230ac7598df91b7e3aac6e24dd3929a374a7c2ca5b1f093ade24c8dd119b138ee5288b5f169238ec52d856714a230cc75b8a5116be2dac5a48653190a00347948f071bc228545fd4eb79d6e3bfc4ff891910863ea46694e3b866a3bfc48c88431c762dac5448a83142a309a71dca5b06523ca450f8b6b1b5e317c71d8f451b662b345b88a29160636b2783cb6b14523c1a794c5af1e513c1e642800d0ca62dc478382311bb9261e46c81ff0f7239c44c38d4e979f294c5e78f9c9df32d3c72d4da9949e2d2427985ff1b52303c35689dc9a2f296c2728c1c99bb2e0c66e4e75934e39d24c4cafb12ba26225cecb9d19f53af65278bd093ef296c4fb4cbf920e287c7568a21197d32ce52d8b25134e26046854c9b94b62b82572ca9715362efc5dd4a6f85e62cf2660cf311d92330476f4b6d952a2f0a7bcca8f0be22ee252dca5b1ef22db46098c8514de2b942a38c9b194a2afc33e8cb3070a3af46668d171df2296c59089a31936293c5b68e35157e236451a8a371b3a2db46098c9b14de33345f48f791c66) (q (ReplayFast.packedGroup 6 0x2f9457d832d1dbe276c6614975952a25d26daca8504ce36d24fbcc4b15820e142818f309e33392c7da8e491e62328c1c28f3f1e312e7e3878b9e9a2704b44e48d131f3930965de8b0d161632c2608ccdb1c1d2e464fd8b909b3f367c7daccd91f6a2e2c6088c2513ee323c4e2870f170639944d18eb51c1d3ed65c18a5b184a3ed460889f7191e27146658993147a2a2461b89d913463e9470749d999b2392c4b08aff128a250c5968dc3183e39bc73289d90386274c4bc8dbc947b296c6088c251f6a27dc6478ccb147a29346118c7d1bda2ff46dc8e0f17da17c47cc4db9929a2bd46dc4ded858e30426dccded1b712fb65ac8bec95cb2b946e68ee098fb296c4a682150d16383c5fe8db915ea37b2665cc11184a3ed464789f716d6296c5fa8c29183a332c1638bfc938b296c59182c717f92bb666c8aec99972bd466589c51c1d309661280b91823304463e8a5b1f6a3bf467d8b83191e3a5c66c8a5b13f6392c5c18fb51dfa33ec4d38b2d12ba323c4fb8aff18222d245248f890ca628745b58a151c7a296c4fd8fb513ee30447c48c8f1dfa33ec4ae8b83134e3eec3298a1d16d62d245248a1517f622d460c82c5164a38c44cb8d31186203ec7988e49070a3b846518ccd03763282718c9fb19b2296c7258bbd164a2c2c5868fb513ee30447c48c8515fe323c77e8cfb12ba2e0c4d38fbb0ca638c45d08b6b1692292450a8bfb116a2d945968943170230dc7368e430bbe047c63d8bf5185230746358ea713f62ef455484e9110a34c46ca898d1a993a9e6e189931d4e376c7248d9515263b844ed8bc29c7b39944cb8d3109d2370c4c98e3c9d2f383c7cb8e9698fb176c6124e3194b627dc6088f89190a1d8c40a8b651dfa33ec4d38b83143a296c66c8c8f13ee2d0c6b785fb18462c6c7188e649c8733647328e6d164a328c724831109de3b1a4bec97d177130467da8c8f068a3a727dacfb514b6323c6084ca3956e328c55b89d51c862d52651cca3152e3b8254aca5b12e227b263fcbd911a6363a742c547194a3cce52d8c1d186a31644f68cfb0e1e32fc5cf8ac8997f2a5c54d89ce961f20d4483895d161e32fc4de8c9e961f2ef47258a5b120e2ecc5878cef1eca36ac76b8edf1e662a945518e8518fe26945df814d152a3c9463e8bbd1552241c7b288350dfa3c442d18f47174218946598c5113d6312c5fc8141025a0a0c5f98c550fb21c845384cb399b632cc7074c7d983a30a462c8bf518b63e2466d8bf90ca631f44f54a95977a296c5548e85134a269c5518aa5152a2a5c5d98907106a053434b8f251d9230d47b28a611d9e3b545fe8ad50dfa318466d8cb918c6314462c8bbf17f23c442d18f47168e27ac09682831ace13cc6328f14961f3cfc7254a6195b22bd45304e85997e392c742890712f220d44ae8945128636dc58789bd1dca327c7514cbf868a241a742c9fb106a241c4ae897e9b57336423b8be0996732cc5b2881516922d0c50f8b6b0ec636ac6b785fb1d0932ce6428f889c872a6c7704eb594b628545b58fa71f49313e5478c4e9477222451d85aa9b9b318c794cb6d177d3a9e725800d13263a9c6ed8a931b66275c7948eb51b99379e53583e5151e379c6c64eb794b6288450f8dd8993f374464f4de78d2e1c146d94e9d94b6392c6088bfd1bee33ea6e2ce4b14b6241c65c8ad515ea36da64bc3371c952aa64358e4a9ac316447254bbd84f2392a6e8c3f91c953bc60688e4a99b3236472549f58be6392a4a6c12f1c952b660ff8e4a93f719f47254abf88be3e72725ce4b157e3b8424c8a8f13f60b145278ad91c9225344fa8cd91de237445de8d611a422aa464b4dd19e860e146258dd1191e37146214dd19de2392c55f8dd113f60b147078e9d1eba317a778ca5b093225344fa8cd91de22ecc7258abf1dc22b647248f43070a312c09685f11bce296c2f8812d093225344fa8cd91de22ecc7258abf1dc22b647248f43070a312c6288547194a30d467a8d9b191e336c6218eb70e4616b42608e43120e32cc65f4de798222fd467d8c291bce32ac57f8c2b129a27d47258abf1dc22b6472484c11d6d30ae6218c25165a2c944d38c2b1cdd2536527894d1db2392c55f8ee115b239246e88f43070a312c74e8bbd148137467258abf1dc237447248ad98e8e2b644fd82c5151e392c55f8a4f1b260f9462f4dd193f60b145478f43070a312c6e88a4f129a3b645de8c43191e391c5fa85f11852364c563826719a1391e52d8e47191e3bf45fa8cfb18523e525decbbd030e3ada76cca4f13f60b145478e4b157e36341f28c5e9f2b26946f38f94929b27ec1628a8f129a04b45dc4f959f2a2aca6e8ca5b093227d466c8ef11e860e146258dc51ba212644fa8cd9056a2f226e8cc251976310c65584c11ba137164fd82c51c962afc4a6812d1eba317a615c45b1856371476c4c2b88b604946158f6693f7296c5708a5b18323d0c1c28c4b18a2151c6528c3519ea27ec6dd8ebf149e352452d8f43070a312c6288ebf149e27ec5ed8c1919fa3acc7a18385189631442a38ca519793ace65c8bc719f63acc74e8b6518093ace7078c8f18863acc2ed8cda9a932b545fe8de31972323c62c8c431a923a746028cfb1a523ace483896115fe30ac7598b2d1d06269c7dd86130ce224147898e9f1c362c2c6868c1f137e37ba75fcdbb13f6) (ReplayFast.packedGroup 6 0x29d27b9cf8b1f0a2edc65c8bc7186633ec67189c11f6a05045a18ebb1dae39241c28a47194e177c4a78f72983f32e45e38c3319f6338c5db8c1f1f1632e45e38bb7186633ec6718ba918a20d6445a8a471c922a446514c1f93823ed255ecf85120e32e45e38cfb12ba26f455e4ce3934e26946714a9193b632e45e38cfb15222f862078be1183e008c5724a4799722f1c6198cfb176e27ec37e8aeb18b6269c721898b17212a4666d8e6b1c1d2d2e5a58a91148d353e65f8c6098670b1c7c54ce398b62baa7c5cbb719722f1c62885471f0a241c56a8f8b15ea338c5758c5b16461ee45268f750e1e3ed42a6845f157e192c49b81ab186631046a78c511f1632e45e38ad5176e29347c289071eea3ed455f801518e2192c6ff8c33126e1c3c7308f85157e06ac620801518e2192c61989370e1e32e45e3830b1f523e742cc89c9129139867308f850a9a1c3c7b48f85140e2dfc48389871a3e2e844b08f7512963ed45c78da4930f3e144838af518a2151c5758c5b18121ee458f4e619cc225242cc8f9c9a9f353c4c38b7f097a2ecc7b48c0906163ea44a48a911a7d398654d8e611f553e765d0845f1f0a15346d28d6905661ddc6ef4ce398a23e2c7c2890719722b5457a8bb7164e338c7c289071eea3ed47c2845f120e25844a58b8f174229343878da51f3a2824159864b002a30cc6388fa919061ddc6694f8b99722b545db8bc71f0a241c67d8f8b1b1230426d2ca4d0a9a117c6d28abe9a3f2bd45938d7893b72ca45928c109dd3323c64b8f61197e2b2478d8bcd0ca630641628ee8991f32fc6478d1913b63ac46308c631be62a3c62e8d4716c63d8452b83e515ba33246c68ba1139e2efc28e8edb17462e0c04d8f31077227824edc9db16c63cfc76449db98ba2a3c4ed8ba115bb351c65f8ac91ec2295c1f28cc91b1a273c3f48b71189a2b724edcc5d13b6323c62c8ca50a8e3144778ca8f1a8e32fc5648f6114ae0f946648d8d139e14746098edb1e12169c629cf31177a2fe2647cea1191e2c347774c8f997e2b242e48c8f194a151c6288f6118a6317477b8951030e2d8c5fc8b191de23cc41dc8d1f1a6a2e844ab8add1e5a001a647ca57186a3a847588c8f1d5e2c9c4da8eef16262c6459b8edf14ee3cc44458ad8991f323c58685c912a1323e61a8cf51b363a844838f910b9239ac4d2825b1b63288450f8db093b73e1465c89071eea29b456a4c4393d6151a766c547194a30d2768c747151e1d6c6a38ed119ca273c264840914bd3bc665f8ac90e8e2a3c3ad8d4716ea199c56e8ed109923c7c4e74d47997e0f0c5644d278d2e1c144e74bb987862a3c5dc8d8d0aa6230452f8de0988f04247908c471a4d2cd657d8b351a8d325e65f8c969d8732fc35a8ac89ec332fc7b0814d010e3b0c6304dcf868a3d0264bc24715913d2665f816b159139f660f8ae49417241c23989eb0a8e329461a8815042a3a7450584731f6a312c1c28cbf120e08544f58547194a30d440a8e7d18c23d845648a51120e29ac4b08db716263d045d48f49066a2f345d58aa09417336c4b08f1d920e33d440a89451b6e2c2c57a8f1d19323b3a506ca0d14160e92788ccbf1592304c4e4c6b513912e76547812d1c562ee266cc5c91a31337665f8ac91e1214144e74a69848e29a273eced5152a37dc67d494d929a255c73e4987930e392a56ccad919b939d666c8e749313262472549fb93f62e72554caa91e21260e554898297c333645f0498199b22602580cc9716013d0e7a18dcf1766008c6648cda986327ec6184b45968a392a598cb311c95277e64b89de9dc727ec7714ab393f62aca53bca5b14ed307652d8c1c9ddf3bbc7254ae194b62b827c8ca5b1f21342e52d8d0a9ebf296c60e4dc794b6371a4b1ca5b12c52e565548b949dcb3b947254eaf94b63aba7aacf551c95252e4a58e4a977b2ef47af4f65977a3d92750cea11c953d067a08e4a93e727cc7254ef79dee392a79fcf3f1c953b4e52d8ed29cd325347344c6994b631a24a8c9511c95326666c89fb19313c0e7818e4a9b1336247254fa399b23e8a6adc94d1ab53e4e4fd8f9298f3296c63c4af193f62bc24e0c9fb138137de6fb8e4a93db296c4f64c9595b232527ddc9fb1f752c7e56c8b1e982f305c7254f759eea392a6c0c9fb1b013e0e66c8f829e5b296c7964f6b93f63daa7b6ccd91ed933be6778e4a9d032b647404ba5974a392a785c94d1e15385652d8e149c53296c7144db79b6e392a77acef51c953a4e7498e4a9df73bec7254cff99fe367a60fccd9183d3ac652d8eb0976f296c5db4d1f9de2347a4a4c9491d9936be52d8dae99a7296c6694ddf94b6377a53aca5b14e9369e52d8da6994f329c6cf4fb598863ed26ecca5b1bb1319e52d8c669973296c65c4cf594b633d2767ca5b1d9d338e56c8ce29987373c7254dc39b86392a4bfc9fb12fd278655489e098a7253473e4e79929a39e2738ccd91ce139be66c8e6e9cdb33647364d7d93f635f2735c94d1cd535e656c8d789aef325c6bb4e6799b2399a732ccd91cc937466e8847a93eb27d46294d0993ea3422676cc9719d932c65de8cb09aa72aa46a94d5195b235426a7cad91a9d352e5548d4a9a8f2ef46a34d23977a348a6a2cc971a89350e64b8d429a7b2aa469e4d379de234da69acef11a6934ae4fd8d2a97cb2ef462889eb17f2)))) (q (q (ReplayFast.packedGroup 6 0x327e53d8961098226f464f4a7b92c63d7c6478f251d6229ec68c4f5f98ba32fc5648a551a4e3d7c62e8cbf1592210c60c8f1a9ebf0b147af8bb90ca53d7e4218f1a92c73e2c6148963186a33d46cd89071f2225bc6cc8eb11a9e3d7c77489bd030e3cbc7af8b67151e3082797cc590b923bbc53d8f2f1dee2c3458c8c5b195a39ac3c18bf9133e30245c88b5d1c1d3cbe7978e4a9c1f33345e34e8199ea366c4838f9112de3a046cc4b919742258c61a8cf51b36241c7c8896f1b323d7c333811f1e623abc740cdc701d23a024b1cf8b151e3d7c7508c591eea258c610ca55192e32fc5648d2718413d7e79f8ec898c333d44f1496f92de371a5f2c66717ca241c5704aab99622bdc7574bb7949e194c60c8be314be0b145db4a7b8b922f2272ecafb034e2cec6584e5b9cb629ec72e4ebb9dea2fe26fbcc510a8e329461a8cf49973292c5af883719f12f1e6a38cbf1aae19442648c1317722b22536c83f15c930a66148f8b9f1629b45e34f8597f23ed25e3cbc71f0a241c65c8ad51bee3e141a28906978f32e45e38cfb01723e2a74ec0e91d393e2e65c8f85120e3e2c56a8af512c23aec6db4989997e2b244c48f5c9d773e141a289069f170b1c7c58c4b070a3aec76b8abb116a3cc45558c6113d63e144838cb9178e33ec7af8b9113f6336c7078de71752210c64e8ca29bcf3e2460c82c5190a29246258385151e379c6758b0f194526261a28ba907863d045998ca298c332e45e38c61058e33ea630cebb1f16312c1c28a8f1f0a241c4b08cbf18c2262411e8f5f17f2305c4bf8b13133e25446f98c5d17520f946668b751d222862555cf8b19722f1c5558cfb1f0a312c1c28cbf15920acc75d8ed7120e32e41a28df715aa05046e78ca30ae62da42ef8b4319723e1448383451bee22d456a4b439e622d0c6b583e305a630f46eb8bd51ade28b44718c5518e635c45fc883b1779373e6e78f851972241c1a28df715aa05041598ebb18960e1476b8cbf18e235946268c711f0a05041598ebb1dae241c39c8cc3194615cc6808d4114453596798812d1aca25746514dcf8fd23e1465c8907068a37dc56a8ebb18960e1465f8c611666373c5d48c8b07ca31fa645cc4b070a32fc7c289071d763cc44e58f65161e322a6b2c5730bbe3592661cb331b9e2ea44698d64966f26f459b85dd19853a7665f89cb010a2b9441f8aa895573e14483834519720b1c56a89611295314e62583851742113c2928c5292bb2c3c4e58f6519173b7c6458bf8993b2ccc6e74f8b9f16327465c895d15562b5474e8cb91f1632744ae8aab15aa2f1c7c2890715ae33ec1a28df69d3b3a747da4aab9c923aec76b8385170e32e45e382c719f62aac7da8f8519722f1c1638cfb142a2d247c4865314922dac5fd8f5f0dfa3b8c703843d194d331e141812d198d2aae7c28b931556392a4aec95d1f6a3e144838cb9116a3dd456a495d9f163e1465c8bc7120e2b5c67d895d116a0d146e24c9d997232744c28f85120e26347c58f8508e632743fe890715ea314465c8bc71a2e0f5c64e4d1799f63c0c68b8df7183a336c5c7892d174a2c7c5d08c230ace13cc5ac8c80931b3dd47da4985916a2b5274ecf851eea241a56bc70f15ad2ede6da8d8c993b32747c58f85120e32e45db82c70e1e2b5c56a8f751f692ede7c58f850ace28745db890718a232e45e38cfb106a2e4466d8e9d1f0a3e2460c898517660b145478ceb157526167c28a1d168620d45db86fd120e25847718f851f1232143b18335102a2d9437e8567120e26144c5898d172a354c6db8ba1160a2c2c6b78a070bf6308c6848baf1576091c1f28e089d3b2b5474e8f7514c22e945c78fb519462e842398b670f8a04b46404b918dfa269c77d8b9115ca262c1888e6c95af159c5098ad7169e08542b38a491da62afa64ecf8b18a2327466d8cb9178e28746198a271f6a33ec5db8f85120e29242b38cf11f1628745138fb518320b144e48eea99e333c44ac8ad518462bd42728b1e944f30cc52a8f31070a3e144838cb9178e33ec5db8a8f1eea305c260823d15aa2c4c5b28815144e30645c182c51a5610f465383071e422ea47a04c339f0a241c65c82c715aa30cc2b38a1114a608545b58ed3157d30ce7ba8fb49da72d2449b8bfb1da532767c58a1d1e620e1465c8bc7193a0b1c67d89a7186629245a48f8516ca2054513865316d632e45e38bb714562fec4e08af11f6a381c6534c9d99722f1c7c2890715aa32747ba8cfb1f6a284c22f84f3179d30ce2078f5e9f1728747c58f85176e32e45e38c3319f6338c6288547157a360465c8bc7186633ec6718bb718a22f847c58f85176e32e45e38c3319f6241c67189c11f6a05044ae85df116a307c4fd897f1e622aec07d8385151e31246534c1f9f162edc65c8bc7186633ec7c28ce313823ed42ef8b690282307c5a18c510a8e2bac62d840f1cea2bc460485fb0616253a5f0cca313b62f8466d82b51c1d2af655e8aeb18b6103c73a8af118122d6c2fd830b116a3dca55eccb9178e27ec45a8e489b033e2c7c28bb719722f1c6198cfb120e338c4e08fb50282360460f8b4318a2151c55e8aeb18b6103c73a8af118122d6c2fd830b116a37fc65c8bc7186633ec6718bb718a22ec45488a471c9137fe7b98ca30bbe253e6b78763060a31944a789b51ad6329c1598385197e) (q (ReplayFast.packedGroup 6 0x2ddc59e4d57997e2b246728d570a0a2dc44e74bab94f235fc6304bcd9ec22f345af89cf17563c9a72ecb651e4d2aae59d8e5d155536462928ba118a62fe47578b3b1b2224cc57b8cb0959b2d8c38a8acd179635626c8cd471ec22e8c4d587371dbe2a4c5b88d90950332fc5648e2b1ec22a3c0968b73139e2dc4540812d0ca213246098c6514de363c53f8d62950333945408a7d1b1e14743f48a6f13512a2e5458315190a30645f182c51b1a25cc6da8b770aa63a1a621c94318960e146478c431289250e4a28c510a8d25164b68ca5186925b64b689451b8d26764ce8547156a312c1c28c8f13d526764b78ca518692ad655a8a5b133925be4a1896e9ec32ecc7b08de51396349c7648b0f18523cc46c58ec3135626bc65f8ac9149e2cd45998ca51e4a151c5928c5117f21f0469189bb1aed2cd661a8eb112ea2a5459a8bf918b636ac6898cfa966b1f0459a4d8b935626bc6478fb513d62fe42a387c1166a329461a8eb0961f323c5878ca50a8e27ac6288de51e622ecc7b08f251b56272c4d889ab12e232fc547812d05062b246e889c915c20b126e8c90712c23b0c4de834513e637446c58c4713ed2c3e4e589711bca3cc461a8eb112ea2c3c4f98f329397353c65f8ccd1d92379479889cb1dbe3b5c57289dd154a2a8c7b08bb313b630d46528f250a8e2c9462889e517f2323c61a8ca50a8e359c4f549db93b6325c5c38a4f1a9e32fc6668ec91bca3cc44e58edf1dae2b945528f611766323c7428c5113d626245878bf3197e3cc44e58ae51a163a745548c610f82331a6a5ce9d1a15279622687c1160227946a54cc797f2239c53c8b65198d3a166148ec917ea151c66d8ca5164a36ac7c88e71083e3a146854f91851a3ccc68549db9f1630a46a78ccd1d923d845d98bf513b632fc6a78ccd1d92379479889cb1dbe2a945518ed715ca3d845d98c8f18a227ac7c88c351a323c9459489a315da279c5808d6717f13e467c58d4f199a3b246f28f311ec22ecc4c48b0f1b563c9462c8bf31f21276e2a38cdb13b62e0c7b64d6785062d1c7888d6697e71bf46854f91934a2aca4c4cc8f13d63b0c5278cbf1a9e33347648de51e623b5c4c48e9d13da342c67d8d131591262664789eb025a33d46cd8ec318a2353c65f8ccd1d92379479889cb1dbe3b5c57289dd154a2a8c4c48f9118c236c41778bf317f211343e08b8313c12fce1418bf30fe22f5c6b44989991e27ac7618c51149e32fc6a78ccd1d92379479889cb1dbe2a945518ed7120e3d945fc89890fb22fcc6f18cfb1a262b224c4c12d182626224eecaa515462a4c6668ec91bca3cc47b08bb31732140c4ee8f8b1e62140c7648c8f058a3064274892d15823b2465f8f3113962db449687bb09d207747028bdd0a3a2f541628c191e6220d45cc8c8f149e326c61a8ca51e4a151c5928c5113d62f6c7618cfb16663a4c15a8d1918763ce47298ae309fa39c264dcf8b149e24b42748bd51832323c64d8cf51b3624b43dd8e1118323cc441a8b9917b6284c79889071eca2fe450e8c291f16323c5fa8b831aaa2fcc7c489eb0a8e336c4ed8f6c993731447da85471d8632945998e93056a31646bf8c9a95832b046288fb50a8e3b0c6528b331d26293c15a8c591afe326a4eec9dd1e4230a47c58c8f17ea2ea464b8ec313d6151c66d89db194a3db462c84a7134633b44f38aec93bb32fc6478ac11f6a3b0c7ae8ac894273e446d84bdb8b06293c5ed8e0b142602744ee8ae1120e28045018f651b6e28ec6c38d8517f22bf451884e713e22cba6f2cde517b2353a647cc8f07723cc44b18de51771258e4b18d471dd1258e4b18ca50a8e314464781c515822e6465f8a7b151e304c29b851d1ebe258c652854718a2323c0e28ac107723cc465f8f1f1b661f8c79b866718b929ee6c780c515913d7e64783b91e62100465f8f5f12c632942a38c5117f229ec5478ee917623d544eb89c714462f9428e87e9198231345d18ac916763bdc7778d010832346477a8aaa97cb258c652854718a22fe453d8cbf1dd2351c5dc8a8f191e07145608e21018a2b227aac963194a151c6288bf914f63d5476b8be515c93d564b18ca50a8e31445fc8a7b12c632942a38c5117f23d5464781c515820ee47988cbf151e2ee47748edf1a8e3c246098d15159129ee6478401135e26ac53d8d2312c22bec5a24c8f92c63d7c6478f25194a151c6288c9f1dae2e4c7008ae51d1a260c64f8ee91c023b7c5b88e8d1dae2b945c98cbf1a8e2ee454789631ebe323c7928ca50a8e31446258a190992169c74c4a199432169c52f8e8b0a3a389c6448ac9030e34547288ac11742209437a8c551aa6082414681451d9e336469b498397f2217c276844d184a348c4f08d4b130625a410c89e901be399c4e1899b1332131c6e8895b12ed38065c98e0112c632942a38c5117263d545fc8c9f13aa288c65f8ee91a8e2ee45478667159223046a08c151c41380659b8f309727327c6a789631ebe323c7928ec51d1a27545c94be593aa2e4e5118d4f12c63d7c6478f251d8a3cc47748d4717722a3c76b8ca50a8e2e4c55d88c11c420b143f48c4d1a822e845f24e8d9e62327c76b8edf157626d47748b711a8e2ee45478b930e8e3a342048a771e12380451f8e2f182638dc68a8e21150e29f43988b6f1da13ba679f8ec89773353c6668f3f1d91) (ReplayFast.packedGroup 6 0x32945118ec912da31645948bf51aee336c4d18e789daf3e2c4b68c8f1d0e27ac2a38ca518b2288c15a8ec89aef35dc7c58c8f1d0e27ac2a38ca512da316476b8c3519ea366c5118ec91652310c73c89a51b623d84536817b1e613d867c58ed71d0e310c64789eb0a8e329461a8cf51b3625b462c8a231d922ca473c89a51b6217c45278a8f1f6a3d8455d8b331dee3d041f28bf90dfe364c5988c1316f23b7a6bbca231d9232744834e879d0e3e2c4b68d7718b232942a38c51197e2b245d08ec3025a320c0618c411391320e4838c8305063aea743cae1058a32fc4e48ac896f32de42d38e869aef288c7648cbf1592272416289f3120e2b825d0cf8b1742288c764896d166635dc62c8d19194a151c6288c4b18aa3e2c4b68d7718b232942a38c51189634645d08a231d9233bc7b28f8b14463b24677896d1aee3164652854718a232fc56489c90a3a34647b082830fe23c345d3812d151e288c7648971135626c475889751daa29846e84f0d9e1a3b7a7b2cbf9089a3d944998c251d622aac76b88f914da2c045724c559e62120c39c837b18aa2fe44998c3915563b5c1ee8e2b15ca1b1c2ec8f2502d2350a786cb791e1935de5118ec916662e8459482b513e635dc77b89ad1852288c7648b33056a3d0437f8ef716522e846bb89df1a8a27cc4de8ec3151e2fd4241837b17f233fc6288c7918aa151c6a78ed70d86318c5728c09177e008c7a18b5718b526b67988a6d1dae26b44d78c79176a312c5fc894d0fe2157479a8c550c8a35846cb4e2b9f16288c764896d164a2ca462c86c71e4929b65118ec9122e29b2580cb010bb23152511cc29197e2b245118e2b1e4a30d46478bf519b627ac62d8f851e622a0452783e50bbe3642715cf8b185225b46478cbf1ec22d8c715899d18863ed44f58547194a30d462c8cf51b36292c5478d4719922b2456e89cf07ca2e845b88d8d1de22b34162851d0fd236646048caf1db6313458e87831cc62e8c2d38d5917162fe45d789f5167624cc5828cb09c572a047158b631ec22a3c0968bef0a3a34cc6648ab1139d34ce7b08a81151e04b45f782c5195e304c65f8b711a6636ca7c2cc291f0a288c5fa8c8f197e3b444f58cdb16c62b245478d470e8e2dcc52b8f23139d3b467158f85197e2b247b08a8f1da13e167c5896d191e2e84167875d089e3e144ce8c431f6a27ac625854718aa329461a8c5919ea366c7578c8f1dea3e12757ceaf1b322c9c57b86451af1288e5118aed059e3372576caed13462644737896f1446323c5e489bd137226ec66e8ba11f0a2aac77a807d1d5e371c57b89b299bb288c65f8d47151e3d845648ed19da2337453e8c131c413e16333844f1f092bb67c58a2312da323c5768c589cdf288c6478c3515db32942a389eb089e2a02511ccbf1a8e25b46478f31144630d468c8ca513462c842a38aed18a227ac5c5812d1cde2b2452783e51eba0b147058ae31502314c7348f2c9c17382c7068b5d0c42285c5ff8e149cdf241c6478a23186a32942a389eb18a2314c5404a239e6232fc6a38f61191e288c4838e6f1d8a19646a78b1b152a29647bc82c70fd23b546268af50e1e2eb42a68d51192a3ed45d08c4b19ca31542148ac8952b3cc47378ec51a9e2a5432c8cfb134e2aca737ca231cde3cc44b88ab91dae275c59b8ae49cdf2c6c5c18f8b197e351c4b68c8f1cde3db44cf89a70a8e27ac4f68d1315912c6e7c58cbf1a8e3d844b68c8f16422c6c62c8ae3194a151c4f58a4f06162e7456487e907ca0acc38a8e2c9a27344c67d4a239e6225d46a78ed71d8a342c55c89d7166e2b924ebcd4f1d8a3d844eb841f1552288c7388ba116e2293c58b8bc692db3d844b68c8d18522f345fa8c8f1e9227ac66d854714aa325c7b0896d17a20b1460c8ca51e72302458d8c35197e26d47498ac9137620dc72e8f27181e2d4c5058a7712ea318476f80231a161ee45e54e93991e3d2452a8c971ec225b45e8851d17aa0b147058c191f6a32fc4de8b331dee32745648e9317f2241c41b8f2707ca2e3c2718b5116a628346ba8a1b1bb132366468ec89e9325b47a48f6114aa2f445f88b771e9232fc607883715912dde2ff84731ec2239c75b8b769f0313946854f6f8ffa0dec2718f6e92db325c7b0896d18320b147c08c291e622f345fa8c8f13d6336c4be8b8708ee30a464789eb0a8e329461a8bcd17ea336c7da8f31149225b460c82c5173232143288f61170e269c6d58c311cda39bc764898b162e2c8c6ab8ecf1742047c72b8d3c92fb25b460c82c51ec229247988cbf082e3b14547897d1d92154c5db4b87970e29244b68c19058a3d847bc4b878a8e329461a8bcd1e6225b43298f61170e33ec54a8d4f1dae2cdc5e18ae507422a4c76d8e8492db30a47988bcd170e2fd46478f3912da2df46838f7f13d6151c66d8ca5181230d47c88b1b12ea353c6858ec5179525b65248c8f197e25b461a8ca50a8e27ac6bf8a7917563d8475b8b769757303c41b8ac892db30a479c8a491e622f345fa8c8f12da29247988d7f175625d46a78ed71a963b2478d8df292db27ac2a38cdb18122c6c4b689070ace258460783451e3925b667a8d9b12da36c44ba89a708ee3bec73e8ed69797070c7384f7f949232fc2ff8c0f106e2b225cccf6117323dfa5bbc8af0a3a3e0459f4bcd997e2b2464b8bcc967b))) (q (q (ReplayFast.packedGroup 5 0x316c62789931b8626fc5e18f290742297c20f8b831c85357e6af8fb4990b2dac62d8d8918b23e24642876316922854524865317f622d440a8b65186a3bac1dc8c8f19d6269c5478cfb13da0a3460c8bb31bc22aa46a98d3d131e17747388b251d8d33ae6c48c591f122924483865312c22dac5968b49189e264c7724c1998320b146758a8b1b5d3eee4838b831f75357e5248a15151e357c279812d181e385c60c89b51b5d362662d890718a2151c6348ca5186a31646c48c5b171a28744838c510a8e329461a8ef514463c0c7ba8af519f63ed44f684730f722c7c60489590ca6321460c8dd717aa03fc1f18f171aa936266f18ecf1b1233ea596cb2d18b52e365c68c5b98b632ec2ed8c5b197602e45a58c4b1b352d2e5108a1f18b62b6c5a58c61134a3ab262dcc5b1696241c5258ea11f69292e52580b913e62ec47a78b6293e7176c48389f31dea288c1418c510a8e31a46518ca5186a252c4e486b51bc63b3c3f489fb1ede39225b1ca4b0ae62d8c4838ef5144621f45a382830a4a2dd45e94a4b9496241c5af812d151e2a5c5b182fd06b2149462b4a9793e62a5a5afcef514452d2e5a58a6b19762d7c75b86531492369c65c8b3f1cb5369e50f8a211c52369c5708a51151226d46d74b3f9d6e22bc05c85db167d32ee65d8a429697316c50e890718a2151c5a585db14c63ed47ba8ad518ce241c5318fb5017231442a38c690bb63dd46f18cfb1c76377c78c823d0dfa34ac21e8ca71e7e2d7c5258f4f17d22fc45344f198d8e3c626efcf3f152d319e6338ca51869298e5b58a151692292c531865318322fec16289c9136a377a54bca97156e317a5a5cc510a8e329462c4a5196d628545288b4b13a22a0c6d74e1796922a245428d21058a306477c8e169abf13cc41b8d5f13912f9e01181691e512e7e10a8b9f17ce35ec5f54f299e52318a6bdcddf126d29a641b8a68954f2a9c5568d7a9bc31a5c3828de0929725844a549a598a2151c4d2895f194a30d46ad894b1b3225547c08d7c92970d144a54e819eea222c7404c4b989637da5e2cc4b17893a3e55a8e8e9977312c52d8cba98b7312c62d8c289f473e8c7c54c8f991e393c6cf4eab956a3aaa511ca2319fd250e4a18d1098a3312c6284c5998b23e2a653ca23194d3ed66258fb49b332ad44a18d98981330246144dbf956a250c6df4a6b98963e2c6288547194a3162775ceeb1c9229ac7704a97952e2a6c5aa4c61989631442a38c61194a30d24e6cc63153627345df49439896250a55acab51897312c511c385191f323c5118ec91d0e27ac2a38ca5186a3b5c4b68c9d1d6125b66148f8b1dae323c74389eb0a8e) (ReplayFast.packedGroup 4 0x28745e08b831f06399479489bf1d1e370c7208eab1b7e070c5338f0a943b316c50e8a1f165a268c4b08c510a8e329461a8c69116a3bac18884ef1f2631d47728eab1b9531a65908c5b12c231442a38c6912963b3c6f18c9919f5268e6c489a318b52c866c48b2118b526464c88d899b1229ac6c48c510a8e3e9c6528c5894d729ac62d82c718c22c8c75b851d15c23b343dc8b6b18b627346318a4d151e17c47388c5b17662f9c7bc81bb156d39c6738841f177e099c6908315048e36ba5b5ca21143e2dac75b8937058e31841eb86531c5228446288547194a30d47758e811f6a117c5478da89f4f2dac3878a111f4e2e7a6c4cd8914d6288462d8c510a8e2d9456d8c4b178a32944f189a7186a2c8c6858f6b0f7632625b2ca21143e316c628854716ca292475b865315b6312c6528d9b186a3ab468589a71cea302411f8cf91f6a08f47b54ecd98a23b346854bc5943e2f144a1854718d2366a6c4cd8918a2151c6528c590ace20546af8c5b1b1231442a38ca518b23e242b38a49186a321457f89a719f627b45b58c5b18c60cd46628b49142a194c5fd8b6518a2151c5478c191766333455b8b25170639c40e1841f18122efc2fd8aa695ff241c6288547194a32146c48c591f12194c52488b5169230d44b08aff1f7633ec4f68b6b165a)) (q (ReplayFast.packedGroup 2 0x268e62d8b21134626026c4cd8913462c8473c4eb79d6e147256dcc5114422b6a75bceb718a3316c6c48c510a8e25e45c18fa292f3268c4bc8b2113222cb462d8d89120e25844a08bb3143a36244838a4f0be22afc5278a8f0c9624dc0d58c411b262a1413383e5154229d41d08b3c957f2afc7508fb4943b) (ReplayFast.packedGroup 1 0x2b6c5268c5113462ecc6c48ba91d6d2b6e6288adb12be316c5908c9898a331447664adb978a2b6a75bceb71ef1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040080022000000000000460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040080022000000000000460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  exact peel_all [8,34,46,58,66,77,101,102,106,157,161,175,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b78,b80,b87,b93,b102,b120,b121]) rfl
