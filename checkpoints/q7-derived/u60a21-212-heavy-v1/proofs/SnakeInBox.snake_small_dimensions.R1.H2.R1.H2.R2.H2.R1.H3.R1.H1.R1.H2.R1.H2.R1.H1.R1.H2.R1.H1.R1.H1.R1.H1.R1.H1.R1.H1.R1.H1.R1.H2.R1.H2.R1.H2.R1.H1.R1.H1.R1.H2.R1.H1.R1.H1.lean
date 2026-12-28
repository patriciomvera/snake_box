import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 69827243663455)) (leaf 132505178546321)) (.fork (leaf 792339658304644129070137147440) (leaf 4506023))) (.fork (.fork (.fork (leaf 4424189) (leaf 54843921)) (leaf 871577492225609516479488393296)) (.fork (leaf 4538777) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141303956119769)) (leaf 454248047345)) (.fork (leaf 4522451) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4538779) (leaf 43488321625)) (.fork (leaf 121509793341517) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 625)) (leaf 4440573)) (.fork (leaf 4334095) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4588005) (leaf 7129)) (leaf 54680061)) (.fork (leaf 4555177) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1010224360840251973481320742936)) (leaf 4571547)) (.fork (leaf 22541129293829) (leaf 4473271))) (.fork (.fork (leaf 136905372803241) (leaf 26941189365777)) (.fork (leaf 139100905971885) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4211019)) (leaf 35736342749201)) (.fork (leaf 105014032031895) (leaf 4571545))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 66528305913909)) (leaf 4456945)) (.fork (leaf 99517816021045) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 58384737)) (leaf 114912858317001)) (.fork (leaf 56187573) (leaf 87421577519247))) (.fork (.fork (leaf 4292987) (leaf 1247920940039705221737177612408)) (.fork (leaf 72019286728707) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 445120127705)) (leaf 45631544647683)) (.fork (leaf 464852542219) (leaf 4522489))) (.fork (.fork (.fork (leaf 4456857) (leaf 112705378295877)) (leaf 57269049)) (.fork (leaf 101716973658265) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 138005287166179)) (leaf 4571537)) (.fork (leaf 1158785629363652716749034520660) (leaf 140203907735759))) (.fork (.fork (leaf 140202833862871) (leaf 4424141)) (.fork (leaf 827006209981051255601953816590) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4489713)) (leaf 70926889607285)) (.fork (leaf 4243837) (leaf 53401953))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 34637770743847)) (leaf 4473301)) (.fork (leaf 70927023611969) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1109271653573455062323789299776)) (leaf 469282267927)) (.fork (leaf 53008689) (leaf 4440549))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4538755)) (.fork (leaf 56531679) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 16084304263614980227)) (leaf 4530727)) (.fork (leaf 4587981) (leaf 466194883345))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 657)) (leaf 4506085)) (.fork (leaf 4506001) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4268551)) (leaf 1049843277800734667185996464168)) (.fork (leaf 464449839883) (leaf 139104933028021))) (.fork (.fork (leaf 4440533) (leaf 475322802985)) (.fork (leaf 141304358985975) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1044876405701877051850725834790)) (leaf 45501833335)) (.fork (leaf 461496689413) (leaf 478410187567))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132507057823917)) (leaf 87421577486363)) (.fork (leaf 48856629288) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 5021876)) (leaf 653)) (.fork (leaf 4489725) (leaf 125906229502117))) (.fork (.fork (leaf 4325685) (leaf 14844413698051)) (.fork (leaf 434515632827) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 457335431929)) (leaf 4407719)) (.fork (leaf 1247920940039705221736103870584) (leaf 4276531))) (.fork (.fork (.fork (leaf 43756789853) (leaf 95115071037483)) (leaf 106115691372703)) (.fork (leaf 52883652708) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 120406926254107)) (leaf 53332287332425)) (.fork (leaf 121509793800269) (leaf 58384719))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4473289)) (.fork (leaf 52229017165851) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 67, 19] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 55630449)) (leaf 58384717)) (.fork (leaf 4276601) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 455724622579) (leaf 836910939368709853920291733522)) (leaf 53331750412365)) (.fork (leaf 58399683) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 112706183602251)) (leaf 53330676293649)) (.fork (leaf 99516339658901) (leaf 136905775554793))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 40134926016521)) (.fork (leaf 80823433846787) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 67627817787491)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4522423) (leaf 57826173))) (.fork (.fork (.fork (leaf 42145980485) (leaf 85218258296859)) (leaf 97318390243373)) (.fork (leaf 47830836371463) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 69823216607263)) (leaf 990414901474535384244131266576)) (.fork (leaf 4432411) (leaf 29140078338053))) (.fork (.fork (leaf 44964896879) (leaf 1010224360840251973481186525208)) (.fork (leaf 53331750395977) (leaf 4407723))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 447939044063)) (leaf 66526426865737)) (.fork (leaf 62125695672361) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4227393) (leaf 99517815234611)) (leaf 67626341195803)) (.fork (leaf 1223161534422098876556561989742) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 125908377215173)) (leaf 85214231765019)) (.fork (leaf 136905775308983) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4506083) (leaf 742796666782183246296282071052)) (.fork (leaf 24740152582149) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 140204578889967)) (leaf 4588001)) (.fork (leaf 127008828317795) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 49259331630)) (leaf 4243739)) (.fork (leaf 473846227747) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4465183)) (leaf 123709890928845)) (.fork (leaf 118208171548823) (leaf 54893079))) (.fork (.fork (leaf 67626206978075) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4374835)) (leaf 134702322458677)) (.fork (leaf 623) (leaf 4456863))) (.fork (.fork (.fork (leaf 470893077275) (leaf 633)) (leaf 25839664226311)) (.fork (leaf 136901614297269) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 137996964618331)) (leaf 4473241)) (.fork (leaf 141304358969569) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 990414902064898750246649135120)) (.fork (leaf 792339658304644129070137081888) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 673482905652448238364382052364)) (leaf 136904298930377)) (.fork (leaf 575) (leaf 4424081))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 44535120011273)) (leaf 767577834835439091427274276886)) (.fork (leaf 121506572230797) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 643)) (leaf 95115071070253)) (.fork (leaf 123709085556881) (leaf 99513654517813))) (.fork (.fork (leaf 55614063) (leaf 55777923)) (.fork (leaf 645) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4440571)) (leaf 53331750412361)) (.fork (leaf 4489679) (leaf 55990941))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1188490447982663666200514658400)) (leaf 46440415236)) (.fork (leaf 4497955) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 12644987756547)) (leaf 653673446877058986333161201670)) (.fork (leaf 641) (leaf 54628696190))) (.fork (.fork (leaf 57056031) (leaf 467805692693)) (.fork (leaf 35737416605737) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 85221748859011)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4555179) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4473257)) (leaf 141304358985919)) (.fork (leaf 635) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4309347)) (leaf 132506789159081)) (.fork (leaf 141303956250817) (leaf 70926889607277))) (.fork (.fork (leaf 56548065) (leaf 4358465)) (.fork (leaf 46732801122309) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 53286355050)) (leaf 48934106603603)) (.fork (leaf 54663675) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 132506252353737)) (leaf 69823350956087)) (.fork (leaf 132505178595533) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 34636696870927)) (leaf 4210999)) (.fork (leaf 117111747322053) (leaf 4505999))) (.fork (.fork (leaf 48453926946) (leaf 440690401997)) (.fork (leaf 1228113899115955198964373258352) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53221707)) (leaf 69827243532351)) (.fork (leaf 132506789404841) (leaf 442032743119))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 747768376060022817247728025614)) (leaf 58384669)) (.fork (leaf 140204713140347) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4366867)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53332555767837) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 136901614280873) (leaf 698225385127853240133640929290)) (.fork (leaf 54303183) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 46574649350)) (leaf 4522397)) (.fork (leaf 851768033450251791294590943256) (leaf 4227345))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4276569)) (leaf 40133315338247)) (.fork (leaf 101716972740661) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 138005018534011)) (leaf 127005875314855)) (.fork (leaf 443643552467) (leaf 141304224751857))) (.fork (.fork (leaf 4391269) (leaf 172)) (.fork (leaf 940910596906454227163330347068) (leaf 70925010280481))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 58219437)) (leaf 46843117578)) (.fork (leaf 64328477483107) (leaf 58384765))) (.fork (.fork (.fork (leaf 54352341) (leaf 4489665)) (leaf 141304224751809)) (.fork (leaf 665) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 53332555702301)) (leaf 103915996749877)) (.fork (leaf 4424133) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 4424177) (leaf 138005152948451)) (.fork (leaf 57645927) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 97318390276241)) (leaf 98416693764227)) (.fork (leaf 453979579121) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 53598585) (leaf 70927023824991)) (leaf 135805190037671)) (.fork (leaf 16079734143533146123) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 990414902064898750246649167888)) (leaf 752720740753933180650568089616)) (.fork (leaf 4571549) (leaf 24740957921293))) (.fork (.fork (leaf 122) (leaf 1109271653573446052925511303232)) (.fork (leaf 1104319288879598739917588643902) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4424089)) (leaf 106114751766673)) (.fork (leaf 57662313) (leaf 4243813))) (.fork (.fork (.fork (leaf 57285435) (leaf 53975463)) (leaf 24740957888517)) (.fork (leaf 4276533) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4260167)) (leaf 1054795642494563965795006758954)) (.fork (leaf 114908697059465) (leaf 51132995575837))) (.fork (.fork (leaf 53017886822) (leaf 4235779)) (.fork (leaf 136905372803303) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 72019286745091)) (leaf 443509318355)) (.fork (leaf 70927023349823) (leaf 4227433))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 56515293)) (leaf 14844816416771)) (.fork (leaf 55073325) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53025075)) (leaf 53942691)) (.fork (leaf 53823291506) (leaf 122609976631495))) (.fork (.fork (leaf 112706183635021) (leaf 5021748)) (.fork (leaf 39033266823171) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 649)) (leaf 130304007577645)) (.fork (leaf 58384725) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 841863304062557166928214392852)) (leaf 4506063)) (.fork (leaf 131407143526567) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 29139004465157)) (leaf 70926889394241)) (.fork (leaf 1228113899115946189564484649072) (leaf 4506027))) (.fork (.fork (leaf 130307497500845) (leaf 4276579)) (.fork (leaf 1015176725534081272640691126410) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 66524279136309)) (leaf 140204578857083)) (.fork (leaf 1252872095844639916863203786938) (leaf 42414448713))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 58384705)) (leaf 473980461859)) (.fork (leaf 53332287348809) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 56875785)) (leaf 822024830477183337389646970892)) (.fork (leaf 1079557465668652625655670014100) (leaf 4243757))) (.fork (.fork (leaf 4374827) (leaf 68725718491165)) (.fork (leaf 132507057627309) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 469148033815)) (leaf 35737953542169)) (.fork (leaf 53795217) (leaf 39192829977))) (.fork (.fork (.fork (leaf 435992208065) (leaf 106115288703129)) (leaf 4309293)) (.fork (leaf 55530505150469) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 443777786579)) (leaf 4391251)) (.fork (leaf 4456905) (leaf 66528440148023))) (.fork (.fork (leaf 131406606491791) (leaf 4342113)) (.fork (leaf 58186665) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 123709085556937)) (leaf 56171187)) (.fork (leaf 4473321) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 54696447) (leaf 51129505521691)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424129) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 23641312026627)) (leaf 55958169)) (.fork (leaf 4235779) (leaf 5014111))) (.fork (.fork (leaf 134702591025205) (leaf 117110136316053)) (.fork (leaf 767577834835439090877182820374) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 15971647750865510403)) (leaf 4276521)) (.fork (leaf 4292907) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4407779)) (leaf 4506089)) (.fork (leaf 4424149) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4506057)) (leaf 4456943)) (.fork (leaf 110511187435657) (leaf 4211027))) (.fork (.fork (leaf 123709622493337) (leaf 4440451)) (.fork (leaf 99509627953173) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 107212249784323)) (leaf 139103322218701)) (.fork (leaf 53205321) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 437468783299)) (leaf 53582199)) (.fork (leaf 112711552868493) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1247920940039705221737177874552)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4407767) (leaf 53328528777233))) (.fork (.fork (leaf 95111044505613) (leaf 4309291)) (.fork (leaf 54532587) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4325661)) (.fork (leaf 34636696870935) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 585)) (leaf 121510062301261)) (.fork (leaf 85214231748619) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4440525)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 53332690051161) (leaf 66524279119913)) (.fork (leaf 29140078370853) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 454113813233)) (leaf 58006419)) (.fork (leaf 44535388905489) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 54499815)) (leaf 4522465)) (.fork (leaf 58384761) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 86322064891931)) (leaf 4596271)) (.fork (leaf 123709890896077) (leaf 4456855))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 66526963769417)) (.fork (leaf 1010224360840251973481320841240) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 139104664461493)) (leaf 51944013910)) (.fork (leaf 140204578660475) (leaf 4342033))) (.fork (.fork (leaf 4571523) (leaf 136904835915977)) (.fork (leaf 123710025162959) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4374849)) (leaf 26939175854089)) (.fork (leaf 18143888236565) (leaf 50467438656))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4374825)) (.fork (leaf 54876693) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 127007486189767)) (leaf 137997233119347)) (.fork (leaf 4489697) (leaf 58384695))) (.fork (.fork (.fork (leaf 4538837) (leaf 737863646672391243276268879882)) (leaf 671)) (.fork (leaf 1188499817268455153417153937504) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4563499)) (leaf 629)) (.fork (leaf 70926889607261) (leaf 4456929))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 85221614641283)) (.fork (leaf 68727329169461) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 767577834835439091427274276902)) (leaf 4587989)) (.fork (leaf 4391295) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 55450203) (leaf 1262776220732490710621275799678)) (leaf 4301323)) (.fork (leaf 841863304062539150880236142612) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 106115557138605)) (leaf 56892171)) (.fork (leaf 132503030833297) (leaf 43354087511))) (.fork (.fork (leaf 18143082831881) (leaf 4456919)) (.fork (leaf 5014110) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 87421577420827)) (leaf 121509793849421)) (.fork (leaf 469013799703) (leaf 56498907))) (.fork (.fork (.fork (leaf 4292893) (leaf 1228113899115955198962762645616)) (leaf 470758843163)) (.fork (leaf 583) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 72018481422339)) (leaf 931005867666333555936184696888)) (.fork (leaf 45636067449) (leaf 57252663))) (.fork (.fork (leaf 4571585) (leaf 58384727)) (.fork (leaf 4227373) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53331750395921)) (leaf 133605897429091)) (.fork (leaf 99515801968661) (leaf 4456873))) (.fork (.fork (.fork (leaf 56367819) (leaf 56924943)) (leaf 851768033450220264447797690392)) (.fork (leaf 871577492225609516479488393248) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 57629541)) (leaf 452368769771)) (.fork (leaf 70927023825015) (leaf 4407707))) (.fork (.fork (leaf 53565813) (leaf 69827109511255)) (.fork (leaf 138005018599603) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 22541666164743)) (leaf 124808194449539)) (.fork (leaf 51407077454) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1158785629363652716749034913876)) (leaf 69827243728959)) (.fork (leaf 85214097530891) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 46734412161093)) (leaf 141304224555201)) (.fork (leaf 53330676293663) (leaf 55417431))) (.fork (.fork (leaf 58384741) (leaf 4489627)) (.fork (leaf 4309265) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 53332287299657)) (leaf 40134925950983)) (.fork (leaf 136905641205941) (leaf 4456897))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 33538661785629)) (leaf 55433817)) (.fork (leaf 101716973494325) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4555261)) (leaf 250)) (.fork (leaf 4325697) (leaf 4440499))) (.fork (.fork (leaf 69827243728991) (leaf 4522493)) (.fork (leaf 54494462076) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 58384671)) (leaf 69823350956063)) (.fork (leaf 124802288099427) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 58384681) (leaf 87421711769627)) (leaf 463241732871)) (.fork (leaf 46734143692805) (leaf 70925010329689)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 121510330736797)) (leaf 111610833232003)) (.fork (leaf 66527500738601) (leaf 476665144109))) (.fork (.fork (leaf 138003407790235) (leaf 69825498701855)) (.fork (leaf 35736342732817) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4571575)) (leaf 58384685)) (.fork (leaf 1049843277800734667185862017064) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 4407775) (leaf 140204577906811)) (leaf 54335955)) (.fork (leaf 807196751205662006868798095366) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 464584073995)) (leaf 4210991)) (.fork (leaf 68727597867061) (leaf 226))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 56711925)) (.fork (leaf 4587977) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 1084509830141125496230477217846)) (leaf 98)) (.fork (leaf 1044890912811712427400822308902) (leaf 105015642742935))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4571559)) (leaf 140204444672231)) (.fork (leaf 11545476112387) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4522395)) (leaf 67627683438675)) (.fork (leaf 14844279480323) (leaf 58384657))) (.fork (.fork (leaf 450892194535) (leaf 4522419)) (.fork (leaf 1129071441495703231432567619656) (leaf 985452865374135659451705769998))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 105014032031887)) (leaf 639)) (.fork (leaf 647) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 136904835899561)) (leaf 4407803)) (.fork (leaf 4555201) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 113810124972175)) (leaf 55056939)) (.fork (leaf 4374813) (leaf 4538829))) (.fork (.fork (leaf 35738356211743) (leaf 460288582399)) (.fork (leaf 99517413531813) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4227369)) (leaf 70926620958785)) (.fork (leaf 4210971) (leaf 54483429))) (.fork (.fork (.fork (leaf 4563499) (leaf 119311441666201)) (leaf 4227357)) (.fork (leaf 56908557) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 117110136348821)) (leaf 136905372803301)) (.fork (leaf 58022805) (leaf 56335047))) (.fork (.fork (leaf 4538769) (leaf 125907840344261)) (.fork (leaf 615) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 70927023808609)) (leaf 448073278175)) (.fork (leaf 990414902064898750246514917392) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 55531042086981)) (leaf 812149115899509319876720771140)) (.fork (leaf 1059748007188411278803332268172) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 18144022454287)) (leaf 112707257376845)) (.fork (leaf 631) (leaf 132506252353681))) (.fork (.fork (leaf 4325683) (leaf 136903761928345)) (.fork (leaf 569) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 119311307448473)) (leaf 53332690001951)) (.fork (leaf 767577834835412069279418597398) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 110512261243017)) (leaf 123710025162911)) (.fork (leaf 655) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4325715)) (leaf 461765157637)) (.fork (leaf 35737416622125) (leaf 53188935))) (.fork (.fork (leaf 139105067229307) (leaf 55024167)) (.fork (leaf 4424161) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 140200686117047)) (leaf 955748349207967563039883952259)) (.fork (leaf 4530727) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4325659) (leaf 103916265447477)) (leaf 435857973953)) (.fork (leaf 4432411) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53762445)) (leaf 4325755)) (.fork (leaf 137997098901619) (leaf 4505987))) (.fork (.fork (leaf 17043571204103) (leaf 43085619283)) (.fork (leaf 53778831) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 43435608825863)) (leaf 136905775440087)) (.fork (leaf 70926621024345) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4325757) (leaf 4407695)) (leaf 792339655980340863884071403552)) (.fork (leaf 4424105) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 141304358904033)) (leaf 99513654485013)) (.fork (leaf 122609976598687) (leaf 132506789404873))) (.fork (.fork (leaf 4456959) (leaf 8246941245443)) (.fork (leaf 68726792233005) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 30239724216359)) (leaf 4358525)) (.fork (leaf 4276565) (leaf 463107498759))) (.fork (.fork (leaf 139104664330421) (leaf 15976151900248694787)) (.fork (leaf 35737953558581) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 47380054034)) (leaf 56138415)) (.fork (leaf 123709622509721) (leaf 124808731320451))) (.fork (.fork (leaf 4374801) (leaf 133606032564323)) (.fork (leaf 4391267) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 127008828350631)) (leaf 1247920940039705215139034103928)) (.fork (leaf 732911281978543932467369525284) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 137997098901595)) (leaf 727958917284696619459446849542)) (.fork (leaf 931005867408065628105368862776) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4407755)) (leaf 436126442177)) (.fork (leaf 50601672770) (leaf 4260217))) (.fork (.fork (leaf 55530505183301) (leaf 136905641074869)) (.fork (leaf 123709622493385) (leaf 2698708711537573147103288501221146424141955106))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 130306155323469)) (leaf 127008023060679)) (.fork (leaf 457201197817) (leaf 4260175))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 70926889590881)) (leaf 72018749874179)) (.fork (leaf 4243835) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 46173003905)) (leaf 42336097181701)) (.fork (leaf 136904298930329) (leaf 440556167885))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 62129722466349)) (.fork (leaf 4407759) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4538849)) (leaf 57088803)) (.fork (leaf 141304224751841) (leaf 133))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 141303419248833)) (leaf 106114751766697)) (.fork (leaf 4210975) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 97318389293101)) (leaf 58383297)) (.fork (leaf 1143928535577249675705230868558) (leaf 26941055115281))) (.fork (.fork (leaf 49796268086) (leaf 4571563)) (.fork (leaf 55401045) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53332287348821)) (leaf 4260161)) (.fork (leaf 48051224604) (leaf 437737251523))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4276581)) (leaf 35737416605713)) (.fork (leaf 35738356211759) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 99509896421429)) (leaf 599)) (.fork (leaf 52212482138) (leaf 133606166782051))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338245)) (.fork (leaf 40134925950981) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 67626072694811)) (leaf 55253571)) (.fork (leaf 42334217707533) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4506097) (leaf 135805726941411)) (leaf 455590388467)) (.fork (leaf 132506789388457) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 55040553)) (leaf 66527500640329)) (.fork (leaf 57105189) (leaf 41743278143))) (.fork (.fork (leaf 4571561) (leaf 48185458718)) (.fork (leaf 80814775779332) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 461630923525)) (leaf 53332555767885)) (.fork (leaf 68725718556701) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 473711993635)) (leaf 41877512257)) (.fork (leaf 138003407855771) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4555239)) (leaf 841863303177095435342177665044)) (.fork (leaf 448207512287) (leaf 38521659407))) (.fork (.fork (leaf 135805190037703) (leaf 57731139051561)) (.fork (leaf 457066963705) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 103915728511021)) (leaf 1143928535060736335292688089166)) (.fork (leaf 444985893593) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4489723) (leaf 4260113)) (leaf 125909315919971)) (.fork (leaf 935920755438411884356153589818) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 112707257475149)) (leaf 134705544077493)) (.fork (leaf 25840603750407) (leaf 66527500509225))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 139103053717709)) (.fork (leaf 141304358772929) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 141304358772959)) (leaf 4522491)) (.fork (leaf 44) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 53926305) (leaf 4555257)) (leaf 476799378221)) (.fork (leaf 455456154355) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4571583)) (leaf 85218258313243)) (.fork (leaf 4227417) (leaf 4473299))) (.fork (.fork (leaf 120407060602907) (leaf 47245819920)) (.fork (leaf 464718308107) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 140202833862863)) (leaf 4440531)) (.fork (leaf 4292909) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 42817151055) (leaf 141304224768237)) (leaf 4440493)) (.fork (leaf 140204578824383) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4325653)) (leaf 122608365592731)) (.fork (leaf 53332689936415) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4424185) (leaf 38655893521)) (.fork (leaf 86322065793051) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 141304224686305)) (leaf 140202833862815)) (.fork (leaf 55528894341157) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 871577492225609516479219892256)) (leaf 4268551)) (.fork (leaf 4473315) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 58039191)) (leaf 4456953)) (.fork (leaf 120406926319643) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 44535523156041) (leaf 681)) (.fork (leaf 4301323) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4325753)) (leaf 4260193)) (.fork (leaf 1010214688548219814063071363096) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4260137) (leaf 1129071441495734758279226654792)) (leaf 139104127393965)) (.fork (leaf 4227429) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4440501)) (leaf 101717107974313)) (.fork (leaf 53332690018391) (leaf 54319569))) (.fork (.fork (leaf 40132468775) (leaf 452771472107)) (.fork (leaf 139103053652125) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136904835915945)) (leaf 114912724066449)) (.fork (leaf 137997233119323) (leaf 470624609051))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4456849)) (leaf 56351433)) (.fork (leaf 69827243729007) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 140203907735783)) (leaf 4424093)) (.fork (leaf 437334549187) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 107211712913411) (leaf 18144022454295)) (.fork (leaf 4497955) (leaf 44531361898505))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4243741)) (leaf 52822711)) (.fork (leaf 53330676293661) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 112713163448397)) (leaf 4260129)) (.fork (leaf 53959077) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1049843277800703140339202981928)) (leaf 445254361817)) (.fork (leaf 57729796874249) (leaf 4334095))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4276563)) (.fork (leaf 1044890913106887354177939357734) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 985462537371051437238592258062)) (leaf 120407194820635)) (.fork (leaf 4440475) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 138003542139035)) (leaf 122606218076311)) (.fork (leaf 136905372803273) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 69827109511223)) (leaf 4555235)) (.fork (leaf 4588027) (leaf 112705109844037))) (.fork (.fork (leaf 31339772813353) (leaf 53746059)) (.fork (leaf 4506061) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 42334217674757)) (leaf 4555181)) (.fork (leaf 58203051) (leaf 44025258081))) (.fork (.fork (.fork (leaf 51809779796) (leaf 931005867666333557036501762104)) (leaf 4571535)) (.fork (leaf 130) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 68726792429613)) (leaf 52231030431771)) (.fork (leaf 4588017) (leaf 55810695))) (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 44533509398537) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 577)) (leaf 131407277777123)) (.fork (leaf 95115071037453) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 52228882915343) (leaf 55827081)) (.fork (leaf 437603017411) (leaf 4260145)))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 125909316690019)) (leaf 136901614280857)) (.fork (leaf 4260169) (leaf 116008879808643))) (.fork (.fork (leaf 7194383321030331514884) (leaf 132505178579089)) (.fork (leaf 4210987) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c5c5638ac5047e059c5ac863105ce2c6c1fb82b506561434213825502322d8a5b2c2ab00660da412a82b50232284459bc371166e07525b1c49103a92d6e3f28ac516b52d8612586c3155e2acc3f44b5f844607525aec7e516b721340ea4b59962625045198a2f047e059c3188b1896af236c5aac51d12392d4e58887df138226fc02e8397104a119447d870906fe2d4642283b0969f264c1034b4d96860c7c05286c70c8a14742cb891d14ee08744c04b4b8ac2148c1f28a1100660da412a82b502322b0c24881d4969321fc2c7826a930322d44c0897b12fa20942328079083d260658887df01ca1c2403c882513021192594cb13128208fc0b38631163d2d1e59f8b43168e12d446d851d0f560294590891d043a01e45948465136229c41334b298bbe12d446d851d014a1eac5944b4796862cfc3d584b5014a26d44dd8b4584ce29b42cb4b3f8bbe2d0e0f18773043a22d45a08b4312fa260459f4b4396860a4434d877305de087447d807914a211925a1c0e5083e1f7c588897b10492d064bf8983167f2c444128b3d8e121f7a59dc9e312052ce6155836907c92cde248870e96670f6c53c8a7316652cd63f28561109a1c3c5954b3392aa00c42c28b318b2e26c41334b2f87621192596c155084e16e42488b2b86e22af40ea4b298b2e2c8453b891d08ca087403c4b27843e017a591c8b116452c962da8b238d5a0f0a590cb21136226e41338a6f11f52c862cb8a6d14ea099c4d988fa963f2bd457c8b1d87a628ac35c4b1b945a28c458cc3d315e61ae258bc8cf162b2194589c94106112c463138538961f0c3c2694b0d8f2a134a585c16909a52c2643484d2960f15e42694b0587a2134a581c03709a52c0648784d295ff08342694afd89a622940ca4afb89a609f40ca4af989a610340ca4af789a61f340ca4af589a6066c0ca4af389a60d140ca4af189a60f8c3794aef89a602a43794aed89a623843794aeb89a617943794ae98a5e1692573c1f50b492b9633c85a495c70e342d24ae180ae169256fc9310b492b7640386f295b714543794ad983ae1bca56bc3750de52b5601e86f295a7245c3794ad18c121bca567c7690de52b3623f86f29597035c3794ac98cae1bca563c6f30f7a102a562c6f304d2102a561c6f30dce102a560c6f311fe102a55fc6f30bf6102a55ec6f30ea6102a55dc4d30366032a55cc4d306ae032a55bc4d30036032a55ac4d312be032a559c6f30df60cfa558c6f308260cfa557c6f301aa0cfa556c6f30fa20cfa555c8c30b492aa616185a4954f1d0c2d24aa588aa1692551c11b0b492a8640a85a4953f149c2d24a9d86d6169254dc5a5006a09da54cc5a50c0a09da54bc5a50ec209da54ac5a508ea09da549c5a5026a09da548c5a5106e09da547c5a50a9209da546c48f01952a2e0a980ca9513212c0654a878abe032a542c22101952a0e35080ca95030d640654a7f87ea032a53ec0cb11e21f1a53dc0cb059e1f1a53cc0cb08be1f1a53bc0cb10461f1a53ac0cb0a621f1a539c0cb03ee1f1a538c0cb071e1f1a537c0cb00b21f1a536c0cb12661f1a535c0cb0dfe0cfa534c0cb082a0cfa533c0cb01b20cfa532c0cb0fae0cfa531c6430b49298618e85a494bf1ea42d24a5d867e12cc0654a5b867e05d40654a59867e21e40654a57867e160c0654a55867e20740004a53867e07bc0004a51867e0e240004a4f888a0652526c8010329292e28981949493074c0ca4a4786de0652522c9150329290e171819494830a0c0ca4a3f8df2065251ec411032928ee0ca897309a528e60ca865f09a528de19b8194946b065444c84d29467065413784d29463065420184d2945f065448384d2945b065416d84d2945706543ad84d2945306543ba840a944f0654245840a944b06540a8840a94470654424840a94430eec13b4a1f810e09da50ec8bf04ed286e2e38276943309942054a178816118c3794a15881614dc3794a1383fa102a508c40b04661bca507c195023a1f1a506c195102e1f1a505c1950a521f1a504c19503d21f1a503c95304ed28160ac82769407159c13b4a01845209da4ffc6a704ed27f61dc827693f7170413b49f9853609da4fbc71304ed27d613b806d0b4927ce13b88a70b4927c62d4827693df09dc13f85a493db09dc06785a493d709dc26c85a493d309dc0ce85a493cf09dc4b885a493cb09dc32e85a493c709dc06185a493c30f7413b49df897e1f1a4eec17f0f8d276e44287c693b309743e349d787e21f1a4eac0b50f8d274e47587c693a317bc3e349cf80a61f1a4e6c92d0f8d272e30f87c693930bf43e349c78f8e021406549c58f8e22f406549c38b8a1f1a4e0c7c70e2a032a4dfc7c701de032a4dec7c709ee032a4ddc7c706ba032a4dcc7c70046032a4dbc7c71292032a4dac7c70626032a4d9c7c70f32032a4d8c7c70952032a4d7c7c708c200024d6c7c7024a00024d5c7c70a6a00024d4c14504ed269e41f8276934b155413b49a3842e09da4d0c69504ed267e1d48276933b000403a87c69337000445687c6933300042d887c6932f000414587c6932b0ed4000499380fe00024c8c8b90001263e2dd8000931b18cc000498b861600024c4c7930001261e00087fb067d2616000875f067d260e0008835067d26060008547067d25fe00083a1067d25f60008069067d25ee00088a3067d) (ReplayFast.packedGroup 6 0x341e5a5842699fb02743d087ed0d5624d4479832b0ca20fdc01d83910ade215c216813f0c7233f2682c6390722340e2b7842c9a0332942f84cff8f42130c3f685f30d560e4449a856f10ae1d34216813f0f6e18e401d8cfd848e0e1c0384cfb8c720d7c67a4cf996ba33de3db803a99eb091c0384cf386d22c5404d4cf191e6194401d4cef91061cfa676c56f10ae10b409f863919d2091c142807099d712f43104ce992262f3c3034ce794f22d5c3e982a50b5e127c19a839d19cb1ba43aa4ce391b612d421a886119c3018c3e9812d19bf1c0466ec4cb07f9336e4d88a790b2e1f4c61a8701086a132c4308cd987fa04b40314cd795ee0f4c59cc80516262ce42914c8d991a08da66aca6b15662ae4577819e99a703ac4464cd196ce080a667c9b114f2165c3e98c3501b610d4666c89719971abc06085411279332638784c2998f04644024cc586b60cb2661c9b114f2165c65887d2998301cc4978cab0d2132fe5608287030a145c3498c94997b32dc27187d29977281c4e2881f0d1a32e60f888b713e132de2cd8cb592020814659c62b078a2cfa658cc35086a1abc49e85410182225c06d869303b2145c2a984170e020cd426586e907fa1d54096839d00c605942b988cd054a00c432283db11b6045428e8b21108a2cbc47d891d043a31f41434caf8fda1e82656c4bd032d32ae39382cc9953317c3294ca787321bf2652c3391021328e228811699432ee40c84c9f958a075264ec7d3034e1c043e04c95992a25ec412841f168e10d4357893d0a82030444b80db0fa5326e51c83a499332eec560832d0ca60b2447487470a1e2ec452b8a5b15392d365a18b4d0c8a23ec53a8596992f281c5ba88e503e1325658887df01ca2d1c21a86af127a1504060889701b61f4a649cc4b11f5324635787d3127a036c2a088970181323e28e86c704cd323649e85410182225c645c0db0fa5316e62d8978991330841d7841d04ce00ec5038b750d3a07c2643cc1b050a206c5da8138990b0cc45dc8bdb02da09ca641cc751021320644186ca98ff0d2c095882696832f843e24b2f930a2cbc5a04b21863e18441bf851d11b61b1c3228b2098fb294c4c04c7b910606aa63cca6115d2107416c873c98ef044c3904c75867225e2639c72711b931c65f483b30d3a1bf42ca8493007531be08b84510a7931b60db87e311d21a0c24e4c6b86b60f1a634c8830695319e46e872712dd319625e84e098c717fc39e4c61859a317e39381d098bb17c462dc339002931661a884510019315e1398c558b2a314e4bc833912c92d4652a8a5311f626144dc8b4108ca2d441d88b21108a1914627861098a301043498377050e294c4c08185043a2d8c21a86af127a1504060889701b61f4a5abc9b11366165c47d864516ad313e46d851c989b2d0c25a84350309312e48e821c967f06143fa8177167d31265608ac506e2075442680ea988f0f4c15a8b13188b0aac1b44c43986e1ae2620c287166f2b045628b36987f08fc155836907ca148c4024c3d887a30ee2bb83d29873076404e87a10fda1aac49a88f3098615845ad842706560fdc1c8856f085a18e435f8109050d30de4a0863096272c4c0b34b15962a025a61ac7ab167d2d0e0528b429867189c42e4c318126231a617c5cf054530b638d8430985703cc3f84c298a060722613c365005930964a8863e98470c6c3d34c21896205c260fc8750b01307612586c298370f640504c1991b2176a60bc2b90e693056225810e98270de40214c1192321832607c2eb0edd30362418148981721042ab4c0984321a5a603c3ab00ed301607187d89807139c0d74c0192ba19325ffc3230f612ff643f858e97f7096436b4bf987d602ba5fbc4b716452fd60bd8b2297e721f45914bf18b0e2c8a5f7c25316452fb63688b2297d7189c3474be996460f042d24be79646023c2d24aab95562c8a5f2c4ff16452f8e0e28b2297c30d845914bdf80522c8a5eec94d16452f6e31d8b2297b30c645914bd78f462c8a5eac4af16452f4e0b78b2297a30a345914bcf96461c0c5924bcd964610645924bcb9646037c5924bc9964613945924bc7964606b45924bc596460d4c5924bc39646005c5924bc19646256c5924bbf9646192c5924bbd96460c845924bbb96461ac42d24bb996460f2c2d24bb791562c8a5dac5ad16452ece1448b229763189c22d833e975f19ac5924bad87062c925d5c04916492ea64908b24974f18545924ba585e62c925d1cb25005e09da503ca0716492e86592864104ed2e7e2ee8b24973b1cdc5924b9b889a2c925ccc11116492e5e4068b24972b077c5924b9386f62c925c8cb230c9e2c925c7cb23064a2c925c6c7b316492e2e59284bb16452e2659286d916452e1e59183ed16492e1659280b116452e0e59288e716452e06592892916452dfe592824f04ed2df659286c904ed27864f08b2496f72c941318b2296f30fe45924b77817a2c925bac8f516492dce46c85db018d2dc62ec84ad09f61aac11887ed027e1e8440d8b6f87ae01c25b6c72d050d2dae1d283d296d300545b3c33909312c5e58b8b13128200cc28682ab056a08fc0b3863116352d4618f8a5514a62d3436388fb0a3a26145a0861116a211925b1cb3f168612d43d588db014a147448e8b2096cb20142f984c316b62b1c5628ac10a460f945b28b131282)) (q (ReplayFast.packedGroup 6 0x10d45a3841f1049361e4db897f16e628dc6c38cd71a2626dc66b82e7142606144bd8d311afe3454663809d0f421fb4355893511e6007432883f7084e0e44248856f10ae0754216813f0c72201435f82471696042403882ab0aa62c4c6c183d29aff2b8c01d8d17198e34c413081f902c60a840138d7f084e12440ea880516960aac58983d317d2213c3e98d8b127a11ac1fe84cb0e02154c08486bf10e218e4038842d0d76126c09f8bf5050a32aa6bfc32b1afe0fdc6874d7f86560fdc1c8856f085a18e41238071105a36241e98b13055635fc59f809d0f421fb442b813f0ade10b431c824700e20a145778ced0fa6074438088e909960b341fe892f08d613e449e8237066135fe15a836907ca148c4024d13850e2abc5598b650722344a6c3cd87030a2b8c04e87a10fda1aac49a8d8509861f944268561084e194401d81d50ac2109c19580bb03f2058c1508027136e35fc173809d0f421fb42b0842706560fdc1c88857027e15bc2168639048e01c4142882d0d7624bc16688e9088236042b0842706560fdc1c8856f085a18e41238071013a1e843f68857027e0a14497874b0592152c5618a3b15fd357e6af8cb9094e2cac61f898b038627144c48a0716fa13f44f8854d048211740f88c21192e179c5fc8d870ac2109c195898b038627144c48a0716fa13f44f8854d048211740f88c21192e26dc6af809d0f421fb4355893519722cac25382c10bce2fe46c98d9105ce23cc61c83f7098619442a9839116ba00ec2b78857158610b409f8805056a18e4337824711c601c44ab882d087a360c61d4d938d461f940c284c31b09364657b8afd07a60ad440285770cde363e21e8d8d92ae238a66fccdf127935166638a11165a0cac1fb83910ade10b431c824700e220b404e87a10fda215c09f8285166a34fc5138a17185636246a383710e1e12440ea86bb125e1d2c2f882c907de152c4088aff117623bc3364cf7813a1e843f686ab126a26dc2618cf711e635141734cab8ffa24bc65584409b171abc21a8b47083e2092686c3911a19362604e87a10fda0cac1fb839110ae04fc2b7842d0c72091c0388285105a2fa46b5884f17ea1ff40808441059223a406882cd0d06335469d86b500c1361e1438b5b19ed36164db89b10be623cc1c882e70ade29e421685970fa618e461a86bf086a04243578553127a1c0466eccdd08d5360e59f828517ea1f4c38084cb07fa11ac49e8237066205b449782cd11d207446434d8197d2213c5fa87fc9aff15fc396814314f229ec53e87d30b5e0cd437482d700c615cc1528b57043a260266fc46b19be1f4a6bec7a107ad35ee195865107ee00ec1c881ed10ae04fa6bccb231aed32e650389c5197135de64a869316e201026bacb2d166a33f469f82e699ff33fc04e4cb98a8a11cc65c4d738d721e443594d719446289c0024d6f816e35b609583409ad72fa43558857126a04fc4798ce917ea1944288803b07de213c15887fc9ad30fdc1c84d6798323352646cc8d167d358e19c85f09a7f28c457b8afb07a61ae469f880496571d344468a11165628c46b184c311e60b9c57b8afb07a61ae440287910cde359635988e30ff21eba595c1b90d46088c0758b2a9ac72c6c21e864907ca284459a8d618a46201258dc4a7079a15dc3c88b1a9abf281c4e28a210b1a35764f881f10a9a1a7c22e4d5b887a2c661e685770f222c626accc6b06d9355e12d85d299832eec6604d55982619da6a9cd15162e02743d087ed0d5624d4479801d0ca20fdc2dc839106e215bc42b842d027e18e4123807100ca351e4548d469a7b281c4e2852b074632e261fcc3f056a2bd469e88049aa330fc15a880515ea34f62918d3d07a5353e1238639085a126c0f6813e9a9b0a943224d4b80e2126c123842d0c71335e57e8cd70569352624d842c9a8f2eec5fb879f1981351653d8a7d15722bdc57d83d30d72201461b8577087a19241f28523166a130c2f9839119da0db416487471761350e393868299eb18e467a4d4184b623b269fcc370a4634f62bb83e5087a192269dc09d0f421fb4355893511e60cac32883f700760e442b78857085a04fc31c824700e20a146914d398cde1a8a69bc3e50a45330e53d8a7d198534d661383d51a671eec5d3809a9987330c0c24c8b9916225a698cd150eb204c401d8071003a091c1fb8d049a5f2fa43fe4b4197722d02696c09d0f421fb442b813f0ade10b431c824700e20a14497874b059a0b24474896d03a233b45778ac89a570e6c694c35b0539349e152812d1a4b018c2b94d23905a07ca690c12d1a3f018c4304b25980e2c9268ec8e907de110424c87fd179e172268dcc1d01fd2c8e47989349a232acc5578aad14aa294c2ec84ad09f6023431189b7098633dc66182e705a223cc3db893500761aac11887ed027e1e8467483d703a201c4474882d1a2133de26185f3072215bc216863915662abc556809d19da091c3d081d100e21fb447486ab059a24d40f9874d105a33da592c3ad0d322c9408f8b229a332d6c1c884c30be5345e4b18d15852e2c5e0aa8cc7998e09540198b1716520aaa689c56f085a18e404e8ced048e1e840e880710fda23a40988857059a04fc14281f29a230b340f94ced813a1e8467687ec9a1f0e442a98d0d8ade04242168d0b8c721afa684c3db063e0a94670cce10ae5) (ReplayFast.packedGroup 6 0xa1c28b8693192934d609f8231126a23cc32884270922075456282870a2e1a4c64a4cab91c6255c15a4ce383b2154c20b83350dd21d541ce849f191a338c15286930a3a145c1438c7d18962d426c4c00308a21982698cc951a670a1c6a9c5170d25351e5758aef05c1337e52a8aad156631f447d8ce9043a074448e88e90a3a05846718331176a2f842e44d1d8d0634741014c778bb212b44d88a5314aa2ab45578ab116ca0e4442b87ed01e21e8410983d70f1a01c40f9874b0fa60b2465883c718ee165a5b1c1d90aa632cc3498517050e31f410e8b63086a337c3574d758d2632526a2cbe915d22fd43fe8c87056233f619c85109aa31e0c67fc451000532ce65988290182225c06d87d29abf281c4e281c3131626344c48d5f183e33fc60d86d503e214ac09182ad079e1d3c13d84d712ea289c5d78a1299ff357c60f809d0f421fb43558935136e070c3f784fd0bce262c4c48b7d19fe279c51088b7197634f465c88d1055a129c595842f001228dc5228cf71aa20b9c2b0842719f933fe6638d5f136e179c6aa858d11ca33fc6a28a111ae935166af8d5511ca163468b8d150bce26dc67b82e704c207e404e87a10fda35142f381ed027e126c2168639048e1d140384d45807600741fb83910ade215c216813f0c72091c40d8070948b309431e8a45038d33de04e87a10fda335c2b08427065602ec0fc8d4f007619442f983910ade215c216813f0c72091c40d80709a9f353c3a280709abf262c0e189c51312281c6af86d503e2151404e87a10fda1aac49a89b71aaa287c5108b2b131627144c48a0703e214ac156874f142529ae20289089aab262c0e189c51312281c0f8845d0482012c2a6852b055a20841ff89b70fde13f44c68b7d12fa27c424689e31206304c39786769abf331c6af872f013a1e843f686ab126a281c4e289b703861fbc2f3898b13122fe46aa8a6b142228c45958b2d0a8a07c464b8c2119ee2cd469f82e711e6194401d8ae31a8929ae0e184fd131626245be8a6b13ce287c69e82ad0e9e284a535cd15198e357c397809d0f421fb43558935140e27144db81c30fde179c4c5898917f235645358cd705ce23cc6a884a70a8a07c46108d471aa626dc66b82e71aa2129c0c985e7131a2fe45be8d331586201415a852307ca0da41558b1516260f4c68b8ae917d209840fc8c2b1a62213c6c48ae917d2058c04e87a10b961c6431c849b048e04fc0388bf5050a1aec6554d89842602e46c48a151a6936263368521102223a41f784410be21ff45fa813f093610b431c82471a1e01c2699cae3198e02743d087ed136e335c17381d50922109c19583f70722215c09f85e70ade10b431c824700e20a1438c82130f1a35442538193131a2fe45be88050a460f946998b1307a6362460c8d6a9a67192404e87a10fda215c09f856f085a18e41238071050a285415583690ba20ad45778ced03a223a4166892f184e0d7c6994d538076007432883f7084e0e44248856f10ae07542168719027e18e41098805048e2d2c03882ab050a12844018b1303e60f4c1668bf511d207446434d47998e26dc66b82e712fe351c68a8b17013a1e843f686ab126a23cc00e865107ee16e41c883710ade2b9c38c8d530425351e01d8d471586284c5968805056a23e4291824107ca226c1b48b7305562c4c1e98ae91b11351e663809d0f421fb43558935136e335c17388f309862cb40ea832b09220fdc38783911a8e0dc2535cd5f0e5e179c5fc89b7013a1e843f68561084e310419586ab126a2fec53589b7013a1e843f68561084e31046898d8694d70b9c47983f7098619441c88b5b16ba00ec2b78ac3085a1c6431c8213048e1e3403888031a761d2c16682c911d21d1c1e380d103a233b45358c19033e0df43908a5d1761355650389c5136e262c4c6898912fa28842c68d5503e1343e40180549b170ad46c1c8051aff0da469b4d4795ce02743d087ed0ade215c2168719027e18e410982470f1a351c0384d59938a26dc4c6898912fa325c4728d558a56117415682411042012c6aa848c9a272ae44db809d0f421fb42b0842718820cac05d81f916b62d740c282871a2600ec32885f3072215bc42b8ced085a1c6409f81d10c72084c4748247059a01c414284a1100607ca689c7d314f229f453d8d130c721afc08485530e02132c1fe812d00c615cc1528b57043a2602689cabb15722adc0b182a1004e10b42e5849b042604fc3c68d130aa604244388071050a200c6748d590e41344e3e98a7914fa29ec38084cb07fa04b40318573054a2d5c10e898098830cac3558935156a0b9c47983f70ca20e4401d885709d204fa6c3cabb15722adc04e87a10fda1aac49a874d09861edc2f9803b072215bc42b8ced085a1c6409f836d03a218e410982c911d2091c3c683c7059a1a0c03880f700c20a1403e892e9abf02743d087ed0d5624d44db81c309fa262c4c48b7d1abe279c5108a1f1a7a32e41568b2b0e9e284a6afc969013a1e843f686ab126a26dc0e184fd131626245be8d5f198e25a450389c503860b042f3898b13122fe44be897b13c6240c1ff826d0b3a0ab41e782410a56167c2fa84db03e2325c610858d1b0e28445188cf7030a31046638a11165a0cac4db8b351a7e0b9c1fb83910ade10b431c86bf0212154c3e9870109960ff4235893d0d5e))) (q (q (ReplayFast.packedGroup 6 0x36ae66f89a516ea368a678c9b7198602743d087ed0d5624d447982e71b2233c42534d77936e2cac51b8705005604c427c8ae318620bd2595ca2d16553476661809d0f421fb435589350e9a1edc01d8cdf1af134861fe8d2106613226555803b0e822fe42498c891a3a00ec2498c890939348e1ad809e9a7f2bec69f4cf18a8a26944e28c969b5b11f4002840512e936865da881b0b9134fe69f8a2b145a1ae415a8c371abb0da411f82aa99af130c2f983910ade10b431c824700e202744db87a10fda1aac49a88f305ce2adc55a897907de080c33188e903a236dc6128745105a24e269fcd3f19ad36de5ba89c5134a281c0f88c21013a1e843f686ab126a1d344db84c30f6e17cc479803b07220b9c162856f10ae2ae409f842d0c72091c038881b19d9330e3a082c10bce26345fc89b71362330c1738db70766273434e8185197a338c6ae8da1074e36b41988c510dfa2f8454f85d9095a13ec046862305a222346788517050e2ab45578ac5158e36cc4028d23166e2d6c15a85230fa60f9465883690b2e0aac11f8b13186e2c7c0c28cbd1b5a1bf46718331153e2f845dc83a7136e330c1738b7504ea35dc51586b90f0a3674196896505920fbc238849912f21f14601839f1b561dac460822f183e35ea6bbc275030a36b437e8aab19c60cc454f8be117720f4c0ab8595065a259416483ef08e212644bc87c518060e7c6d5876b1aee2302691c9b705ce176425684fb011a188c16883b30dfa2aac34e87b71a461d2c2f882c907de152c4b285950f7231c45834cf1830a1a4c64a4b07960e2bfa6bdcd7b176a36d26c6c7e5109a1a8c0ea8ac3100a0ad46c6866e9aef32f41d389b719860b9c5ba8c1f1af6306c6c18d77058e33c449a4dab884e34c40ea4d77983e32f41d38c5116ea1aac6bb87ed1b061e846d54d839ae225d46c18ba9013536de4db8cc305ce337c16085e717f226945ba8db70082145c2ec8287095a2ab455784fb030a02345b18ce30c4625a419882d113f62ee45f0888d1b4635e46d98805087a2c6c58f83e50a462d6c2618d2311e602dc49a88830d560d043f687a107ae01c45518d5e9b6f1a4c64a81849b6b2eb44ba4d7997fa26944e28863192e216440f854f126d35ee6288d7b1af1348e2ec84ad09f6023431182d109861edc479803b126a1aac3f687a107ae01c43a28d2296bf2d7c0dc4da194a636826aeca551b4334cc64a4b3b887a0f342bb8791163936ce4028ac7158a06e432483e50a4636ca65dc745118125f65fe89a516ea281c4e28b7d12fa32ec59d83ff055a18942958da099772ff450389c51976234449b8859036a13ac6ae4db398920ad44ab81d511c636c633782229b5f1aac0784dad83b220f464a4dab87ae17ac0384da9966a130a6d3c2ad001228da6d2c7e50985368e5fe8a07138a1a2c2a28da190b206d40f84d9f8a8a07c26cecaab18161ee26cdcaad155e19d26cccb1f07ca148c4024d978be60fdc26182e70fca363c3514d9598360d0a61dc5ab1981364e5088b2d065617cc1fb84c305ce34fc59a4d81983625d26c3c4bd0345344e24086fc96e72d6c2614d6b8ac2109c32887b70be62d6c686cd0d050d35d62b787190425360e58a85d11652360c15a4d379a6e201265fc927093931de24e8cb998fe165269ec7d30e02132a4f3c09b07a62c4c2e84d618c920f946b04cc197de18dc6604b6f87ee0cac58b8d8b06e20aac2d58b1307a62fcc3cf8cc09b1f2bec57e86b9056a20143c8866f079a363a663c43d0d721e441e64b1f894e08fc155864906d210f415a83cd0aee1e4458f4d8b884e2c5c2b08371157e362a6aacc3f0ac2109c19585f307ee130c17387e51b221a8a66fcb75038627144d28a0719be1b540f8852b055a1d3c6aa8a1f131a048c1e7827b142635c660d8d70996f138c65b4cb5831632d268acd1500392cfe11b8b3e965b331c5964d179a2e098258bcb170b7134c6663849099070bd464182729abf13e41394d358be20ce41014cdf99be34d46af81c30bce26246988b6f030934c60c28d35183e26dc6af8cc305ce070c3f784fd0bce262c4c48b7d197a0e9c6288d77126a23cc69889e7116e32ec69e8cb911a20ab4253842f001230fc51b8561148a109c6bd4d31998e26dc6af8cc305ce179c69a8cbd074e35dc49a88f318a22d8c4b4872f03861fbc6ac8d7b084e12440ea8ac5050e145c3498c9496df331c5088b2d136e330c17389c5197a0e9c6288d77126a23cc5958d7b0a8a325a6bdc6511af600ec3f687450f422dba69acd5f038613f44c5898916fa34d469889e719722c6c21e864907ca31dc0c289b719860b9c65e83a718a2176425684fb011a188c168888d18920a1c28b8693192934c66aa81851abe34d466388e5184228442f38bf91a6232fc1b8870f0922075456282870a2e1a4c64a4b19894e2c6266fca210b1a355263bc523100935ce6b987f8989328446244b37998e284459b4d31997a0e9c6288d111a6134d60e184fd131626245be8d3513ce287c69e82ad0e9e284a69ac185198e35544728c21136e357c66182e70e820b045fc8cbd074e31442ec84ad09f634d465e83a718a2357c5b189690e5e355466185e717f62fe463b8d5f184207642a9874105822fe44bf8cdf050e145c6ba4c77827e31dc14385170d26325269ac03b1a6a07642a9897f19be) (ReplayFast.packedGroup 6 0x33a449c8d3b18321ad466a4b2b83e214ac0918545055a0f3c2538b2b0dda09ec6c6843d0aee2a9c65c8c7714d5335e038824710e218e4216856f07220fdc5b2832b050e109c08485610aa636643e9870109960ff4235896913f6368a688c9c5134a325a6b4c81b0e8a04fc01d88571a2a35a2535cc4109d20f4c5d68975000a30645354b5f850a36844978d410f05312640283d316260aac1b48b37050e042435f8639085a15bc1c883f71b260cac4be8426966f2b1c59b82b4997f345432883f71a1a327e2138d31193d32e66058aab124e32e465f4cdd936e0b9c1608cbd06622cfc49e8cc3013a1e843f686ab126a337c66e89a5138a151464b4cdd9b3230e42a98d7913f61f4c3808cdd12d1329e1fe846a99a3328c0064d59886a30d42cb4d9196ce259265eccf10fca1a8c0c28cc3013a1e843f686ab126a337c16085e717f226945ba89b7136232f453c8a7b14fa34fc2cb87d30ac22d6c61a8427050e10d419586af017624f40fc81630542009c6c78d9100e221c408485530e02132c1fe846b1b4627ec4b44cbd99e2330c04e87a10fda1aac49a87410582179c5fc89a516ea281c4e289b705ce345c0fc8cbd1ab236642a28cd116ea269466189b705ce32f404e8a07138a15140f88ca70f421fb44db82e70e8a206c01d8d1507ee0e4442b86d5027d329e5ba89a5136e0b9c6618cdf0582179c5fc89c5140e15140f88c21153e2ee46d186d5140a04c427c8ae304e625e41a083ef1106080c40880b7197e01346288d9b00aa00ec56a8d151ad234b2668c1f100e230841238639085a15bc24d839107ee345401d8cd103da1b5409f4cd18daa04fc5da8759197e33442e44d9196b62a7c5dc8db704e60cec16487471761363e2538b2b1b1e28ac6c84d9996563662628c0251a3b16ac4974d0f82da343a596ca11165925f65a58d8a9aef198c474869106760b242a58bb906e22afc0128ae70b562bfc5f980729ab302743d087ed0d5624d44db82e711e62a7c5dc8c0b15561584213832b0ca20fdc01d83910ade215c2168639048e01c46ac87e5109a2a7c5dc8a07138a15140f886d5027e36843c181d504b605b400182729ab3129c5958d8d087a0f342bb87911b6e09cc4bc83ef12ca16541db8493163931de6058aab0926107463b4db782da2d7265eccc3013a1e843f686ab126a26dc65e8b2b1b3233c454f8cbd136e330c04e87a10fda1aac49a8b2b17720b042f38bf9134a27142b08d8d084e10f419583cd07ee1e441c8856f085a18e412380711b6e27ac50283bf192e23946ac852b103e0ab44688009085e35dc51586b909f22b8c040827312f20ce4098881105e936de66f8d789aef30945dc8d77102213e41f7897904e532f64d289c50a8a325a678c185198602743d087ed0d5624d43a6888d0e820b042f38bf9136e130c2f988f307220b9c2b78af715f6333c21686390d7e339c1988d3f19e232f46128db70a56207c2a282ad11a2129c595800908ce25f451586b90f220f3421e8db3050e042441e86fd140634726dbcc25098617cc1c8856f085a18e41238071013a1e843f68857134a2dd450389c503e236dc16281d1027e23a40b08da0997b179c66184c30be60e442b7842d0c72091c03886bf013a26dc3d087ed0d5624d447982e7156a1d343db8185197a0e9c628888d17f226945ba8a07138a00ec3a28ca7145628b46248109050e2b146888b5e989326dc661809d0f421fb43558935098623cc173818514f21f4c53e8a7b0aa61c0426583fd025a018c2b982a516ae08744c04ca79986130c2f983910ade10b431c809d0f421fb435589350e9a0b040c289b711e60b9c35f8ce7066234fc67888090fa629ec53c888d19be26945ba8ca702120a1c5628c7d18922d7c10e8d9116ae129c152857300c604b41fe84cb0e02120437e8a031b45329e4db8cc3013a1e843f686ab126a130c47982e7030a29e43e98a7d14f6154c38084cb07fa04b40318573054a2d5c10e898092fb330c04e87a10fda1aac49a874d111a337c50389b707a628dc2bb843d1b660a1c084883d0dfa280c188897d01ea329a69fc80515fa148c69f83e499cf20240a18a7b19b6339c2a9821d021231f41434cf18bce330c26185f3072215bc2168639048e01c46788745184a02744db87a10fda1aac49a88f305ce2ad40c28cbd074e31443a6888d17f226945ba8a07138a2a7c66b85e71986130c2f983910ade10b431c824700e21d1461286bf136e02743d087ed0d5624d447982e7156e2ad40c2874d111a337c1608bf917fa26946c281090aa6336c4b489fb1b56367c5958a2b1b1e32126cfc9b7198602743d087ed0d5624d426188f305ce061466d85e70be60e442b7842d0c72091c0388745184a2adc55a874d111a337c1608bf917fa26946d584a7165636446424cd7850e2b146248b5f19ae28ac6884cd7936e330c04e87a10fda1aac49a84c311e60b9c5dc85f3072215bc21686390bce091c03882c117f23644253854519ae13e41394cf1898626dc661809d0f421fb4355893511e60b9c3a687b7111a26945ba8a07138a00ec6788cc3013a1e843f686ab126a130c0c28d851a3a27ec4b44cf1850e2b146248b5f19e228ac0568d9f1b1d34466c7854503e2095c6884c85990a25e466b83ef103e080c4688939126e35ea642ca9f190a2d7a6bdcc1710b1)) (q (ReplayFast.packedGroup 6 0x320c1988861086a32f266dcccf0aa620f466d86fd153e0cc2688cbb9105a24e41cd820305920fbc4b689790be234426b5cd3f0fa629e453e8a7b013a1e843f686ab126a1d346b585530e02132c1fe812d00c615cc1528b57043a2602688cc511a22227c6cd805515ba2b22641c82d15d230ac6414d1182da344265ec97b168e107c4124d618bce330c4db82e71a2e07e40b182a1004e35dc5a58071013a1e843f686ab126a23cc2618c390fa620145b681430b5e0cd43748755073a148c1f28c491b3209d42a28da30d3a32fc01d8d61139a0ecc0c28741058226345fc8b75197a1d146a58d82997b32f454a8a9f0662127c152882d1b461a744d289b112fe2d346444cbd89262fa42ca865312ca23a41f78441093217245e78d0e9a232b245aecaad155e07ca63bc82d18ed2d2e12388710c72042421682870ade2d941c84d0f97d2107457487fc9aef368c1d981851aee2a9c6d1869d136e0b9c66185e71a1e01c41238639085a15bc1c883f71a2a00ec19581850aa625ec5fc82c10fa61c0426583fd025a018c1d98b4b1556109c6988bb9124e16544b283ef12f209cc5a08ad103a92d2e1988861086a2d1c20f88249aef1bf441e8c949b07307c16381ed1b0604fa6dbc2c912da2b22687c55312f60b040c287d30e02132c1fe812d00c6343c4db8cc3013a1e843f686ab126a0b9c479897b17f2179c1608741030a368c6db869d076635dc55181851b460ecc5a58bf90582368c1d98aab16ba249c2ca4b4b8dfa20f464a4d77807619442138b17165a2ce45518d31177235dc0ea816d100a09cc5a5897905560fbc589896507a6344455581570b29344637e883d1929343e1988861086a2d1c20f88249aef2ee46bb8371004a09ca5aecbb912ca0fbc4bc84f904e536de2a9809d0f421fb43558935136e0b9c47984c30ac2109c195865107ee0e442b7842d0c72091c0388db7066233c63e9870109960ff4096806310c210d45a3841f104936de34e803b1b6e2ee41d98cf10e8a20b46db833b12f2000c1a082c907de096c441817304061e0c05b88c1125e01545ae82f1088e343c24e893918462a1c43b80a299e309cc54f86fd107a325266bc1651199368e6d18cc30bce335c03882470c7210b42b7839119e234fc5b28287136e0b9c68b81f902c60a840138871021232f46884da399e2330c4db8b75134a02743d087ed0d5624d46cc8cdf1b4533c666185e719ae01c41238639085a15bc1c88cbd19e21f943518185013a1e843f686ab126a337c4d28b75136e15845ad8427050e0cac05d83f703f20b9c0b18ccf1b1e0a840138871021220f437e8a031b45335e6788cd71a7e2d6c1438561084e0cac05d81f902c60a84013857f0e5a06144d88a790b2e30d421a86af127a1f4c65e8b2913f6280c37e84810e02132c1fe846b12d12ca64db8cc3013a1e843f686ab126a33c466b87e50d462dd44d28d8f19be368a6bcc3390f85335e5ba89c5134a281c4db8cc3013a1e843f686ab126a335c6cc854503e230846bc82e7197a061416085e717f225ec59489f3140a280c37e858d0daa35a4696833116da120464b4b2996ea26944db8cc3013a1e843f686ab126a335c6cc8cdf1b4534b65718131177213e4139833b12f20d0416483ef110625b440880b7009a314402a8d9b15aa2b244028d2d142e2ca41c882ab07ee2dbc683832a96db0b9c68b81f902c60a84013857f10122db435f8b651a09320e5dc84f9109e320a59ccaf315f20f4c59c82b499af35e4661809d0f421fb43558935136e0b9c47985611872109c195865107ee0e442b7871919ae30846788b351b1a10f4661809d0f421fb44db82e70ac2109c19583f70722215c6bc86ab126a23cc328803b187232f466f89a516ea163436a813f1a22368c253857707a6213c6a24cd799e22dd44e289a5140e07c440f88d1126e00ec3a28553197a337c16085e717f220b466b8bfd19ba21644fd8a0312d21bf441e8cb299af335c1984cdd9b6e2ee407c8213154609cc1a08883016e3372595c3930d3e0b4a652cca50f8533766878b5c9a2327ec50186fd107a32cc4b44cd7830a25ec64b4b3594222cd264bc7d30e02132c1fe812d00c6218421a8b47083e20926bcc9b705ce330c04e87a10fda1aac49a89a5138a35e46cc8545192d35e665e8cdf187235e44fd8a030dfa20f46598968997b33c43f286a3030a330c04e87a10fda1aac49a874d0e820b042f38bf9134a2dd450389c5136e32f41988cd7156a2adc69f8d8f19b6339c2b085450aa61afc21381f11ad618e4195842d017607e40b1849b0542009c43880711a2200ec3a286d5027e368424c83ef0406241449c4cd7858232f41988b3f127a330c04e87a10fda1aac49a8cdf0bce26945ba89b705ce345c0fc81630542009c66b8cdd198602743d087ed0d5624d44db82e7058232f41988b2b1b321f4c661809d0f421fb45ba89c5134a281c2a281f10daa35a461086ab126a23cc59f893d19be368c4f989fb026232e401d8cbf0aa61c0426583fd08d625a2595ccdd198602743d087ed0d5624d44db82e711e61584213865100761d1467887410bce26345fc89a516ea281c4e2897f105a2cac04e87a10fda1aac49a88f30ca200ec416832b07ee0e4442b874518421b5409f82851b4221540b084990f060b2447483ef04b603440e8820311da) (ReplayFast.packedGroup 6 0x2d1259bcb371afe2d6a68ccaab18161ee26a7cab1155a2ba42db873c988b28d45ac8c4505692d560ec855296af32540c24b2194fa29ec53c8a73063e2c845ab884504ce2cbc3638b5511f531560338b890f1d2c7657d8af7162708fc5898c371639333606d8ccc99b711441a84b418ee22d02593ca07181627e45ce842b164d339e2038bc71139365e6058ba113ae277c29d4b9b98162e845cd4ccf81022b8c5fe8a53065a0034164825b12760d4408b889512462fec370885e9697298c5f389c50e1600ec3838bb3036d2e6e3f08b9b0a7535ae5dc87c518b62d22662ccc5078d31765ae8c5d169131ee1a58c7b169132fe60d8ab3155a33a449c8d439a8607426b0cc03073d368e6d1869d139a0ecc0c28cc30582179c4c68bf916ea358465f8d3f0ac2109c1958d6b017600ec0fc8b4b145a02743d087ed0d5624d43a6888d1a7e1584213832b14562bec35c8ccf136e09d46cb879107220f342b7843d085a36cc31c82870d7e091c673810900e20cc466d883d177213e437e82731556249c62a4b4b9696307c6a781ed1b692d2e69f8561084e0cac05d81f902c60a840138b4b1a322adc55a8a7d14f620b449c839b04060b241f787470be22d745d84d1980e2091c4388639021210b41438d190add2d2e3e98a7914fa29ec2a9870109960ff409680630ae60a945ab821d130132fe6b08da30d3a0ecc0c28cc30582179c5fc89b712f60b9c68b81f902c60a840138cbf00762d2c6d1869d17f226342f382c10e82330c0c283b3139a358465f803b136e0b9c68b81f9013a1e843f686ab126a28b45158b75136225ec6418cf71906368c34e8bf9131a179c1608cc3030a0ecc4e68d61197e00ec4db82e7013a1e843f686ab126a2dd46888c391b3209d44168aa31772345c0fc8a39191a0fbc09b8d7717722ab455781f3016e220c27c834104e535de14381090d7e18e4216856f09360e4429983f70656109c58b8d311aee2be427c827306760d04164888312da02dc497805518a20a141b88ac9027e36d45d58447000a101423e4d119b461a745fc85e70582330c0c283b31ac232fc01d8aa3030a32341f78d110dfa20f464a4cf7866233dc6cc87d304ea199456e8a93152a33c4402852316da20b41f28c41193e312414382b502120da435f82ab0c7208fc2168c370ade126c35c85331b1622ec6d6820307de12645538b14988326dc173832b07ee0e442b7842d0c721afc084828715622d742f883ef14423102678c5530e02132c1fe812d00c6218421a8b47083e209256ec9b70f421fb4355893505ce25ec67b8d990cca09d43e98d1703f228e45168a2b16ea281c4d88add100a148c5b6882d07ca33c41f784990be22d7414381090d7e18e4216856f09360e4429983f706562c5c68e8d8b074a30c462482b506d20aac11f8c370d7236b441388830696363458a4cf1936e25ec3e98b6d1a221bf4240870109960ff4096806310c210d45a3841f10492d2e0388247169618e4216856f072233c44db82e707ee0cac62487d316ca06144bd8add06622ee462b83ef12f20d3c13987c515a20c5c5644c579a22315a678c553154633c41984cc1907a1bf258ac6fd09021c0426583fd11823684096813f00c600144ba8861080a10d423e8c3505d2165a6d6c49d0f1213a40f08dac9893109c6988c489b172c5c5168bad17562e9409f8d8b06e20a1458a8ae71982026a6d6cdad027d321e2748c869a3b28741b8879f1a392b762a9870109960ff4096806310c210d45a3841f104932f611f85d099ef26dc1738c390aa633c2620c1370406029c2c989b705ce28e450389c506560fdc1c8856f085a18e435f8109050e294c52a8aad158e29fc39e8aff089e31043c48bad18620e92646cbb912f213e41394d119556259449385949907368c34e8bf90bce0b0466181850766358465f8745007532fe04e87a10fda1aac49a89b705ce23cc68a8651197e0fdc1c8856f085a18e41238071190634441988c8d107a2a9c37e4c838aa61f4c38084cb07fa04b40318a3912f6320c2138d31177233dc2138d3112ca04dc6bb8d8d18ad320e1988861086a2d1c20f882498932b0c0ea4d11953e1bf441e8c9498af1bf441e8c9499ef0fbc4bc827302da07526c6caab0b2a049c3dc4d7795fe2b0c0ea4d619b461a744e683b3030a330c16085e7131a2fe46b08a7914f629f469f87d30ac2109c19580bb03f2058c15080271ad600ec6bb8d3f0ac2109c19580bb03f2058c150802715ee0f4c5898ccf16ea26dc60f874500e2091c438863919ce10b4198856f17720e442f98d931aaa130c6c68cf7094e2d6c38785d1183609d4143897502122ebc5d4883d06e2026c37e888112962aac54f8c569aef35dc69f8ab7156a29f453d8d11085a15bc1c885f309862d6c416893907360b243a38bb09a232bf455b8ab50c721afc6738d11066135de038824710e218e4216856f072217cc2618b5b050e04242a9870109960ff409680630ae60a945ab821d130135866d183b3058226dc5b68d610dfa12046bb87d30e02132c1fe812d00c606144bd8aa30662218421a8b47083e20926bbccc3013a1e843f686ab126a26dc17388f3098635dc61c87d3100a2db46d183b31ac21bf4240870109960ff409680630bce1a7468b81f902c60a840138b4b00e2148c1f28c49197e00ec0c282c117f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2dbe000886d067d2cde59b8b6f000215ec19f4b6f8f8e0c540654b378196057c19f4b13984e0b1c3a287169aef30bc1384b2f98fa087452a8a530c2224744228b2f11f528165028a73158e2bfc2a582c909de27146bb4db398722d1c21a8184940b2b1c5f38a7315fe152c164832d100a2d5c34980410bb212b427d808d0c46281417382d1111a36cc21e8b130ba20aac59b84c311e624d435587ed0f4202740ec883d0f6e00ec5b78d2d1ad22a04610855304620f345368c39168e31f410e8a5514a62d2c5ab809d03b220f42a98c39168e31f410e8a5514a6129c61b890d11421ae43e9870109960ff4096818500c610d46848cb119c615cc08a8597054a36645a8891d0a3a314462b4b4b8aee0f4c51586b90fa61e44380890d0cca132c1fe812d030a018c21a8d091962338c2b981150b2e0a946cc8b51123a14746288b4b17ba2daa5a5c7d31746308437e8293169627ac64d8bad116604fa5a5c5530e021abc49e84cb07fa11ac1cc87f312d12ca61498a030732277c64b4c5193e62a8c5548aa7066217dc62886fc98af315c5ee8b6a98af16cc5ab809d03b220f4349804107ae1bf45d0829308660e641b1802b0d02280c60f8853182e315c2fb80710c1e31725b5cc0b0b2935a66b484f5128e2daa6b4c3d30aee30dc35c886b06222dae37e809b154e2f7c2ca4d2d9a5a2dbc5ab86930082176425684fb011a188c5398a0505ce0b444028b1305562cdc3db803b098623cc49a86ab0fda1e8404e81d9107a22346d985d1158e2bfc2a582c9065a2f9c5b58b5703b220f46d9843d17ce30dc2bb83d309ea251c37e809b154e2f7c2ca4b6b8d7221ac188809b0dfa2f7c55385949a5b2d5c34980410bb212b427d808d0c4629cc50282e705a2201458982ab166e1edc01d84c311e624d435587ed0f420274118888d1b6610f45638aff0a960b241b685e11a5a2dac0ec85531b6610f45368c7d14aa294c51583d30fa615dc25388a1030a342465881150b2e36642d98c970bee297c6314b6b8d7230dc5b5857714420f4a631cab1155a318a5b5c3cd15662ab461b87910aee19941e98ba319362e445d6813f176e11e25b7cc3116ae1a4c02085d9095a13ec046862314e6281417382d1100a2c4c1558b370f6e00ec26188f3126a1aac3f687a1013a07642a9888d1b6610f45638aff0a960b242778be714da271463e8a5514a62dbc6188b570d2601042ec84ad09f602343118a73140a0b9c168880516260aac59b87b70076130c47989350d561fb43d083d7013a08c44468db30ba210f41e68ac715fe152c164874b0cb229b46108a81116604fc5b581d90aa636cc21e8c7d14aa294c51583d30fa615dc25388a1030a342465881150b2e36642d98c21186215746b48c1f0a020f2443180710bee1ce45548b4896d71ae461b87910aee19941e98ba3175a28845b54b6f9a5a2dbc5ab86930082176425684fb011a188c5398a0505ce0b44446880516260aac5638db3087a30dc2bb83d3030a2cdc26188f3126a1aac3f687a1013a07642a987d30e02132c1fe812d00c615cc152831f18fa08745a8891d0a3a1b1c6848a5314aa04546cc8ba3079a1e44332890d186220f43db85d115fe152c16485e109de27145588aad14c62b8c39e8a210bfe2ca45b585f70dfa2e245a58a0300bd2dbe35c8a2b07a61f4c2bb84a7114206146848cb1022a165c6cc85b3192e17dc52f8bb3036d325e3858863005534b65ab86930082176425684fb011a188c5398a0505ce0b444028b1305562cdc3db803b098623cc49a86ab0fda1e8404e81d90aa608c44468db3087a2b1c57f854b05920db42778be714da271463e8ab3155a295452985e90eee115c1e9813f0aee33a45db84a7186e307c45086b90fa606146848cb1022a165c6cc85b3129e1c2c0db8a5f0bed35a66188aaf155a35a427887e700e2026c044852c9ad32abc55685010792218c03881f305da17da502ca6d145e0f4c5ab86930082176425684fb011a188c51987d30d72281461b888d0aee10f46d94a0594e629c4537874d05a224d417386ab137a06143f685970f420274658497d98362acc556812117e21d92596c427165a25f44024b2998622e8c17c8927013600ec5d285e91935363e2d78334987f28d45198a2f187d3226603884296872d0c1334b31980208ba61acba101ea27e41004c4d830a29e45398435189a30d45984cb581b632d25a6ccef035526964e281f09b072ad455d873c9a971aa45e288c098af1abc49e85410182225c06d8553107a1c0437e84cb1732348268ec91d0ab52c56468868d13e136b602e83971865362e2a1846c9893301c2ac4c9f8ed60ef2620c74d126933c635587ec95bb27841034c5197422e6402f842107662d12679ccf3056935de5f38bb314c61c1c0db4b4b968a2d2c1334caf813a1aac6574c8d982a2abc55882a6968330145a04c6395c6318a6ccc045090e0534597837f11f5320654e873d190210fa5adc561084e0cac05d81f902c60a84013857f10121cb435f82870c722d6c21684c30ade17cc1c84c3981ca107c3ef882512f62c42688ca11187f30fc58dcb3918852c7e58d8b1e99ef1a7c1c94c838a2e085258cc93d0d5d2d6621e8a09141a28bc5198b591632174413a809b175206626bfc4cb19b333642b94d6587a61ae43c88d64968b0c7c46d86c70c8a) (ReplayFast.packedGroup 6 0xdc2669ccd306e12a06173847d150223cc02d4d1585ce00ec68a83f6965b0b9c2138ccc96472c8c1734b4b96960b441734d699ad208c409f4d49827e2cb46a44b1d963a172c1094daf842636bc5b64d2d850e01c469688710211320e14386fd190632da685c2871a160422766c0310b2d35ce6b983d2997b32f404d4d179a2e14cc23e4ecb8cf611f26bec0711afa354a6d8c8051b62075269ccd3910093b2642681d49a6334c40ea4ec78076109c3284d1380761f943db4987930e344a509c69f11f2284a4f8c69f0a9a27c2762c69f01b93b0e34f8756971b150c1aa8b8c9d83150c1044ebf8a86249275ec54301292bfe095876315fd3aee09588d702092b2609584df15912a76095843f15393ae609589769d6f11440d48ac89d6b114407e8a9c9763114436d8bb09d6711440734eb188a215b2757c45100713ab622886009d5711443424ea988a20f7a753c33901662ec2752c33904593a8e19c86f69d4302fc3ed8b8c938702fc3c089c2934b02fc16589a49d3f02fc47e4e9d817e17f274dc0bf03f528de46287cf146d326e462847b19353a6646285f89d2f13743928a9c94ff13742608a7e9d2b13740be8bb09d27137447b4e9189ba242a747c4dd0a7d3a3626e88729d170d6c2a58afe9d130d6c3718a7e9d0f0d6c0b94e8586b6221a741c35b08e13a061ad893a9cff17543a78a12960f17541938b069cfb175411589c29cf717543764e798baa121273bc5d509e539d62a78347146d39ce2a78019171939c62a78569138539be2a78211193539b62a7881f134930e647d85f706fe053268ec8fb0bee347461c4e6b8e4e20e457f4e698e4e004c5644bd18e4e22bc5e84e678e4e143c54e4e658e4e097c53f4e638e4e17b45d84e618e4e103a638c24318e1397e3b38c9a9cbb04ec64d4e5b8cca326a72cc0d3146d395e0d08a369cab136c51b4e5387f6284a728c1b11719393e16e8b8c9c0f1dfc7034e4d841e27c2725c47313e139264198b069c8f048c4d24e458e922692721c52b134939062a289a49c7f056c4e14cd58376335271ec13715fd38ee16f8afe9c7311dc57f4e378faa2b2271ac18114fd38ce4458a7e9c6316445d84e2f8f5e238a716c1b9111938ae3d0809c9c530f6c08a4e278dd20b5a59fc93d167d388e2438e229c4b2114711c3b11679306e5fe85f107de00542644c5d9822317263bcc2518ed325e6128c96997f309465f4cbb980232ea628cba918a130ee6088a1515ce30ea6d0cc011b4136d660d8db49c43306c0024e1f9856248a70ecc2b0cd9386e61586169c3330ac1c24e17984a018270acc250605305660a82a69c27305421b4e11982a1c82707cbfd112938365fe85989c172ff43df4e0996f61b92703c9f30929381660f85629c07307c1124e01980e04326ffc9c70ef137f6603880a9bf730bc2514df9983611e26fbcbe7036d37d661786ee9be7306c3b24df198360b826f7cc250c5137b661287889bd730041de4de99802022a6f3cc250939307660e80ec9bcb30441c54de3982224ba6f0cc1103e5377e60880549bbb30042e44ddb982214b26eccc2f127d375e603821a9bab301c0a54dd3984e1e6a6e8cc2f0b41373e61780c89b9b30944a74dcb984a071a6e4cc250a01371e61283629b8b306c0cc4dc3985e0c1a6e0cc2f0c5d36fe60a83e09b7b309431e4dbb984a00aa6dccc110ad5357e50a87ba96c72ff442c4b07938e1ed2638ca3b0e5135ee60a86ce990b2eec0394d9f982219d26d5cc2b009936165fc84b894d72ff40c44cd59476250a62bcba118ad34ee52c8bfb0f152dae5558b6a99672adc61186c4986b302c61a49a5940e26925accc1b16b12b766028adc9b3b2f746ce4d9b9822366a5aecc1116b936366058d8c9a8f306c6a34ce9983633a2673cc2f19cd352e6008d4a99372e8c64d4c55985e315266ecc1b0f962e2c26b4b4195422d026aacd931aa92cde59b8396966b2aac5ee8b6a979b30ac17a4c8199022f346874c8197d2294c5588aad15d231e416c8a61083a094464084dd13c6169c26a4d57827e215c3f64d0f94722ac45568c791a1e355c1ef4d0588a215d2683cc010b3200541a8833908a2126429e88c1150e1e22628cc1b112610a44ba4c579816017c11a853a9aff309c38b497d976a25f25a2cb2f0a3a2d1415281849a4f301c3984b21955217fc5308b489667301c2244b119552259455582f916d5313662686930fa6076428b855316222ccc380821d022a132c59083fd1a4e0612599c7d316661c046bf871e96a30ce43604b9b8fe627e45cd4d9988fa1fb433d86aa99c729bc5388b4918ba1964658cbb106b61d1a684c65912de0d6c39387c90a1e2a7452d89e309a930de52d84d498730a4461c4cd78dd21d541ce8cd69a5b009c1508b1d82c62cb60fc8d179a2e02ec1958b2d05562c742138d2d0ac132de65b87d2999b0cac1fb4c4d8fa633346264b4b8c462a060468d6989f62db625685d91aa52d6e0a18987930e2d6c61f8b6c9a5b30fc17349879a7e2d6a6a9c0410d262d5a64acc950d26145c52a8286968f2d1c0c24c95992a061258fc649163e10f2588cc7d050d312e6258d531621312e5298286968f30e421a8b46962332540c24b3d967a2c426c9ca2d146a364a5b7cb6f1896261c4c04b6f930a23ec59bcb3716de032c428833e96df2dbc3e3879d0195)) (q (ReplayFast.packedGroup 6 0x27945fc8d8f14e62d941c88d03155a38ac6788b2316a6179c1608cf519ca1fac0988ebf1bc527960ec85531a793afe5518d6f9ade3b6273bcfa11f3e3ce47dd4e49958e3e847cf8cab1406271479f8b45137226ec724810b0fe6356c77b812905a6119c3a88e7719ee3afc7d189ef13ca267c0ff89930a4a26440de8b07149a07741578da71cde2eb45d28e049ab7129c27a83111ab53f2669b8b1f0d1636cc7d18b189f8f2b1c69b8b1f121a30fc5018d8f19b234f42a981d91c5633c45918fbd1df23d9c5c78b9d1732311c6728ae91f853926486868b140629544dc89bb1f461fcc085899f1dee389439989911c913f1669b8b1f0d1636cc7d18b189f87311c67986a517da070478e8fc1899e373a688cfbd16e622844868ac515823bdc21989df1b7617a46888d3119913ef65b98ac515823ef27dfcfbb121a27e45398ac515821fcc69e8ef70aa607647158cf116462dcc7d48fbd89ea0c446888d3119913eee5398b1f1a6e34f45b98caf8aa62c8c65781d89f7333647684fb7931e38927dacab1155a2b8c3ac873c9f67295463e8f35987225fc4c189851e693e9e4168fa69f633b4469e8cd89f5f28446988ccc9f5b28447d5cd3119913ea65628f5a9f4f35045fc8b5c96ab38ac5aa8d3c9f4b2d941c88b571ad2355c6b9cd7316453e8e4fd810b16c53d867d08ac515823d82689cfa1158a3b246894fa196ae31045a58cf11ae53a5e74b89e309ba169c61b4df995662ab45fa8df89f3f38b45628db0990b2b9c0378c84983b2acc5578c1c9f3b13a43c68e169f3729dc53a8e629f332af46644d939b262ce42b04f97987e15827cac05d166e3a527c9c5e909ea396a7c8cbe31dad3e3e6fb8f749f1b29c45378bb09f172b0c6984f89936e26f46a68b429f0f0d9c77a4f85930e34f27c1cdcf194a2f3273dcd7d19e217cc5918391189a340c67a4e039b023884701840505ee39ec60c4e039b0238842028e029f0335345a14d539d9e35645368b4296e32dc46a94f7f995634e27bec74503da3dee6ab8d7c9ef316cc6e34f779e4201ec58a4f759da2323a7b9c42107663dc67668c8e9edf356476789b116853db671489551d9a26c465b4f6b92fe260c76a4b4b98822d2c6788f699c5631327b3c90d144217a42448e5b17123be27b2c58d19353d8e5d78f109677129c59d4f6194223d7e7648cd29ebb30f45188c429eb734c47634f599c4236d42028c189eaf322c6654d739c563d42717c90d094e3a7c61e8cbd00422e9472f4f399e7228d45198a2f1c5e32ac57a8af91ae53d565048a0b1b9619a46e44f53937a35644db8a6d1d9e2d0a7a8c1d91a66154c7a7cce11e7d3d365d98ddc9e8b3d146234f43936e2d0c7a189bd1d9a323c5978d0b1a9a154c6704f4199b2342c7a04f4b94ca299c5984f49946628bc7a3ccbd13ce3d165798c4294a3261c69e8cd9137a26dc6278f3d9e7a353268ecd1d14a217dc308814c94a329444c04f439b1e335a7a0c5531a79358632c80151d062d9c6b0876b16613cfe4de89b716893cf67688a6d191d3cee4e089bf166e30ce0ff8c329e7328cc51784a71ab53cde79b89bf137a26dc7688d4d14ee29d45368981191e324a79bc9bf136e313c5a18a7114de324c4c04d07984a341a5afcc1110362d7a636c9c517ce31b2711c05d08ca209447d85f7049a1cec3338e229653302c6128b28986701746194d6b954230146b54cb9954e309465c4e2580ba119441288fb06fe389279ac05d08ca20942fb80451c45327e6008bd7193d3cce5d08c0b06ce14ea6afcb7f0d3e003c6af4f3193c61a7c2ce89029e5f2dfc2a189671abd3cb65c085430ce21872697ca390256234c6974f2b88a21bd461b4f29970202fc40c861c9e4f278c05f818d120537de4e284dd052a37da792c35b0f9230da791cb810baa013c30e4f2193c617541ff89029e3f2dfc2a786551abd3c7651c8727088234ba78dcaf10e4e1b4c0554f198e4e033461b4f17938a1c9c3f18df69e2b2dfc0d28d5e9e272dfc1978d5e9e232dfc0c98d5e9e1f2e040f5861c9e1b278c13689029c1326ac4478e089e1728e40808d2e9e1328e404c8d2e9e0f28e42e98d2e9e0b2bc42c580aa9e0727143868df69e0327140748df69dff27142128df69a8b28e42db8d449dfb299c5ff8106969f27846028b4e981f303c1b94efb9742302c3404ef99742302c02f4ef79742302c1cc4ef59742302c1004ef39742302c29d4ef19806082a777cc0310613bb660185069dd7302c55584c49dd3302c55588909dcf30241ca4ee5981219fa771cc0b1556060a770cc2906513b7e5fd8a5910bd3b765dc8c050f8932866028ca09db72ee4602889e9db330145dc82729daf30145dc84d098272ac46098abb0db9306660c89af12113b5602e8465104a18447124beb981a2ab45f54b3d904a22d459e4c85942a11442a88c84994f285439386911909347e50a814119092d6e3e981a716b616bc32d4cb58fa632d40d34d8f8fa62d6c6c74e2792d20cc47138d1e967f25a41988ca7167d34964b48e271a492c664b48ca7163133961988ce5073a127a769c331167e03042a04d4d830a35342cb4d599ab2061266bccd703093b460c282a5063d3b3e0c28435096932de1338585022935766ae82b4999b0dc401d870f0f6d2c5e1b882e7162e33325b6c37100762c5c3284cc99992) (ReplayFast.packedGroup 6 0x2dec6f54ab793522ada82acfb313f63eda7e1cc4715c23f0a7dbcfb71f6541067d489f116e6363c5638d37165e410482a8f7519b2418c8248f8520ce3492834c84f11763f2a833cc3116e634dc58f890d158e27c46ae89f9201a3bdc67980f50532310a63fcc7f1bd941965b48b48a0c72dcc4f88b2f1eea336469b8ac71aba2aa483189f116e6363c5978f751a4a1bac5548d37163e24345638d5d1a7e295452989f9201a33cc82f853d1c66320471c844f058e37b2831cf8514fe32046238a2b18861e14774800d19b62fe45904a7f95c629843758aa916e634fc5638a5514a62ac45568e331c6a336c7548ca31d56383c63c8e1f1dbe1b8457f506195c629843758aa9158e27c45b98d371aba41843758aa916e634fc52a8a531c6629fc66d8ca31d5611a47078e1f20ba37b2830cc81188e28ac621844f0f0a37b463f8ee8a0bf336c5fc8b20a0bb073476f4c5998b23ba282dcd7f179941668268250a0a72aa452f8be70e0e2b8c81d905318c52c2e5858deca0af0bb46715055a082297c5f38fa915622ab455486eb0e0e2b8c81d873d20a72f2c74b8250a0a31bac5548745209f0bb462e4c518e563eaa820cfa920623fbc4aa8b2f20823ea45d9903aa0833dd46478cb71f66410469e855303b2363c3ac8c511a4941268248d5c9a030d7c5e68d011bb541366c38df720972f145b55049876e124c7e5504799ca2f6c6cd50459f4e14f46f3504196e634dc58f890d158e27c46ae89270efa3e146798a0320193fde7fb8ddca08734045e64c519c562dcc69f8b650722340c7f78c5101f208f46ba8cf50e8a410c5b98d3f155e29545298aad138e38cc5fc9040a0873b340898ded0a7a35045fc8b5ca08335046f04c5193f6268c7158b731a7e2d941c88d031a6e2c7c13a868b13e2363c7f78ac7155e2ac45b18fed17f626643978ecd1aea044c7088c6b073638546f68c2109d21d141638d5719ea33cc7f589ab18a140fe59c83e91cb540f667a858919c940ee53187071f6a40e67548efea06f0edc2498a04a06b213c45d8a04a0672f6c5b5503199b21d647c74fe589f21d147f24f8f965e3dd45d98a630e0e3e3c1288f209aa3354476c502f9d96178c62a502d9a7a154c0ec8e2b19e22c8c57b8afb1eed40ae2378a6a9ed336bc6ba8f68a05326dc6b9cd3d0aa607647158cf116462bdc6b95027921a29345c58b871df23bec4f58a4f1f262c6a812cba51bf5408e040815705f23f32810c401154a2f6c3078d9a9ae72bec75f4fd59faa401a6d7c5f307222d5c6d78d751ae53f460948e990b9a37346de85b30bd2369a4efc7771a6e2c7c4508dc7121a2b1c6ae8f7913be310c77d84eb16722e247c94f2783823b62808cdcd1b7a16cc8084ab796ee1b547205001936e17cc1c88e2b19e22c8c55a8ab720013f9e22b8d80a03b29cc80e4b2b97c22a8c6cd49dd958e3e847cf8cab13462d144ee8d5b16523e8c595899e93bb26ec5018ba113461a2c4508b631f4627747f38b291b962df418884f5116e39647938e4a94a32d5c5978987198229440ec8e2b19e22c8c5398fd0a00b3fcc8028d3ca03f3fbc4aa8e29196e3b445398a6d19b23b3480ec9bd200d406e6ba843919e940660988d9b89f235be6b78d9aa02f2ba462350159f0a33627fcce2b1f7a2dcc69f8b650722340c4f88d8f1a6e2c7c52683c916ee33d46ab881b1ff1404e7d48fbd16e634dc58f88a1158e27c46ae8fef1b7a37348078fb31c523b342d99011988617a459c500f9f7a2dcc69b8b1f121a27c45638d5d14063bdc5278c431ece2ce2806cb9d18ae3be462180211671402e4dc89bb1fd5402653c9007964634f4802ccf10aa638ac0ec4d69984213a47208b771ad1400e0ec85531a7a33627dcce291a7a3ee2800c9a1182e2acc0da8fd91c8230c45bb8e171a8633b27ffcaaf155a2fe46f04fd9921a280c4d08fd91df13ff661084e91c822ddc6ab4ffb98e61a0a5aacf6113e23fcc6788b549fd3358c6ed4ff9958e3e847cf8cab19b2337c4868ff91df227cc4fe8ce517c2246c7f44ff9958e3e847cf8cab19b2337c5c38a4c9fef2f3c6e74ff5937626e452a81e7058238927f9cc3f1a7e2c8a7f8ca031a213fbe6c78cd69fdb34944d18fa29fd714942f381fe9fd313e47f24fe7933229544dc81db1c493f965578aad1ade379266fcfa11f3e2c7c79c8d371a7a2dcc2a981d91c5633c45918af715f62cea7f1ce2b19e22f841c88d03183e110c1b68ceb1a5237a45b0891b1fc53ede4d089b5136629545b18cdf1f6d3f8e67a830d1d953f861f48fdf975a396a7eec4431be53f6e5108e5a9fb32e1c7204fd79df227f469e8d209fab2bec57b8fd39aba3f2e7e58c469e9f2cbc7e78c4e9fa33f4453c8f4f16453f465978c4f1a7a33647e7cd4d13623dd27e6c9e7197a3f2e5158c429c0b26c47664a4d93522394720499f93f21fcc77b4ebf89ea0c447bbcc43187927964ef8dba93e32b145608fac9e432ac45568ae30e79276e0998d8b1ab61d4477c4b299376268c5018ba1165226ec4dc89a314062e844ed89dd03b63bdc0ff812905a63a645be8f2113e217344f24b2996c6189433e89371d363a640488ef916522e1445b8f7693cb22dc6dd4e77940629cc66c8e770d1622845b1898f13ca34f42a981d91c5633c45918a0b141236ea4f2ccd9085613d41888f4717ca))) (q (q (ReplayFast.packedGroup 6 0x34f47c2855303b241641e48cf52042339483c8cf31a862e7c59c8c471a62310c664886b05662e9c8408dfaa0b32dcc4f88b2f191a3dd466c8d3d0aa6076471590831f0a41048388aa91a7e2d941c88ac71a6e357458f905921062cbc6468f7519b23e148388aa917be2dac0068cdb211941666798d431672311c6218ae120b2308422b8d5717ea34bc78481031b0e412c6fc507995522f7c5b5800d19b6423282cd04116e62cbc7ba8cd91a7a154c0ec8d37163e228469f8b6507224204522508d97f22c82646cb73208230ac8388aa9158e27c469b8b1f14be32348468c1720b2297c5368aa917be2dac0068ea920f141666798d43188e0ebc82c8c62a11b32348388a5f16e641045548d37163e27c4563908d191a41c452f8a6d18562aa45ef8b6b001a3aa4667508d99e6350c6238ae1211e3084846904d1e12194c5e38b6aa11f410456389f116e634dc6ae8b1f1a862ce4621886b114234fc5b28391148a36ec3f385b3168a336469e8bb3166a154c32981d918be38ac8438d56999f17fc83ccc63199e41e2846cc210bd23c5c6238bcf15c23c72845c97d1aad41b661084571e2e2edc6ab4c8d94da420c8388b73208234fc5b283911a0634dc58f89f1165e313c5ab8ac7158a2b046608f8503b233646a68fbf079225842758cf520fe309c1af8cf31a6233245d38f10a0ff17fc5718aa9179a0afc6328bf916413efe5b98d3f16ca0e448208e2b1f7e34dc58f88a1158e27c46ae907f0bfe38ac6788a5f155241045b98d3f16ca0e446818d37163e228456389f11aba33148218d5720ae372c611841b051e3b2c6ba8c1d191941fe6798d431672310c43585b31b753efe52f8c2108ae318c844cd5704a22edc6fb4c8d948a310a60ec7f7183a1b840418d051919410e5db88b32112410a781cd2f1e0542266fb8442998b38ac678904116e634fc5b28d37163e228460f8dcb08360144765505794be13c482b8cf4a107410456389f116e634dc6ae8b1f13f23ef483a908301ea2e246218b390bd23f6a838cb73208234fc5b283911a6e2c7c8388a4d11ca2adc5bd8b87210633147dc8553130e2f740ec8e2b1aae421c5539088998b41045b98d37163e1a2c8429054a0e32dcc4f8907119b234f42a981d91c56410469f8b650722340c69b8b1f11421a2c6c78ac71aba3fbc4aa8aaf15622b8c6628ae316e627c469e855303b2410469b8b1f158e298c7df8f85154e41fc5538a6314da38ac8208b731a6e2c7c3458d3f16ca0e445ef8b6b001a194c4b28ea91d5634145b38d3b20da41ec6ba85092116268c4fd907ca117307c5368e2b19e241045b98d3f16ca34dc58f88a11fde3ecc7148ecd1766014478b8ecb1842106c6e5506d97f23d3283fccf31a86311c1d7904d1e122f1c5e7907f16d5331665b8fb3134627ec4318b6317f61cbc6ba8305198a27ec8208ac713e22dcc69b8d5d163e3ef483a8f67167241b2662cf85154e40f46798d431672311c621886b210237346118e11198a2cd2844cca916d5421e8208b731a7e2d941c88d031a6e2c7c4508ac713e235745598aad12fa33cc6a18b39188e310c5fa8df3183e206c52283c919e942164318fb2a10741045b98d37163e24344fc8fbd1df142067158d030b7a1f9c67a8d451aad40f65538bdf16d600346518bcd06be070481e507f98d23c0a83ec72f16c541ee5318ae3155e2ac455683051c261cf43709079875e281283bce2b1a0604c41828cf51aea13c41478dcaa0eb41045b98d37163e24347de8ef698ff3b347144d438bd228844a38d42a0872acc5568bb717e237ca7dfca6d208230945b98d37163e243456389f11aba30fc7f78fbf13f23ef47668ef71c5203d47d98c431ece2ce2838d04116e634dc58f868b1da238a47d98b451346218c7d1504196e634dc56389f11f5241a48205073a0e635726a1cba51cb541ae66d8e38a0c32fd4697504196e634dc58f904120c22adc69f8b65072236cc8358d4303da3ea2835cd571c5607642a98d3d163141866a18fa90eb22b8c8208b731a6e2c7c4868ac713e235745628ac1156e418455482c70e8a33cc831906b166a003466d8ca31d622c848388bcc9ff729843ac8c631ff63852830cb731a6e2c7c8208ab71f521a2c69f8b65072241840f68fa8a0c3355c71581d90aa63ee47be8a7f9f6608f482a506393f240326a1cfa90eb241045b98db31a8638ac0ec85531a7a2c644f88b731f5241043ac8d431c5607642a989a9138a34dc58f890d158e35746d98ccb16ae418c5548a7f20c232046608c4713f228ac2c68c431c82113c5bd8b871bda3ccc2348c9d19d6327a831cfa90eb241044da89b316e634dc58f868b1b6626a46a18e2b03b2154c7dc8d3d1f6641540da8e4116ea07fc0f3906315463482831cb731f5241043ac8d431c5607642a98d37163e1a2c7dc90551f6608f46be89a915c62d5c8318b731a6e2c7c4868ac713e235744fc900d208633ca831ccc120c631fc59a504386be410c7ff4d439a6e2c7c55b89a91a7e2d941c88ab3155a3ff46a18d56a0e70a641138fcaa0d341a46ae50718ee235fa837c97d19e541b607a8c42a0d73ea45b98d3f16ca0e445ab8cc103b238ac0f68d569a87379c6a18ce8a0cf209c5708bed1a5d418e82089c51f522dcc69b8b1f1a7e29545298bdd166a32e43298965184239945b38e41150e) (ReplayFast.packedGroup 6 0x1a9462350999fe242040ec8e2b19e241c4618904116e634dc58f88a10d1634fc5b28391165e36cc7688f751e9e38a484c8a4d11ca2adc7db8fb31f0a2dec6de8dbb1aae27fc61182af210e348476582e91fc53fc67f88a5f17ce41c48208b73158e27c469b8b1f20222aa46798d43188e2c0c5808c6304a23a5c5e58df69fe329b48388c3120822dcc69b8b1f121a2b1c4f88d5d1fde3fc466c8f85213a218c7d98e291d9a40446798d43173a2ce46548efaa13b3fc466c8b731f0a298c69e855303b238ac8388c31208234dc58f88a11a7e2d941c8909d21122dcc5369041184a404c4f88fef201e307463f8fb2995310cc62150118d4a1c445024ff1a0823b447148fb310c63fc40ec8e2b13e22dcc5368b2f189e35348388c311a6e2c7c4508ac71aba40445318d3f16ca0e4484e8c1d211336ec610845721123c8260eccf1183e34fc5b28391158e34dc6ae8b1f18460abc14785b31d9635d46218c1d1672350c6795071a0822dcc6c790711952305c43183c90a123efc4ef907f20e2363c7148d251da141fe7d98d2514c22a9c69f8b6507223d3c59a800d19b62c8470782ed119641fa4efd0711b1e349482090711952305c5b989df14c241647de8aa91f7e2b8c27583c90eee34dc58f88a11a7e2d941c88ac713e235745978f75149a2adc8138b8b1b8e3e4c60f8c471a9e355c8278d7c93bf3efc8208ca910c63fbc4aa8fb3210238a465b8fb903b23fe67688ff9130d3efe5b9904115c634dc58f89f1158e298c7df8aa713be333c5b58bc5178e2f7c6798d43188e0ebc78149dfa0e2410465488631b1e3ecc7148d251da13efe8388d8f1a4a41048388ca9182e2dcc53188631f7e38a47d990591f7a2aa453683c91a7e2d941c88d0313e22cbc6278db31a9a2c6469e89df0aa6307c0ec8cf505da338a82ccdb31f0a2c627dfd0711b1e34947684ca9a0e2363c6928ac713e22dcc69b9071195233cc7df8db320b207642a98d3d163132a66548d11154a3efc8388d8f17be2dac3298c5f1a4a2dcc69b8b1f1a7e2d941c88b2f1b663dd455b897d1aae38ac0ec85531a7a2c62688d0711b1e34947df907120822b1c4f88b731a6e357458f8b2f1b663dd458c8f851f7a426a7dfcca920e23efa80bd0170e79333e0068ea9154a29b45308c2b199d3efe6c78d2514da2cbc6278d4d1b663efc0ec85531a7a2c62654d07116e634dc58f868b1a7e2d941c889f11b1e2cbc6d98ac71632349469e8ed10aa638a40ec8e2b19522dcc4f88db320e22c6469e855303b238ac6c78d251da238a47d98ae3208234fc5b283911a6e2c7c5978c4f158e27145368a631a9a34444c38aa7211e2dcc6d99071163234f46c78d251da238a47d98b2f189e29b46a68d11130e2a9c531855303b238ac57190411a7e2d941c88d031a6e2c7c4508bdf16d600343298ea919463aac6828c5f20da34ec662907b1a5e35d46ab828f20ee372c5e6908b19f5423e6798d43211e311c6108457209a4252654cf752132416455b8fb7130e33cc6ab89f3166a32a44be50959e122fd46ab4d11a0822dcc69b8b1f1406344284bc5b71bf141665b98d37158e27c458f90411a86311c7158d3f16ca0e4468188a11aba2cbc7ba88e5156e41646ab85bd1a8a33d284ed041184a2dcc69f8b650722340c4f88d37158e04c42ae814f213a29b47f8909703b233cc67a85bd212a404c80a509da0822dcc69f8b650722340c69b8b1f11422b1c4f88d5d1fde255484081d919ea427466c8f851f7a426c65b8fb31f8e280c7b38c1f20ea2ce46e68a4f188542765978ed11eea38a44d989b51fd63eca84dc8a111ca409c6dd5099a0823ef45b98d37163e2cbc7148c8f1f6623947ec509796e634fc5b283911a063fc40ec8e2b19ea29b48208c2516e634fc5b28391212a33647c29013183e13c484b4ff194da41045b98d37163e2cbc6278b570aa6330469e8cd91da235347148ff11f65425e8218d56a12b2cbc6278ed11a9a38a48058fb2a037340c80d8e2aa10341045ab8b2f0aa6330469e8fbd19b242044728f74a1032dcc69b8b1f16ae2cbc2a98cc11a7a3ee466c8fb31fb23dd283fcd751af940866348b34a0f32d9c7a64d2f94c62acc55688b3209a110c674508b89e2422a793c94710d62c6a81ecae317be2dac0068cff207a3c9c0988cf49e4f2fe42c48f2719c941665228dbd1886251c59c509397c24062646ccd9168941c68208b731a6e2c7c0998d3f16ca0e4456389f11b6641c48418c8d136626d45268ab716f62e1c5ba81ff2126305c1e4905920f234ba82cccf31a86311c570905914c2353c6ab8e2b1afa076481085531a7a420483f505996e634fc5b283911a0634dc58f813316ae36cc6608f8520fe07646138cf509f24162849cc8d20822dcc69b8b1f149a2e1c5c588e520e20cf44508ac713e235748498c8d136a26cc8208b731a6e2c7c5268b7503fe2e1c5bd8ab7210641c45548d2f17be2dac0068cdb2119424e6798d431672310c4358dbb14923764613907e9a9f2fd46a785b71d523c1a848cae120972fb478e4d2f96e634dc58f81331a7e2d941c88b571b6633047c281d91c56355c5f8897d17ca0484221810319d63ae46ee8dcf0ee2420661390599a4227dc5a74c8da1062dcc82090711a7e2d941c88d031a6e2c7c19e89f11b1e2b1c6ae8b2f158a2b046468f7519b2)) (q (ReplayFast.packedGroup 6 0x40447bd89f920853eee2538f391f7633648088bb71a9a32f47bd8fa5133e1f9c5d484671d323a7c73785cd1ef239624eecfc9208230c483889c5203e29b45288b2f189e27745168a311ec22d5469b8cd90c922c7c8088d4d121a22847a38fc5173a3ecc77d905713c927767e49041186229b4539907114a23e847cf8b2f189e2b1c65589dd206a28dc83890411f92277452f8c3114e622844fa89f320ae17fc5db8dbd1f4a307c278903e93eb2284486907114a241047e489dd158e3e847cf8cab18623be477b8b89173a40d482b8dbb149e2c6c7a34a37894e3ce47dd8cbd19b22e7482b8bb71a9a3e943f38ba91b7a3f442e68ef91df627ac2198c9b146d40fe8278e7a963728847c95035a02241024eec9dd1f9341048388fc914a1410e4868ef91dee2e245ce80f51cb63d1a646c387197d3f266188a6d14e641c45978c4f158e3f246469043206a06d42758d131a6e401458f8d5d19b240445db890d1a9a33cc7d28b9d17523bec72d84331635410e6468fc9208634dc81a8d12991b3f246189071138a407c5368a73165e313c5638c8d1f6640d46898d37200a2c7c6ae8cd920222edc4868d4d19e63e948068b9d175227ac77d8433207e310a7e4cfa1158a2b045088d31206a3332646c9a320e2271481a8d13200a3f24646504194e641c48208a35164633c471581d90aa62b146988b551ec228444e2901f14a23e8456089f5199a2d1443183c90a123ecc73d8e771b5d2d168208a11158a34c47d08ac120e229447b08b5514e628d45918cf11c5607642a989f5199a29b45978c4f19b2353469b8b1f138a407c7e28b451f653f164d18fc493eb34dc58f8cd913ea305c66c89c51f1d27d683889c5203e27d434589a31406424c5b149f5a0a63eca84dc89319b9402e5578aad105a37863a28de0a08329cc83890411a6e402c68989dd21360f242848e7b1cee36ba84dcfa11f3e41048058d371a2627745638cab20e229442ff8aa915c629b453990711f423e7c5978c4f1b662ecc81c8c21075e22cc7d28b45094e3ce47dd8d5b187a33645108bad1a9a39bc233909b16313dee6c78a6d165e313c6d98b191a4a392680e8d4c9cef17fc5548ae314c62ecc176903916920ebc0d58a0519de2ca63708e1e976f2edc4599038a0af29cc8388c2108ae40e45db8fa4968b29cc8388bb3207222cc7d285ff155227142f983911a0622845a2890d20e217fc5548ae31b66407484d8b18968b2d1466c8d3d0aa607647158cf116463d5460f9056a073298c81c8c62a137298c5f3909b1b65277683889c5203e29447d9886313462b1c7d08f9f195641c44e2901f14da2cbc6278c0113ba280c83889c5203e1a2c4508b6316523cfc7aa8c1f1ced2ca68388a73164633c471581d90aa6424c69e8cd893bb3ce47dd8d5b19b235344ee8e491651424e5368b2f189e36cc6a68d3d02162c62805cbb3207539ee2f983911a062d5c67a8f511cf538be5108e2e9bf333947f2c91b1fc941068388a6d14a22cbc6278db3158e2c7c6228fd5121a33646a690411bf23d144cf8b189bf337e48215041958e41c458f8a5115622ab4820900b14be3d148498f7b176627d46fb8cf304a2350c80b50419bf24102821c961036a29b45978c4f158e31148388fd519b2353458f890d138a407c6d98fb3047a280c8218ef30fe62c62821cc0114c629cc8388ac7188a2c8c58f827517122e1c5ce8e0319e63e945b890429ef72c7c5398ac7075e22cc6238fa514423dea4facbb3163e2b1c8388a7315622ab46fb825108861cf44be89f515d23e946238f7b975a3e4a849ca5f14da2cbc6278ac7188a41c47ea8cd91a9a2c7c4508a730c5a11bc6d78e7b051e36ec6e68457183e16f47d2904319e53d166ae831109ea3d12805ca6d165e313c5638c4520e23f5466c8d4d138a407c6d98fb320162fe47fa8e7b1a422a8c8494df9963e24345638c4520e23f546d98aa90bfe2b8c58c8a5f14da2cbc6278cd91a9a2f9c84d8db2a04f27f45cc8c56a13727e43f98ef317323484841cbb90ee234245a4504194da2cbc6278ac7188a41c47ea8cd91a9a271480f8fb31346402c5d98fc91cf6344c416874518db1c1c5318c6ca10335740ab80811f9541c65b98d37158e27c4838908120823e847cf8cab163e055c6949022a10f35742df85651f9534a66a18c469fe3055c0408a04a10342047f890411b1e2cbc6948c170eee0f24843908309d6426c5309071186241045b98d37163e0cf4450890d1a7e2d941c88ac713e235745578aad149a2adc8138b8b16f62e1c6e38e5b1df6307c59c8c4718862c0c3528a4b18c633cc6ec80a7184e358c67e8ddb1bf23dea84dcd251ee9421e8208d2907921ddc60b90811fe22dcc69f8b650722340c69b8b1f16ae2cbc6608f8503b233647158cf51eea293455b8b7b1aae206c84382ed0ffe35045ae4d2996e627c45978ff11a6e2c7c5638d5d208241c46188d2921363dd46c790831a4934a67f89071186241045b98d37163e228469f8b6507222d5c5978cc11f0a076466c8e2b1eea3d3c6788a4d11ca2adc5bd8dbd1b76355c60f8c23055e421c765836d05d234a45b050819fe242040ec90411fde255484c88631f6638a465b8ff91f7142667f89071186241045b98d37163e243456389f11aba3fbc4aa909919b23e1484d8cb71f66280c8068f6719e6) (ReplayFast.packedGroup 6 0x37ca721cb19134b26a44fc8ef91dee2e245c380f5134a390c6d38a0b9442397a842d0851d1135ce5ab8fc9165e3dd46c78d2496af24347e28ac71f423e7c6558fc920e229446d98ccb13f22d5c4db8a4d156e2c9c5bd8b871df2315c799902909ea3d1c66c8f4f14f22f945918fa519e225f40908e2b0886076467585531bd61dac64e4b57a0e209d44868fc5158e3e847cf8cab1f9217cc7f7895516ae2cbc5578ab11eea32dc66c8d7314f2282c60b88630eee14247d98daf1552232c4b08a611c1e402432c896f19b628347a88c6b18e638ac7098e1118c633c458682bb1c723b2c2db8fa510ce3372505d071165e3f247ba8cd9158e3e847cf8cab1f8a24346b98c9b1b1e29e47f78955196e29444fc88a10d162abc5568b2b1f662aa45058fef12aa3f2465b868b20e229444fc8ac71f423e7c6558fc5121a35cc53c8d8f165e3dd466c8c9b165617fc7d94a0b95c640245058a091eaa36ec60f877b18623d2482f87ff20ae340473d505789e225f47d24b4d96422d345e64bbd9a4e2ef45984b2b965e3dd483889a316c62664397851917f23fac6d781ff1cf60b040328b2b19c9326e4df90089ae72cbc7e48f7519b2323c8388a510be60e446818fef1e863b346b9899e9f8b2b1c7d08f9f19563f1466f8db316322b1c7d08f9f19563f1458f8d371a2627947e48cdf19b23d3c53c8b2f1eea26a479c84a7193641c482b8aa9036a25846408b3b187a113c7fd84e91f4a2ddc5d689a500d613347ac5057a0e229447e28b1f1a6e344c5978fc9158e3e847cf8cab19be33647ba8f4f20ae279453c8ed11c52326c60b8fb314fe03e473d8daf02261d146f6853d1a823ffa7e2cfc5121a326c5638fa11f3e32ac8388a5113f2403466c90051a263d944db89a920123df40da8d691c823a3c5c390009efb2b1c7d08f9f195641c47b28ab71362294434585f307223fbc7668e291f6629fc7be500da0e22944486868b1936305c7e48b2f158e3cfc7688f751e9e38a455b8a7920863e94591900d1f6629fc07c8e7b1b5e32fc6898d371aba2dc48318fff19e634d41664fc59f8a3fb2800cc311df13df67be900120053d9666c82751f923fbc4aa8b2f191e32dc7b28fb3202233648388a51121a3f242f983911a063fbc7a18ecd133e30c47478ab51b053d968388a5113f2243460b823d01f239ec7b28a791b5e363c0898e3d1df230c43a28ded0a7a35045fc900a9ecb3fbc4aa8fc9196e2cbc647907114a227e44868ecd1b1e1fcc7798ff5171e3d946724e3d971e2e646728f6595463f9269acc5f12f932fe53c9071156e3e941c38113197e30847ec8c311bda34d47ff4e458b1a26a45c48b871eca3912821ca79208531e616c8a79158e2acc5588aad19d232fc3ff8cfd089e3aa463c8e3c99372b1c7d08f9f19563f248388a51165e36cc64d905d17f63f1264dcb1f19be34dc66c8d131eea3d3c58c8ac71f423e7c65589e514f226a466f8cd91da238a479c84a720e2415c7448aa90dd62b8c6408b3b187a113c2c68a211ff613a47d28b77175a39144d28c9b00d613340108f59197a224c73d845906be37b46378bcca06b1b545bb8e6c93cb22ec4278b3aa0af27e453c8ac71f423e7c6558cdf094e36cc312867d126e3a64571875920ae2e745cc8cbd1a421df455189a920e236cc5c78b87173a2e647368cbd1a42163436a82c7038230f47d28bf51f05415e53c89a91f423e7c79c84a7158e32ac8388ef918ae331c6d3844f0b1a00847368cbd16ee0b1c7d284e9197d3f166c78a7920e2277469290439e7e401a4eecb191b652fee82e8ac71f423e7c655907117f640348028d1304ea40425fdd07114a227e47e4905d14f232bc3458aaf156241047d98cd913462d8c8028bfb0e5e344c6d7878d0226384411c8d631f762772808ca6114f241c48288e7b20222c8c6788e2b03b2154c69e5011945e28cc7e18a33145e282450686eb155229e48388c81187a310c2278ffb09d23e944498cdd183e37b482f853c9f8722ec4278f769bc32abc5568de09fab31147ea500da0e229444fc8a79121a3f245978ac719b23dd44d48ab71f4a403453c9071156e3e9453084e91f6a09446328bf9164140366898d371aba40346798fc30b1a39045bd812112fa2fe45f290109f8734dc563890d1aba40346798db31672310c8138c571a422e3c5c38e41184204847e150119bba33ac2214fbb937e401a4eecbf916c626648388feb201639ea657cfef12aa32dc7dc89b7195d41065978ed11eea38a482a505d958e3e847cf8cab1f9241c47a78d8f19b24014689905d1a493a267d98a031f6d360e8388b2319e238ac0ec85531a793fb67e48d8f1a4a3d3a82ecfc920e217cc1c88d031e8624343458a511fde2cbc4fc875920ba2b8c8388a5113f23f246c78f4f121a1a2c7f7895514aa294c55689b11fda1fcc65b8fb31de629845cc8ce50ee22c8432c896f18e6360c744505d9d9a38a464789a920aa35a47478c310efa22ec77b8ef901ea2e746218cbc9ad32ad45918d689d1f29845548ae30eb23ed47fd82510d9631947478cef1c1e417470f4fc99f924104618907114da29445978c4f13ba3eec7b08b551a6e336458f8d4d121a267c7bd4fbba0e2271480f88631f6629cc3bb8c3114da3e847cf8b2f189e2b1c65584eb1f7641c42758ac71f423e7c65587771862))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9a667cb271f922a947f88ccf1669401e53989c1200d40e68388e7b14be3f247f88c7b954a2cd41768c7aa12f2b1c7d08f9f1956425c66f8cd91e9e3f245ee8b27158e3e847cf8cab199e31fa583c8c9160d425e5939097001a336c5fc8b20a12f2c9c53090972072366c4508fc9154a2b1c7d08f9f195641c47f78b2f207e2c9c530909720e240e47a78cd90be60e446818f431b3622847e48b27154a2b1c7d08f9f195641c459a8c312046350c81685b31566373473d8c1f209d40fe7668c8f11ca2cd461890231b7a307c2de903ea12f17fc5934caf9aae38aa558cab1155a0ebc574873ca0732c9c52f8fc9154a2aac7f88ccf15c617fc7748b6b17862f1474b9039057e0ebc70f8b0f140938165cf86b7169e0f9c0ff4d9b964e41c46cd8f4f19b240146898e8fa0e217cc1c88d031e863d3c66c8fc9124e3a3c55a8b2319e238ac0ec85531a79366e7e48b27154a3fc46678b34964f41c480f8b271b36218c7d9501f9c52407c7028ed1136e402466c4d9ba0e2366c53c8a6d195e3ecc5938ac71f423e7c6558fc9165e268c84b868b126e3a6c2538cdf19b23dd447290351cda3e945c58b7b17ba25f42218d8718fd425e8388d9b212e410c64d8a7914da363c6929071195e3ecc4fd90551655425e6cd8a6d1b6633648208b1892fb25f484b8cbd187a251c5054c7f954e2dac6c681571675366e8388e05158e3e847cf8cab165e313c6cd90711c0a3ecc4d18ac71f423e7c6558c7f20e238146d78fb298ff3d3c63f8d8f1a49366e66f8cd91e9e35347d98fc920e22abc5568aa715c63fc46cd8e7b026232e45e688111ac62fe46cf4cbf997e376a594caa717b613e45ab8b6a9b3726ec4dc8fea9ef741c47d18f7a9ed317cc1c88f68931f04c427c8bcc9b5f36bc4d1868b20e2263c7bd4daf8d16268c8388b2f189e35347d18f7a931f3f24553907119b23eec6c78a7313f62d8c5fc8999131e1cbc7f581ff1b5e2f7473d82c11b36339263fd0711c0a3ecc7f78b2f1e9e336466f868b18fe3e8c7b84cb99b6613e47fa8d20956716f44358dcc9b3701946cd4fbb94e63eea593d071164e2acc53c8a6d195e3ecc65c9071156629e45368caf1f662c9c7e48927165132e66898d371f922b1c8408b2895672acc6898d37163e2c9c7e48ac7210232e2559cac71f423e7c6558fc91566337c66c8f4f206e3ed2559cb271f92249c65c4b27964e2b1c7d08f9f19563f245598f93164d2ace58f8d371a262acc1db849316752c9e8388e051f662cbc62789a3164e3f244938e42964f344c69b9005163e33643458f4f1a9a3e8c7bd4b29982e29b453c8fc920e22cbc563823d01f239ec6d78b29022629e47e48aa7164e40a2594cd131a6e401458f8cd9154e2b8c7ba8ab71f4a2cd46a2800d0ca6328c5948e6a9e1710747854b2795c62b1c00686531b0e328c2348e1f1c2a1b8420e8e6aa0532cd47e44c8da0e22cbc79f8f751ad22adc6468fa4956741c453c8a6d195e3ecc5978cdf19b23dd44d08ab3155a40a449b8b27206a3e940f68ce90206317c3418de71bde211c2279061167540a65368cdf19b236cc8208b189f2741c453c8a6d195e3ecc3458d8f1f26410c64d90291f6e2cac6924f9394da1a2c6d98cd920822c62814cd8f13f634925abccd1179935ce4e090089bf33ecc4d989b51fd532e660b90711c0a3ecc7e485f30722340c7f78b2f189e32e47e48aa720e238147d98d8f20323d3c66c90051a2625646fc8e7a99733b346a68cd9200a344c7da8f43191e26846b4823d1cf62f743a28cb8a0333f2455390711b66407411e8e7b17f23fd46908bdb2031390e5638fa11f3e32ac7da8f4f19b2337c7da8d8f1e9e1a2c69290711c0a3ecc7f78b2f18fe323c76689a31f453ed67e48aa7209b298c383904d04a23ed2702cfef1c52381480f4cbf9a8200326fccff517ba37e263fcfef136231fc82a49dd99fa25f27efcb1f1fbe311a744c2c719792c9e8388c2109d239b45bb8fa49f8b0afc5e64fc99f9241c45288fa1165e36cc5628ac11f8a28445168a311ec22d546988d3f1a6e3fcc66c8649163e33c47ba8f4f121a38ac55b81d91f4a154c5938fc51ec234dc58f868b1f922d5466c8f4f165e3dd48388d3f195e294474490711f8a3d847f98cf11c5607642a98d3f1a6e2c7c5978fc916aa33647ba8ab71f4a3d3c52889dd197e30840f68c78997f27e44d4890d1b66332c5598aad1c822dec5c381ed1e66327464f816118be13a46744e899d123ecc60b823d01f239ec65f8dae964f33345268b7b170e2c646d98ccb13f22c9c7998f47193a2f944be81210ed6110c6f5cceb1bd53f167e4907114a23e847cf8b2f1b662b1c6558fc51c862284486868b1f8a2b1c7d08f9f19563f248388a511fde35cc4db89b1149a23946c78b8b170e2d5c81490091df23bec7a78ecd13d627cc4fe8e291f263394842902d17c21dc452790191b760f2473d4b5796ae2c646d94e43894e3ce466f8d5b19b23dd47a788e514f2390c60b83c91cf62c644d48ac71f423e7c655907115662ab44d284671d3e39b45c58b7b16ee282c7d28c3d17ea206c7ff8c611be5390e4728ac71f423e7c6558cdf1ab63ce42538db31c8629e447289a920e22acc55684671d323a7c73685cd17162dec5bb8dbb1b7a3e9461182af183e2a041748a0b16c230f42e18bf518be) (ReplayFast.packedGroup 6 0x3cf4627504d963e34da836ca6105b22d2281eca611fea336c5ee800d1a31407661e802119793e3e22983e71c493fd62378b48965326c46998b289e372e0478d498f95c6263a7abcf571fe132466488ff0a0e3313c7ab8ece965332446ac4fc982d6331a78bcb931e6537be6f682bd1bdd36d658f82750c9235c46c08db51752279c57a8cf29ec3288c5148e4ea07705ac6214ff19d9e2d0a4e9cef31f5f19a477a4f6b9ed6324a68ecf6b1a393d4e6488f529f433e845628ac11f5d3fbe5938fef165e313c4e9901f1f663fc44e9901f20763eca7f8cff1164e10843858a511a263fcc6788e2b03b2154c69e8cd91e9e2ecc5ee8f609fe33b346a68cd9200a344c244869d14a2323c5ee8bb31b1e298c66c8fbb200e2b8c5538ff116d6194c78b855d1f9239ec594907119c93d865318b270842294480f8db315c62a9c7f88b6b0ca63c5c2ae8f611cf63fd45948d20a0772c9c7f78b2f189e1d6481d8759164e26c42108f8f14a23364553901d1ec239ea81dcecd1a9a40ec64783b314a2249c5538b35001a350481e8fc919b140f673d8bf91bc1274e5938fef165e313c5b989f11a7e34dc5b28d8f0722274c81e906d13a540f67d484890e161a747668d4d191e336469e8f850aa607645d98a631a062c7c5639081154e2cd43298f17075e311c6a1903d19e541b65938fef165e313c8368ac713e22dcc69b90691a7e29545298aa7209a408471a506da0da1d6459389b1084240547c7506d9d9a353466c8f850766323c81dcbb320754136553904c93a72c9c7f789551f6638a47688ecd19b226e44d889bb13ae274c65b8bb320da3ecc7148fef12aa3b344d88cb7176640ea836cfa905263e145ee8b7313e23ecc7148ed119b234f42a981d91c56298c69f8b650722340c69b8b1f04ea1bc45938fef12aa2b1c52a908115c62a9c5b5800d0ca6328c78b906d0aba0ebc4598bcd1c3e28146238d5718521b845108d43175a35d47ef8cf30a1236fc6bd87a506be1b7c6c08cf516f220ec711507183ce41c280ed01f164e108480e8d8f14a23d3c5fc8ff5208d2c4627c891b1add38162eb8faaa0e30b040ff4fc9965e3f2464789b3136a3faa7e4d0071f763faa80cc72b1f6b287c7884f61937626e47f54bb7858a3902593cdb3164e2d5458c8bb71a4227dc7b08d37163e2cbc66c8fb514da3dd455b89b5136640642ff8a611f922a9c099864920e23fcc5188a2d1c0a3f245ee8b271ec234fc8388d37163e2cbc5aa8cd91f6a29b47ba8ab71f4a40644ee8b109c0b3d1c7028c80976f40645308ae31f922a9c5558bb91a121dc45904fb5a03217fc8388b271ec234dc58f827516aa336469f8ac51a6228445138fc91f422b047a78ff11f6a2edc81c8ccd1f4a115c278909aa03336cc5938b5516323d8469b8b1f0d16336469f8ac51a622844838901f1f422cbc5608fb32032268c8188a6d1eea410453f886301f239ec6668f690226323280ccb2f164e2d5466c9071203e3ecc4d1901914da3dd40988df91cf540665938f611a6e2c7c3458b5519b241c480f8b2f189e3d3c6a690191ef540c64d18b271ec234dc58f868b16aa33645628d3114223e845978c4f15823d3c6a689c51f4640c44318ccc964f2c9c5308ac720e2333c84b8a791f922a9483590971b1e41c479590431f922c9c692908d1f922c9c6678a6115c62a945559082a11b33944fb8fa11f3e2b1c6558cdf026635cc64d8aa51c0a408c59a800d19b64232835ce7b05da31ec5a48157010241aa795cf2b164e29846b48b2f212e29b466c8f7514f241c479f8b23199e3f245528db3149a2adc5bd8bdd20de34846408b2f212e29b466c8f75136626d46b48a4d16ea07fc6d98b19170e2dec09989f7169e2a247af4f2b964e3f245638fa11f3e32ac5ee8c7f001a336c5fc8b2099032dc473d506f958a41ba6b4d0711ad240146898fc9124e425c5938aa519022b8c6678a79158e2b145608b35001a194c6c38cdb19463ac4735846916422f342278771162637b26b4cb2720e235a473d8f2b20e235a473d909714f2336479f8b23165e29b47ba8ccf1f922c9c5528ab714c22dc2795cb1f1a6e344c53090509d6b3ad44f18f2a96e30bb45b88c5c9ad3425c7e48b27154a2b1c7d08f9f195635a458f8d371a26249c6408b3b0f0a3ba40068cdb17f22c826b4d09714f241c45978a6d19b23dd455b8fa5199e3f245938aa51b662b145ee8bb51ad22c6453089f720de34826b4d09714f241c45978a6d19b23dd455b8fa5176a26a479f8b271512344c6b481ed18f141be3b88d6b1ac22d22544cb2714c23f245ee8b2f212e29b466c8f75154a36cc5638d3715c642045448b6b1a42194c62f906e9d1f1dc476c4ccf8bfe2c9a6ceca1f1ec52a267e48bdd212e2c9c5528aab17721dc46848e0b15062a245988d911b393d7e7d08ac51582175c7af506f936a26cc84b8a7920e22b1c58f8133156e38148378fa4a12f41c484b8ccf1e9e33648028e8f1a260f2473d8ac71f423e7c3bb8cab19be17cc1c88d031e862cbc7f78c171f922c9c52a8a5317ba0bb47198cdb164138ce3c1800d1b4238cc59382ed1f922f745638fa11f3e32ac66f88a1154a41c42f98391166a30c48118d431a7a40b42a98f7903b2307c3f38e2b16ba355c6cd83f29c673b347198c8f189a2adc6574d9b99d63682747cccf1d1e)) (q (ReplayFast.packedGroup 6 0x194c7b98f85153e249c8194e9b94fa3a6c4c18a7b1926260281bcd8f14fa40dc6728e9b130629ec64989809b53280c82350379f3e40dc57e8d3f202a25f46558afb15ee29f453d8da9206e29ec53e89811ed63a6c66c8d3d0aa636bc7a88ab914f629f44c08f6b17ca40546d78f5117d640a481c8e63099e058435e8e311b4a2bf453c8c4d1b9e339c5e78bef159210ec77e8bf91bd12ae62c48d2c9b533f344c08bb11ed61ffc74d8cd91a7a154c6858da9174e0acc6b28ab9156a3ed4606896b19d1377e5d382b3069a3c42674cce91a913ede4fb8cd2995f32bc6e74adf97de2b7c7c1502999ae3a6c66c89ff1a7e3594486856114f229cc61882f90efa3e147638f711df12fae53d8a7d13023dac74d8cd9172a2e645ad8f8514f629f473184cf1c6240546d28afd189a2faa81cca7d14f6398c2678e3115fa3f9c5648bef20713f9e391857d19cd2fae17c8dcf19ce2fbc3918ac8a06f3e7c57d8af715fa34fc80a897d195640dc7e68daf17d63f9c7a84beb9b1e29f453d8ce51d36260c64989809fcf3f9c74d8cd91a7a2fac2a94fe794fa29ec4c18c9313013d467a88a7d14f6418679a898097d716242f58d2ca06f3e7c6c78c1f1b5e2bf469f901512fa32ac6b2833d0ac23d4453e8a7b13023dac79a8e9b19b2339469e8b9f0aa6342c2c48d2d0e8a206c7638d49175240dc5f58dfaa06f2bec57b886b128e3dda5f5c2b31b51415634e8bb69b5f29f453d8daf19b23a6c4c18c9313012aee6d282451d9136be7cf8d3d0aa636bc57e8d3f202a25f4655856115f62bdc53e8a7b1d4e029c2ff8ae3157641547638beb0ce640dc7e64beba02a34fc53085ff14f629f475380a715c62aec65882e51cc625bc6d78da9155228545f5815d169141567cf8d8f14f634fc53e8ea7014e17fc5718abb181a26047b58e9b1cc614844b78aa91a7a154c6858daf183e2bf480a897d1956359419e827515f62bdc82a8f9f19ae2b8c69f8d3d0aa6342c60f8afd202a25f46558da514f229cc6178c4d179a30c48118f851ee241840908d48a0ab3f3482a90371a922ea47f38b871bf62c846d482b30ee2339281bcc0d1b5e34fc80a856100de04f466490371a59418666b8d6511422bec57b8a7914e6115c7f08ab7187a323c6218f791d99313669f83d51d9136be2ff8f9f1b5e2bf469f901512fa32ac6d28d65189a2bec57b8da91d92287c8308c270d760f548148fcca0c3405469f8da51d9236a48308ad51f6e29f453d8e63059a2fe46ef4fb795c628546d78a7d14f63a9c65880a705ca3eda830caa920c22b8c6d55029974e3c4465c896b20513ede5f58abaa0c329f453d8e95057d40a66a48cf49c872f8476c4f9396f200447f350559aca2bec57b886b1a863dda7f3cba90fce3f9a567cd77159e373a6d7cf9f1a7e40546d7905515fa25f46558afb15ee2ae455a8a7d14f626045d88f6b0ffe3a6c6748cd9181a34f42a98d2d206e3f345f88bb51be140de6b28ba70e563ed265cc1871f6936be69f8da920292cae2558be51b9d2aee55d8ab514c21cf282acab9156a29f453d8bb10ffe0a14674497d942236a274dcc4f14f229cc7e74d6598823e7c57e8afb15ee2cec6b28caaa09f2f7c30d8b6a9b9b2b8470f4cfd8cc2373a751cea319fa359c6744d1d96de3472559cc4f1b36332c7674fb99f723eca4c2cb2d1a6e15824bfcec7158634c2594cb291a663d5a7a9cc4b192a26047b58d3320e134e65088fa116da40527cfcc411f3e405469c8da49ea329e466b8a731ed92d2e4aa8cd79b1e335a620cc4119e238ac5a58f511ea5260e4c1897f130a3b5281fcc4b192a3232657cca7099d3dfe5088f7e9e8326d44dd8f411e79366e6458d0b1981375638e8dd496db2db4763902d957a34c2719cbd719692a0e5418d4a9e87113c6f7506798623f248338de69ee30a4c10f8f709fc328847f04fc9894e407465e8af31f912da61768a5f176603143a28b4916d2377263cccbd175230f480e83e914153e1e5c98f869ebf268c431869d16c52a2648f8e669c0735c4701506f8e222cea6b4cb9d18ae3be40108da6960f16cc5834f3397263cca841c96f164142364ea8c489e572f3c598506b8eb22f3281cc6371b9d38565558b35001a361c75a84690702385280ad01519e238ac6258c95130240e47b55097943e392a667c14f1ccd3c5e4fc8f16a07b2a9481e50479f9a2e7477c8c57208d3dee4a5886f1cd137e64fb8b990fe63bca83ec9fb01f241f2646cf6b13013da66028b991fad29fe7b589809cb339642f48a0aa0830c4427a8da69b97106c4338dcaa063218c5b150798e8a41e284dc9fb0fe633362108ef2a07334cc8384c819a6641c24eec55d16913d765168f5ca08f00847bb4e2388423e8a668ccd11c3d334e5ca8cd29b7f28cc5178fc29fbf10748254c6d976631b2668ccd11dd5334e43d8adc9b63087c1498f809c5b10841d98f809acb28b45188d651c5a28446d88d3919a53ebe3398bea9e670d9c7d78f32975b359c6f8507994c61c1c5d990791e0140562f983911a0628145918a7b14fa26047b590151a16154a7b5cf6b130a324a502cf3719b234f46858552a02b313c80a89b7136234f45918cd914f2353280ad015164626f469e8cd91e7940565398ce11ee938d68108f8914ee29d471a502194e229bc71acf6b1301334e55e8cd29e7b) (ReplayFast.packedGroup 6 0x32fe5578aad154e241465f8b6a9fef309c69b8c5d19ca2d941c88d03158e2abc52a8aad18fa2fe40f38f351f72407c2a989f11fa607646798cf51f962f942f58de507e602dc6758eb91fed2d4e65b8f3498bb304462e8b532085317662e8db314aa33646908ed11b523a6c7148f8e98bb33946208c5d1c0a363c7d24c5d99ca3fbc62e8f85154e2f745b9904d026634dc56389f119562b147ae8b35001a25946348ca31d5a3ac45a88b67104e2fe47788bbd15c633947f78ac515821d645e68b13150d2ef67d48c731b1e34946698b5b0ed615c45de4c4199ca36cc6208ed11c523ecc4fd89ff1c4d31066c789f71a4931765b9904d026633945ac8d8f1c0a31725accfef14da2c9c5978ed11eea38a41d98fb29f4b3b446d48e9b1c523fac7d94c5d9fde29b452a8c7d173227f45a7858907ce3cd462e8cb6950f37bc5438d4a98bb26cc4da81fe9e7f079c1608b2c9a7f2d9c69f4c739fde29b45938b2f1da23dd47148c729a7f1dac69f4c738d3a3eca793cac71a6e27c46ae904d067a2b145608b9f1e4e37ec6988ba7199134fe5fc8d4a99cb17fc6728d3f20862fe46398b5313fa2e6479f8aa913fa2e645638aaf155a2d5464d8d731956337c0998a611642317400a8c1f0bd6206c6b18fa51b3e309c5a7900903fe262c5ac4f3f99b23cfc6208b2314c22c9c5368b2f1eea27344e48c1115522abc5568de1169231745b88d13002a307c2f5904d1a6e358c0998db51b3e309c5a7898d165931ce5308ce51a7e410c5fc8b5315522d2400a8d6312de31cc5578aad20a231746cf85eb1036309c7d289fd17322c9c5978ac7158a3d3c66c8b55200a32ac67c8cdf0cd23dc409982751fc2401c7dd8ab1169e279c7c981fe9e9f2b1c6208f4f1a263e84558904d1a6e311c67980211fc137866f0874518362a0c1f94c639d9a323a69fcb731a6e41344f88bf9158e34fc8348fcb1f5233cc5308b2112de31cc6318b031a5134fe6728d3f17322dcc826890d1a6e27c45fc8ac71d4a416c6bf89f116e634dc563905b1456311c5f68d0e9aff3ea47a28c41186a3492752cd3f15522b1c4f88b731a6e35748268ce517f22b145608cf31fa629845718b2112de00540d58c731d4a33bc6318bcd184235fc62e8c1f16c227f45cc833d121a05ac77a8a4b18a92d866218b611671416e4fe8b9913c22b1c4f88b731a6e35748268ba118862ce45a68c2720b628fc51e8f38a0b727c45b98ac71a6e35746218b39209a2b145608a61164225bc6398c631842288472d8bab1a62332279ccf3917fb266c4cb8e4a9e732dcc82689e11c9204cc5a78ac5158207fc4c68f111a6233225a6caa915c62d3269fcb731a6e33946058bf91b1e34fc79c8fa917fa2aa45fc8ac5158229845718b2120a200540d58ea519de416a5fecaa917fa0b1c5f28b2120a6336c7a7853d1a0e2a2c6f74ce597f236cc6728bf9165e2b1c7908bf917853c86528898713e22dcc69b8d3d20e233646608ed11b523a6c0ec8f21169633646d98aff16312d2e6798e2915522d941c88d0314aa2b8c59081ab19de2f341af8f8f19e933966908bc31f093c865b98d37209a27c456390691f523f2c6798d43188e29845908b0312de31cc7904fcb9aba1c443528fca95ff27dc5b9904d02662b145608b9f1fa62d3c6988b2d1992377e50f8dde97872aac5548ac714c22b8c5908d0903562f0c6348b6b1b1a055c57f4b53a03e39ec1f3845316a62cb45918cd919e238ac0ec85531a792a0e6758a829e7336cc6908d8f18823e12745cbed1d1531065938f51165d2d865d28a210042396a628cac515823142695cd2b16c126165638d5d1f06311c5158c4316162b8c5e64b0b9022328c6bc853d1616339a7c1cbed15c23e0a7e9cac515820acc7d54e05958a2b047024b2d9b523a6c0ff4a7394e628445968f8b1fa6261266bca7313093dc666b8f709edb335c7b64cf999f2310268aca73137a0a4c68a4fa594e63e927cbca730be634547cb8ec6962f29cc58b4f9f9e723e7a766ccd71d99363e6c78ce495ff29cc57f4e3994e638e271dca731c753a2e5398e8a9cd729cc7354cb7969632da732ca731cc92bf65398b2c9c4f363c7134d259b1e3492655ccab1f3d2c8e5398b2296cb29cc5b24e9b965e26cc4dc8f3c9b532cbc4da89bb1e7934fe6c78b2f164e36cc5638d2119ca410c5aa8f8520d23ea47a8c21f05263cf2633c21f1e792ad60ab8b3aa0473e7c8118caa9ebb42040ab80811eb929e65168a311e8d39264d589ad1c9d410e6c78b2f189e36cc6908ce5208639247a74d9d92d63672539cbf914e629e47f78ab514c2318c6338b209b5f16ac6534a7394e636bc7a84c8597ee321267eccff19f929ce7cf8a73202a34fc2b08da91d8e3a6c66c8afd12fa32ac6b2890d15f62bdc81b8f851d7e122477c8b8f14f940de81b8bdb14f92aee5718e1894e7363c74d89fb1a4936a681b8d3f202a36a453989f315762b8c3ac8bcd19262042539cf9f14e63a6c66c903715fa34fc80a897d195635944868afb15ee411c81b8bdb14f9411e7c2904717c629f2835cae320d529f669f9015206e2aec5518a7d14f62fe47318f72992729f453d8ea69ee7198c76c4da99f3e29cc74d8cd915fa34fc80a897d195635944868afb15ee249c3be8da91f0929ce66b8e9b19b240dc53e8a7b14f229cc4c08e631ed6))) (q (q (ReplayFast.packedGroup 6 0x2fbc59584cf0b56329a584c71103ca063c70e8b0919cd2b1638888ef0a1638746528ce694db38a45368cb69f572c2c70d4fcf9f9e313a693ca6714d2349a816cafd205a2c5a55fd015157e2b0c7d54f8b95fa15847c58c471a6d33965638ff11a7a3482563c9b11a7a34846ac4bc994b2352c5338bc895830e446ab4bc994aa398a6d2cda5202b295480a4b5989f236a2766cb9d02d630d2536ca6d1d99295652a8b5917922f045608ac714c233945628771164235846b54a5596b22f9c5638ce514aa294c732877121052d665718ac714c233945508bb90ee234245904ac18bfe2b1e6728bb9158e2b0466c8b5917c22cbc5288aab153e3ecc0a788471d2e3ad400690331b1a055c71d4fb399ca2b0466c8b59165e294454f8ed11c523ecc74d899b16223fac73d4b2f958233647688e291f662cbc5ac8c731d3641c44cd8ce516ca0e446818fa90eb238545518b11198207647f58cf4958333945dc8b650722340c5638ac515822d546558aa315c6337c7f28cf9164e3e145558fef16e634dc69e8f5d0aa640cc0ec800d19463ad44c7814f19ea2f3461381c1187e33ca7f7cfef14da407c6478fb31faa04c44cb4fd5a03e3ecc7f78a6d191e33945518b11132d33e65628cf89fcb1d646728aa31fde29b44cd8be11fca38547c28fd51a6e2dcc80f8c8f1cf63fac7d94e1599ca2f843ac8ae315463fbc5dc8ac5124e40cc70a800d089e044c5468eb31dc233427eacce517c23f945aa8ac71faa41a44c28c5105d2146c17d8d2b19e12616563906919ca2f844c24cf18a360bec6f64c5196ca0e446818b5516e634f42a981d919ea34dc5638cf318a22e747158cf11956337c19e8ecb003e40bc8128b38a05f2b1c5aa8cab19be0cf45b283911a062dcc69b8d3d1aba33cc2a98c4303b205ac7158cf519e2314481750258042409267cccf91f5240124c2c1c1058e2612792c9e31e49323e59789b313723a6c6478ecd19363362803cb9d1de936a648d8e42932f266c7f58e7a93372cbc5638ac51582266c4cb89b51b5233645aa8cab19be401c6b98a6d196e2cb47d989871742280c84b8d311991261e6d48cd91f0a33945ed8a9f1b5233645aa8b2f200e2dcc4c389b51ae629b465b8b2d1f6634dc5638cab19be1d744cc899b15c63d74819800d19fe328c70f8d25185227ec4a28c0317f23b7261fcc3f2085425e5bf9096962333945f08b10930f36a466c8b2f200e261c6d48cd916aa2cbc8038b7315c633945518ac71a6e32ac5968b271f0a3d74819800d15562ee40a78eb4930f1d647d44b2d8bfe2d941c88da919b234f42a981d91a062cb467a8ce50c1e2a84672898709f235ba4c3cbe119c92cb66d48cd916aa2cbc8038b7319ca2b1c69b8b2d19e607047e58771169935ce59789bb136a3fbc7668c8f1ae6261c52f8ce515422f843b890651e99261e2ff8fee9ae73fbc6728b650722340c6d48cd9165e34f42a981d91ae633d43078987136a26ec7668c8f14be2a847fa81ab19de263a6b9cb2f1b5233648038b7316aa34dc5638d7319e631446558cdf158a2b0461f8d3119912cb66d48cd9158e2d546558cdf165e401c6288ac5158230fc6988cc8987f2e9c65c49879b5233645aa8b2f200e2dcc69b8ac719563d746188da919b22d54597900716e634dc5638d7319e6307c7f78d3d0aa607646558cdf067a2d941c88d03158a2b044c38b9d187e33d46288dfb174e410e6988cc8987f33945f08aa108022c426b9cfef19ca1dc46728be31fde2a840e08ed918ea00545905007937626d48038d7318c533966728c3f16e6407c7d990431fde29540f382c1165a33646b98c9b1c4930fe6728fef14da2cbc61f8ff3188233947dc8fa9164e3fbc6398cd91f0a3fdc4f88d8f154e420459a896516ca0e446818c5d1a7a154c0ec8cf5209a34927f9d01f20863fcc8048fb319e233647158f751986079c596504d93e241340998d37158e334c5ad8d3f183e17ac7938cf2a10334dc56390809f7327c469b8ac720d23ee46728db316ba3ee47fb904d16ca0e445628ac11e7e34f42a981d91c5641141c38d571b3a34c466450459f7233948224b5d9a42363c5ac8f850e8a24145538b35001a35045fc8b5ca08b3fbc563882d208a3e9c20e853d1e8638e279fcce519b23b447148f3f1f653ee662e8ce516ca0e446818db319ea07642a98fb91a7a336479f8d209fef31746728b650722340c6d98ff71f1e3fdc6728db3164638ac0ec85531f7234f466c8d2105822cb27c7ccf503b2154c7dc8d3d19b234841608b2c964730fc6728ac719e22c8c4f88f8f18fa34f45a98fa918e62c9c6c789871fa6408a7c7cff719ca36cc7c78c3f19e22c8c4f88c271a6e33945638aaf155a3a2c61f8cf1164627c46138d3719ca2b1c5578aad17ba38145ee8c270e8a32fa702cfa918e6363c7e98cf30bd62a9c5b5800d1a822fe46f24e8b930e2d646c78fd319e62f942f58b271f5224146ed8985016e1d2c54a8cef1d7238746738dcf16123a2a7c7cfb91a7a336469082c116592d4e4f88d37158e41a263ec9f11a6e33945638cd918e641a47d44b279fde29b45938a5518fa122410f8b529fef309c69b8c5d19ca3fbc5b283911a0636cc5638aaf155a3fdc6908d8f20862d5469e8c7316b23ea42a9898703b22f748248cf50e8a2fe46f283f319d6361c6a58a851dc5) (ReplayFast.packedGroup 6 0x40544fc8da701ea362c3a88ef7186a2e3c0998b1f2106358451d8b3b094e3b3465e8d6b05263b1c20e8fc09cfb2cbc52a901502662c7c8418d611b4e28ec59d8d6b1cfa087c763822707662fb47cf8cd70722340c68585531a7a33647a88cfd14aa29d453b82c71b9e2ec43304cfd938a2b1c7e78d1d058e33f47474b2b94aa3e327e0c22717da2cbc84882c71f81369e52a901502662c7c8418f9f19ae0e446818d0b0aa63d446b58d611b161d444158cc71b4e2cac74e89db14823e1c3888b2f15be40540998b2f163e35ac0568e5f1d8d2b7e73e899f0526108476382c715be347472e90211fe1397669e8ccb1a42327474780fb19fe19846734adf94aa34f466c8c4f1eea3b3c6658c9d01f6339c7c6866093b7295480a89db1cfa271c0998b1f21063e7c66b83911a06342c2a98f511d3a2f946b08cc71ad62cbc56f829316123b1a56fc9db1cfa295480a8133163e35ac41590831f3e362c3a88b2b133e41047638e9d165e358466389c71ea2335c1c88d031a16154c5f28b089b6f3b3c6278d1c96132954163871115f22b8c3ac8df918da2c246728db715462b7a4edd0151d3a2cac4fc8133163e420c7cf882b1b4e35846638d6b1b163b0c4ed901502662c7c8418e9d1ac2331c6b5821f1d8e0a64764850b07aa23bc72e901502662c7c8418d61198e3a746b5821f1d8e0a644088d79058e339a72ecae31ad1276e5978e5f1d8e356c4ed8b89170e39744f78e46965f2c7c1ea8ec89cbf04cc58f8ae31d9227b614c850b11de35a44088d79058e339a6b4c7591c3928f65c48a3d1de93a7659589f902662c7c8418f9f1056369c6b08d8b0ea2129c74e812f17423f2465e8f87173a2e946b48f231dea275473e89c9139a39cc4f68e5e9cfb29540998b1f1f3e335c1c88d031a16154c69e8cd91f6620ac5288e7c965729540998b1f1f3e335c1c88d031a16154c69e8b2b189e2c647674b2b94aa04cc58f8f9f19ae0e446818d0b0aa634f458c8a1d991a40847b74a519372294266ac75915c62c7c7648df987aa2b127a8d01502662c7c6b58f9f210635846c587511d3a20ac4fe8b991d92394c7a8903f1bf23b1c66a90271df2331c6d38fc9143a2eac1ea8133163e3e7c66b83911a063a745958cf50bae061c78a4cd594aa40540998b1f1ad637e47638f51191a408476490831f3e335c1c88d031a16154c69e8cd91ac2362c3a884a71c5a347466a89cb165e405452a8f51204204cc58f90831f3e335c1c88d031a16154c69e8cd9191a33544e68e2d1a3a35ac6fc8ec71d3a394c7648d61094e3b0c5798c3d143a2eac72e8c311f920b1c55486eb07aa3eaa597ccc716762cbc7668cbd17ca0b1c55486eb07aa3e0a597c9fd13c204cc7d98d8b025e2e847868b2f1629335680a8a551ea204cc7d98b1f191a420c7cf8cd70722340c68585531a7a33648108e2d1a3a35ac6fc8ec713063b245cc89fd1ac2362c3a8882b1cfa275477a8c311f922f941638aa90dd60f547c18b3b1f5723bc7d54df994aa3d44646902102662c7c8418f9f19ae0e446818d0b0aa634f466c8b9913fa35846d889da9ea3295480a8133163e420c7cf8cd70722340c68585531a7a33645cc89fd1ad635847a88a55189e04cc58f90831d3a394c7648f9f19ae0e446818d0b0aa634f466c8b9913fa3584761882f1b161d442538df9136235347cd84cf19aa28ec59d8d8d1f9232f477a8ba70566292c6ec4cd594aa04cc58f8c4f21063e7c66b83911a06342c2a98d3d19b237e44d88d4d1f361a0c74e8e531ac23b0c4158cc71b4e113c50e8bab19aa273472e8c311bde3f2266ac133163e3b245cc89fd210635846c587511df23bcc6188fc9181223bc2858cd49ea33b1c7a889da9b1b089c5f68be5058e2b3a6f7c2c71bdd40ce58f8abd1d9137e652a8133163e313c7678f9f19ae0e446818d8b0ea23dd479e8d0b0aa634f46fc8a5502662c7c7c68783173227f48418d611b161d444ea8ef51f922f941638bf91e9937e66fc8b189f67295458f8f9f19ae0e446818f4116dd323653b8a751919294679e8982965f40540998b1f143e35ac6648abd1d91420e80a8a111f3335ac7cc8ec8965724145954d619ac232aa529caf315ea331c6554e898eb2129c57a841d19563a248334d6195863b22507ca2f1a862c7c66b4a099412283c2464d3794e630665178a331eed304e5708157154e2f327bfc00d17be2a9c5b54da59b4a2b0c82a8f7f142233cc7a48cd69e5b1b545bb8d809e0b389c6908ecd1f09415680a8ac3157a332458b8c451ad52cf618280b91c39318e4db89bd18c53dae68e8f6b0582079c59e4dad94aa34f466c8fcf13062dbc68e82c103ce36b27e8c9bd1fa131b66128c6ca0332e9c0c390189343268482a4f3393f23cca747cbe115423a3a712cb371c4938d64e08e349e5328a47944b8197023c1278cc9e31e3126b64d68f2c9e1f28a47874f23935a3c8a78dca691e35297652e8c12941b28345138c189d93369469b8ec89ad734dc2b04b5f98022d7a585c29916153e0e3528f8295bf12ac56f4b4d8bfe2d327faca611fe941565bb9054976f2ddc5db503d85da40f283ec9a320f9263e551898e9c8b28847224fd987663f627c3c9f91f0d3d767ae8648a06b26a481a50918d4a424276acb6f1da940865b7902096572b8c52a85eb0e222be45628b091b6e)) (q (ReplayFast.packedGroup 6 0x2c7c8418fab0722340c68585531a7a35845468ec91e4a2cbc57189ec9e4b2cec5f48ae11b1a1984267818f19463c92563cc7318570b1c5978b1f15521bac5858e1b11de3b22722c9c51366119c4fc8ba1163e420c7d583911a06342c2a98d3d19b235ac6b084a71f0e2eb47638e45076627344e48c2b1dea30d46048a53198e30f45638c2b139227344d98ba1163e420c6b084a71bda32f45d28a0b1e523a845bf8d0c958f3dbc5198ac713662e945058f291d422dfc6864ac7997a0a641638ac71f560e446818d0b0aa630145b98e5c958f2b1c4f08dff175634326ffca0b1e523a826f6cfab0722340c68585531bda332c6ff8c9c9bdb3b3c6278e4c9bff0a6422783b3138a0b1c3b58c731d363e6c23481611bfe37b416a8d4a9bff18646ff4c2b876627144d88b1f210635842538b9d173232f461584a7163e420c6b08b9d197a2e645c783b3149530ae59d8c2b1d9e35646278e4c98570a647d583911a06342c2a98d3d19b2332c6908c9d16e603ec615866119fe40947478a3298570b1c673502594ea29dc5d886609497089c5f68fab0722340c68585531a7a33645978cfd14ee29d41638dcf17621982722c9f9163e420c6b084a71df23bdc72280f514a630f25d6cb1f21063e7c472821f134939867308c5f175931b63ac8c6c9bcf2c7c26384a7210635846f38a53187a2e9451089971abe34326f3c9971bce1a1c6788d0c9bcf2c7c6b590831ac2379c525902518562e5c4cb8fb30b7a0f244358a4318aa2e145c18b9f1492291c2f18d0d143e061c78f8f2f05fe10bc46a86471b7237244ca8c0f00f622247868d7b09fa381a6f3cec713ca292c8128b1f1d3a265c8418d610eb2379c5218b8f19062a9c63f800d1946304c6e68acd1d91320e5258fe49bcf3a7420e875915d2307c2148fab07222c7c8418d611bce11a43418d871d963c746ab8bc71c5631fc6414a4ba04a2c7c74e8ae9132e30bc6b590831ac23f245ce8dd91486292c60f85bd1a1a3b247638a1f030e3c7c4f28759083a119c77a89f31bce14f46518fc0a04b2e9c686502f862e2a8c5e64b979d3a2b846868187174e265c50f8f1f08ce3b343438b1f1d923a745f48fe5172e40bc5214b97956a2a9c7d583911a06342c2a98d3d171e2e7c5cb8a8d048a2d1c6658c9d094a3b5c667c663067632b415f8f25848a2a8c5dc8bcd1e4a333a678ca1f19e13f967d583911a06366c5598fe4948737ec5218dc296732d3c712502f963e420c5298fab0722340c8178b391996366c766846719e2343259ccecf189e2872817cb1f210635846b585bd1d8e27942148ae1154e2f747d5839116d6194c7658d571c56276a765cbf50fba3c72678cba7030e3c7a80acba7069a3c7a4bfc97f20293d0652a8f40965329545944f5394aa3d4a5b6cb6d20292ace52a8ab29b3729546cd4f7b94aa3dea640ca551901281652a8a049f3729547cd4f9594aa3e527c6ca551f193a9e52a8ea6996329546584ec79d8e4052685ca551a1538de52a8e369cd329547344e3194aa38c2664ccc920292ec652a8bb09a5b29546964e6394aa398a699ca551a65320e52a8c829fcb332c7268fe49a572ba478e4f1b9e362f42628cb1f0d763b224c2c7e71b8133467398dd911be3c8a837cb1f210641bc6b049978e5634327eacf831675323e665901f9c9a3dba64ccbbb193130fe1598d0c9b5f2b9c5f78dae96e72c7c4378ec89933194c64c8fef94ca29a45e84b2794aa3eac1c88d031a16154c69e8cd91da238a47d982c103ce389267cc98d1c493a5652a8e949fcb3b3c7b78cdf989e40825aaca551f560e446818d0b0aa634f466c84211c2b0ecc73e4fa9848a3b225b2c50b167531ce52a8fab0722340c68585531a7a33647688e291a3a28cc5208e7b94ee3fae79a898096230a4c4cf499b94aa312c64a8c8114fd3a565388a6f1d293a6e52a8a7714ea3a52837c6a520dd2ad658f90831ac2020455a4d538d3a1c2c6a94b1585662afa816ca2f20593e667cc9014945f40545178f989a1b405458f90331ad6332251aca55146a284469e902d1a193eae58f8f9f19ad31663c28ee8951b34847678c4f208240847f84e5f8e8a0bb40628aa518f62cd472f8a570ca625947328b6714ce352a545c9b3137239f2686cd0d0aa5397e5528e5f1bda2a2c5468c591c19397e72f8682995719248418caa9c8f29546cd4e5f94aa3e6a7adcf5b20292c5e5178adf162d3eb67d69014988b29546854a339f9e3472517c649145e28cc6228af515f23dda56fc6491a622bf46228af515f234da520ca7514de33866708fce93b729546999071207d3a765188a3b1ea32c7c59d8d609d6f29543ac8ae315ea213c20e8f0719463adc7e0cbcd159a3732820cd21158e3b3c53b8a75189e29fa693ca550cc60cec7338d2314b6349c7314e7d9e7a40845a18d4d1c9b29dc53a8a7e9f033cf464690211f013c367868e4c9b4f29540998b1f1b4e3e7c66b83911a06342c2a98d8b9a7a2c645a34da7a02a04cc58f84a7210635846d38d8b0ea23b3465e8f9f17ca39f45978d6b105641047638c3114762cec5f68fc1202a04cc58f90831ac2369c51d8b3b1cfa2b846b5882b1f3e41047638c31094e362c3a88ecd197a2fb4267841d1e393f061638dce9cfb04cc2538b1f210635846d38d8b0ea23b3465e80f513f230d477b8b8f1cfa) (ReplayFast.packedGroup 6 0x3a747bc85b315c2307c6dd8c97182e31c47228c17200e3a7451d906f165e309458f8fab072230a470d8ec90a4220440f290911ac635e46358e8719ce10ec56c8cb308460ebc1788c151652376c80d4c7198e230b46738661099e328c8488bcd15520ebc5194e759cea282c5d58d0c9cdb39c44d4821f1cda40d45c58a0b13b62f9461e8e2b17da355c0908dcf099e16dc8484bad963e420c6b08e451ab639645288fb31f3e2c445d68e709fa3401c8378b2f163e420c6b08e451ab639645288fb31f3e129c61085e90eee239461e8e7117da424458882931fa2133c60f8be51b9d401e58f90831ac239146ad8e5914a23ecc7cf84a7197a401c09482d30ea233dc7628ec114d239c463c897b134e30046a885e90eee39d46f38e2319a236126a8ce45163e420c6b08d5b094e32f45289007180225ec74f80910ea23b041698ec5025239646a88b9719a216cc64b8d8498f32c7c4ed8e2b1f560e4472290831ac2356c52890071d3e3ecc72c8f9f14d239c463c8d571a06342c2a98d3d19b23b447148e25056e0a4c3a88ec10252129c65e8bb51c5e17a43bb8e751fa22e5c5834e2f963e420c6b08e451ab629448038e591f3e38bc58f89db1c563eac1c88e45210635846ad8a51200e3a7c7d98e591f3e29a47388c791aae2ed46818d0b0aa634f466c8ed11c52389415b829301221d447608129094e32f45cb8b071ef1354658f90831ac23e7c717ca531c5e39d2583ccd1160e33d460f8a8d17fe314448d8aa317c235446f44c79852602442538b1f2106358465e8d5b08ae31e43f38f7914a529a658f90831ac239146ad8a51200e1d447608e9f0252129c65e8e591f560e446818d0b0aa634f47cf89c51352239410f90351cda2e2c5bd8a0b13b630f473a8e2b17d22b845cb8cd11aae33d45468bf51036314448d8bb915462f8476c866319fe3e6c5e8878314d22e046f48e650eda051c52b8d269c8b294458f90831ac239147e48da69c8b2c7c6b58ec7165e39145288f251b1a2c9c0038e9b165e41bc7d583911a06342c2a98d3d19b22f946c68661165630ac5194a519f560e446818d0b0aa634f466c89b314a1369e6d38a1f1a19369e80382d3094e2c7c8418d61197a35ac7638e591f3e369c3a88ec1025233445cb8e9d163e35ac7638b1f1d922b848418d6113ca3eac1c88d031a16154c69e899b151a33d45518245120a2f3415f8cad1b51369e73a8ba51b4e379c4cd8fab0722340c67a8e591a1a0d3478f82b31615369e5ce89f91b4e3eac1c88d031a16154c69e8cd91da238a47d989db1c4a2a5472c899719e2343254accf5152a2a8c58f90831ac22794628898f057e32b46d44a95951a2d3c1598d0c9c37386c54a8e1c9617314458f90831ac227947d583911a06342c2a98d3d151a2a8c4c782bf195a36a2668cb9d1cb227e46d38ba1163e420c7d583911a06342c2a98d3d19b23b447148fb313c234341598ba7169e33444c58e249fbf2b8458f90831ac227948178aa31d6d401e2538b1f2106358465e8b9d1cb227e47d98f9f200e3b3477c87f31cea39c45108ba5139a39ba833c41d1a55391658f90831ac20a641138b3a9b1b2c7c6c68ec89cb339648378b2f1f560e446818d0b0aa634f466c8e4520ce1fcc73e5067a0ce2e64722846713f22c7c8418d6b1ac2401c77a8d5b1d8e3f7c4e3909b058e2f943ac8ae31f560e446818d0b0aa634f466c8b0b155231b45194fdf9f560e446818d0b0aa634f466c8f809cb33eac1c88d031a16154c69e8cd91c8a119c4fc90070fe63e02585cb1f210635847c18bcd16162cea833cfab0722340c68585531a7a3364722846720ce2e6c7c050679f560e446818d0b0aa634f466c8e4520ce1fcc7c05067963e35ac8338e591d8e391423389f91f560e446818d0b0aa634f466c8ef3200e2e3c73e82c7163e420c6b089c71fbe3eac1c88d031a16154c5844fdf96762fb45708dcf1fbe133a615c2c7163e420c6b08aa90dd630ac7ea4e59963e420c7d583911a06342c2a98d3d19b23914528846713f235847d98f9f1ab62c4477c8ef713862e2407a8e58a0cf39142338b1f21063eac1c88d031a16154c69e8cd91ad635848338e4516aa2c7c28f846713f2309402387f3200e3b2458f90831ac233545a08ae11675419e7638d5b162239f2803cb1f210635842538cbd1f92401a66acb1f1f560e446818d0b0aa634f46b58ec719b2011c4e38d8d185619845958a3296832c7c7d583911a06342c2a98d3d1ad63b1c66c8047138e36343308cff194635a45958ad719ca2d045194e4588ce391466a8f17163e420c6b08fc91ad6356c7638c3120ce0ecc4e28ac6a0cf2cec3ac841d058e419a66acb1f210635847228fc9165e35ac6ad8ec713f2335458f90831ac239147e48d6b1ab63b1c23389f91732315c58f90831ac23f246b58d5b1d8e30bc6188e89076627145634e899d122cea62bcc57198e2c7c163875915c637e47644cd599aa0ecc5f28a4b16763b2457189ec99ab2c7c8418d611f9235ac6ad8ec7186233547648b8f165e2c7c8418fab0722340c68585531ac2410454a8aa313da3b4c59d841d193a2fb48258723099e3742820cfab0722340c68585531a7a36343308cff20822fe47214cd5963e420c6b08fc91ad6356c763846718ae331c1638cd49b1b0b1c58f90831ac236345b28ce69e4b)))) (q (q (q (ReplayFast.packedGroup 6 0x373c5b68f771b62366a580ca11205a0e446818e8f1b52347454f83b31b353c6e7c08f1b13362f9459d8e2b142240b41c88d031a1a09d43458a271446115c6e28d7109e2219c6068cf51b32246c5808cad1a3e0fcc5f78de5088e3eb2580ce8f1b5234744f981db16013c6e69c8f1b133630145f28a11205a0e446818d0b0aa628c45168a1719562fb461e8b0918853c6e55a8e8f1a3a3c6c665899b17ca284481683911a06342c2a98a351a1a180c514891b1b5230ec76d8a9f193a300c6cd8b191726002c6ea4f1b8a4a33d24d0cd5717e22ed44d0866319fe19846e78df5160a39ac5f48b031e360aa473049a19336284481683911a063a3c68e852519ea2a8c6d44b0193461c2c8184d1f942e198c67f8cad0cc20fcc6e78df5160a379456c8e6b1f5a2c0468f4f1f93362f9459d8e2b142e28d466c8ed11c52284481683911a1a313c7e78f751d9e32c474d8ccb0676063c74790611e3e2fc45f68bef1aae38ec7d689a10a1640cc69c4f1f942240b41c88d03142e34346e78b051eee38ec6cd822707663c7a759cb3b1c5628d466c8a11205a0e445fc8eb31eea38847bd8d569d672cec5fc899b17ca284481683911a06342c2a98a3519b23acc6658d5f142240b41c88b3b1c5632d46ab8bf91ef5357e69c8e4d1abe2ad47478e431a3a2a7c6cd8b191c5a3c5c2f38c9d187633d278fca4d16d938865088d0d04ea289c51180110daa38826afcbe5142e32ac5188a2d179e2fb45f78ddd187a3eb41808c431d7230fe28590338532339a61dc99b1db612944168c3b1f592ad650b866319fe19846e78b05044e39aa4cdc86f12963eb27bdcbb517e22f9450b8ddd0f0605841808cff1ef63ae476d8df5190a2b6c7d64cb59422343413a8a271446004422b8e209d6739347b74b3b9a6641c481f4f77942e32ac5188a2d0b7e15947bb4ae1946228b450b8cab15c22fb45f78c3d1f5a310c2858b3b19cd2b866e78b3b983e38ac508902d0722340c6868275144e0b1c2f5812116da33d46ab889308ae33725d6c4ab07aa3eb25cdcfe5121a2e6a658ca7714ea32c2597ca7714ea2ec252dca5b14ae399a837cac318ff40b456fcadf1d912c5e7d5902d142240646d28b171a6235847a48afc9b273b3c6278a1ca0c329dc53a90609aab2bf46aa8d9318852c7e2be8637162e3b2265ecd3d1fca04cc6658d211f6e327278bcfe5121a3c5a666cb93039633327f2cfe5197a2c7c5538c7f194641bc59790831ac22eb459d8ec911de2b8c70c4bad997a2f7c5d68ae118fd2eb65538c7f194632f48378b2f15c62f3263fcb1f197a420c6b0800d1fca2f7c63f4fe5975a3f92570caa7197a2b848378b2f19463acc70c8ee197da2bcc2ae830521223b842678ad31ba132f62538b1f2106358465e8cb5175a3f944cd8b1f2106358459d8bdb156a2a9c58f8ec911de09145718e19057e32b45fc8ed89337266c7158fab07222c7c6b58d031a16154c8418d3d151a40cc66484a71ac232d461e8ba5187e28846af812f1e3e25ac6ab8fb314a233647688e29202a38940bc8c0d105639e476189f719e233d46288b3b1d9223bc5cf89e1175a3f9455a8ba31f3e2fe44098991164e206c6398e711c1239cc7878c070e3a2c9461686cd1b32111c6f283f3016e3a447778eba98e7288458f8d6b138a16346398e6f1cbe251c7634d5f987e2e7c4fb89e1094e2c7c8418d61196a30f45d28a21174629447d583911a06342c2a98d3d19b23b447148fb31f6e2d3c712898b131a357c7878e5099e330fc5cf8a511f560e446818d0b0aa634f466c8ed11c523ecc67883e7025e2ce2667cae117d2333a65acbad1fca2c7c65a908314a62e5c7d583911a0630fc4cd8cf5156a309c68585531a7a27945464cb5996a287c6864cb5963e420c5298b971f560e446818cb5156a276c7158cf518a2356c6ab8bf515c204c42db8c129ab7356c58f8d6b175240cc664896b1e3d304e6098ca31e0d32d65d68fe49ab72eb47d583911a06342c0978d5b17ba366c6608bd717c232d47db8ed29ab72c7c8418a530d0e35ac6ad8ec7126e04bc5cb8a511f560e446818d0b0aa634f466c8ed11c523ecc72289e113ee2e7c7db8b4f1a1a38945fc898b131a2e9c7898f1514863c8c60f87e71d42281c6ba8ab51e9a332c6458d331c5633d46a28d569e9b2c7c8418d611fe23d346c88c7e9aeb2eb47f24e45975a3eac1c88d03133633d47228ab51fc939166288bad1f560e446818d0b0aa634f47228c4f15663b3c4f28d209c8b391458f8c51133638ac8418fab0722340c68585531a7a35844f28d2118fe00346518c130802019468e8d751aa641f24f2caa71b5232b415f898e9ab7266c0978b1f2106294c5cb8bad1f560e446818d0b19ea356c4f28fb717ba33047194d5b963e420c5298b971f560e446818cf5120a31447228c13057e361c6ad49e5978e2c7c48290831ac227945708bad1f560e446818bdd1b363b4c7ef8521083a3c726adcb1f210631fc6b04e45975a3f92737cba51cdd401e6998c8a93af36f44eb8dc89fa32a945b54b059b9e2c146fa4bad975a3f44803906f165e2c7c8418d611c8a356c72c8a511f560e447d98f9f094e3a7c7368e9f1fa22c7c8418d611c8a356c72c8f9f1cea391414987f3138e02447e8900720de2cbc58f90831ac2356c7d583911a06342c2a98d3d19b2) (ReplayFast.packedGroup 6 0x154c51a8cd91a1a168c4868a25144e272479e89d51b2e42344e88c310476346c64e8f611b322f5c01f8deb057d375e77c8c311ec2375c2904dc199ea125c6e08c31139e1d647b04dd99bb230c46338d39139e1d647b049cf9bae1482516cc8d189e3b3c4c88c491b52375c3314c67a0e234cc7158c4f1d9e285c6558bad14f22e7451a8cd9142240b41c88d031a1a0cf44868a25144610ac6ec8dc1184e307c2de87e719ea355c63389fd1a4236a448d8131050a28c2633cef913aa319a518ccad07e6378a646ca35143a32344fc8b18991b40846468a31145a285c6558a3519b2273c6d88d391f86285c6558bad14f22e744c18b7d1ace28744cd9021207e323451a8cd91c5a3acc3758ccb1322285c6558bad14f2284481683911a06342c2a98a3519b234340998f61057e33ac6568e8f1a4231245a78b7b13921adc7c08cf5211a1d141768c9d17ae37724e7ca1719562eb453c8b9d142234344868ef9142e32ac5d68a79085634e46188b7d207e28744c18d67173a2644508902d0722340c51a8cd91a1a24340998ef3139e284481683911a06342c2a987f31b15273e7c089cf207e260c6b38c85142e32ac5d68a79085634e46188b77195a0afc3ac8f6096ef284481683911a0636a47478cf50a4a34724e7cd2118922d3c4e78b77200e309c35b81ed19ea24147b085211022328c62f853d1ac6284481683911a0633d47158d0d1ffa0a146768e171d461ad46ed499b946a28446868133184e32145a78d209ec32b8c5e64b7d9742285c6558bad14f22e745088d0d16fa262c7b04ca780de329a642c245062e3eb24c8ca1719562eb453c8a111a1a26445d08b9d190a26445518a1719562eb453c8b9d146a33647688e29142240b41c88d031a16154c686890d189e29047678c491356266c5bd8c4f1d9e332c50b8cab175a29e45ce89f3146a3364508902d0722340c68585531a1a24344d889c9200e353477c842b1bae34e40b081ed193e393458c499b9e7a3dd45388aa91632426c61c8980990b32144cd8b7d16e9266e4c18aa3142240b41c88d031a16154c51a8d67151a2aa40f38d1c990b285c6558bad14f22e745088a3519b234344868a1d1f022aa458c909b1a39393678b8c9c9323284481683911a06366c5598ccb14392dd65ba8f6093ab275477c4b3b97ca04846e74bad975a262c59d4cdf9d9e337c7f84bad96762e1c4d58d67175a284481683911a06342c2a98d931996264464e4dd7942240b41c88d031a16154c5208a3519b23e6c7318a711f9d26465088d0d0c0628a451289911bad359e51a8cd91da238a4508902d0722340c6b34bad975a39346428a3519b22cec8038e7d142240b41c88d931a06342c2a9899b151a2e1c686890d18623ddc7ab89fd13aa3f5a726ce4d1b8a2f646e78ce717de2de26b3ce251e823b524eac9d51de9266e6e28bd9142e266c6b3866316063c7a6b3c99b167626ac51a8cd91da238a4508902d0722340c68585531d1e32148038d671c9a2f6459d8b87146a33645088d0d121a401c73e8f5315c2364c7bb8b1921363d5a6b3ce7d1a3a271c7e78a411acd2c0e35287111cd5359e5388b0598722602642ce4d1b8a2f6459d8b7b142e2fc46428dcf160a37d414087ff1c720aa46b38b031be139360038ceb1b8a2f6459d8b7b17f23772642cbf11b8a2f646fa8c8516f31c8c7d64dc5967604848038a11058e2db40288121183e2cec4d58a3519b23b44714902d072234342d18a25144e37146cc8d5716f239347c04dc59c5634cc838903ea00f2844816839116ee355c6c98e2b200e332a4c9cecf189e407e810901e9eaf284481683911a06342c6608ab320423d5a6ebc9931bad3ace51a8cd91da238a48308a329e3f33fc6568f1e96772cec7158a3519b23b447148a11205a0e446818d0d0b4609d45128a2714463acc60f8051058e17ac0908d9916da33d46ab8dc51b2a0b141998f81151639364dd841b1c4a0d2468d4eb39d662ecc5378a7117ca398c0b08bf91bb93c7e3308f1e9d672f94508902d0722340c6858553146a33646868eb31c9a313c7e78f751d9e281c6658d21189227847bb8f61172a32743b585711dc625945b38bf91a95312651a8a11205a0e446818ccb1a4231246cd4e4d9c9a3acc508902d0722340c68585531ede33946658c491c8e3acc508902d0722340c685855319ca3dbc6658b5119323472624c9e1142234345d08b991ec132667b581e705822cda846ca111a1a180c5148a2513a242325a8cf7717ca2cec508902d0722340c6858553142e2a945b589651b0e2d445b38d79193227845b78983146a33647688e29142240b41c88d031a1a180c5148a25172a3d845038e7d189230244ec903d1bae33d43d683e71c4931265ca8b6f130628d466c8ed11c52284481683911a0634343018a29144a322462487ad17fe38946a583e705da33d264ccc9d1e3e32645f68bbf10b638ea64cc9651af23ddc5558acf1f5a2b2c64c49a188de31ea5dfcbbf17de1a247d68ad116653c7e50b8dcf19ce2fb407d8e3a9d67266c5dc8be5167638ac50b8a11205a0e447598f1f1daa26847598f1f143a3b54646899b17ca2cec51a8cd9142240b41c88d031e363c7c50e8ccb191a266c5f28b3b146a3364508902d0722340c6868275156e1b546b8889319ea246c5808cff0f0619846ee8bcf156a)) (q (ReplayFast.packedGroup 6 0x30ca64ccc991a392afe4fb8c8b1a662bd457c8f5102662afc5eb907120de0e446818c8b1a6633d45768aeb0bd635dc5eb8af115da198400384cf19b63a347498b331bfa2cbc7c68a671cc63b945778aa51c152bbe83783911a06342c2a98d3d19b23f3c7b54ee5965e2be47724d779aee02246fa4abf9f9a2e7c55f82b3169e2e9c159907120de0e446818cf51c562bd457c8f5115d62bbc6ce8ddf1f6a355c7ca8c0d176a206c7ee4f0194c63c02838d0711eea41bc1c88d331c56355c57a8af9203a3f345f28aed15d62ed40908a8f1a8e02246bb5071a0e2322c8108c8e9a8f2bac57784cf18be351c1788df2951f2f945768aeb15de04846fa84cf18be351c1788df2a03b2bd457c8f5120322afa7bacf75203a25fc57a8af9151e3f345f28bf9157e41bc1c88d03112613c457a8af91ea209d422b8d0b0aa634f466c8a8f1f9a0f244508aed15d636745d78c271e5a39f45518ff113ad3dd655f906f0722340c57a8af91ea2342c2a98d3d1b3a175c5464ff19db233fc61886611ba12a3e57a8af91ea2406455f501d95ea2be47a8901d058e3f3480c8abea03b2bd457c8f51203a3f3480c8abe978b2bd457c8fcd1ea2243481d8e15973a280c5d289d51c29407680e906f0722340c5f28bc515522f945478661000e33ac5fc8ce4978b2f1433080071f1a2cbc7ca8d0b0aa634f466c852514652f165768aeb1bea02246bb4ce599ca29946ee4a8f97ca2bb4575877d1aed339666d8bb11c17295c52c8e0aa03b41bc1c88d0315ea2be46858553203a33941f38bf90bce2a3c5e28bb31fe22bd457c8f5120322afa7f8cfcd0efa34f47f88d2119b23dd468e8aa115da2bac6bb866119b641b2547caf515f23d442f38bf907ce339480e906f0722340c68585531a7a24345478bf919ca2bb45758be51bba0c0475c8df5011235da547ca8f17ba2f5c5f08ed31b36327481d8f87167d2a3e69e8cd915e22bac6ee878302c2336c5478bd115222a645f38f751a3a1bac5a44a8f97722a3c54b8d211ea636da672caf515f23d441638fcd20322afa80ec5e707ce40746728af515f23d447e69019157d33965f289c520de0e446818d0b0aa634f466c8aed15d61df46bb8a1119ca070467e4a11965e198280ecaf515f23d441638fcd20322afa81dcaf515f23f3481d901c9e2f32746cd83b31e2d34ae1788d2a95833f944868d5d19e63b346214c5b95e62be46234c1995c617fc5e64d619832358269bcd371ac13f2e66f8fcaa03b40746b0502399be408a6dfcdbf1ac13d1666f8f449f9b3f346b0507399be41ca843ccdf210d412666f9048a0d3337c8344c4799be311a4f3c9e71ac130f661e8d609ca7337c7294a1399be284a73fccdf1cfd395e66f8e569abb337c6ae49ad99be26b272accdf1ca93d1e7a38d6099e7337c6794def889e14f46f7498597da2ba420e8f0697532ea44c24ba5973a280c77c4fdb8b1a2e947ed4ca18c1e13e46508c5b164136965318e669e9335847a48da51a622bf2701cf971c062b027c5ccdf1f15358666f86491ac13d4666f8f509fd72a947fa4cdf99be3fac5088f8d001928466658a11205a0e446818d0b0aa6285c6558c8d168e2f4c64e8bad14f23eb45cf90831eba2a9c51a8d0d0c0628a45128ee91812322443d8b18968f420c50b8c8d1eba2a9c5b54fada106285c6468f5d154e28d466f8d2117b63eb47c68fea9f5b00345b54cdf9fd6271466f4feb94223fac7d68a17146a33645458b471ace364c7f59083191a3d7455386eb1b860afc7b08c85191a2a9c8418a171eba0afc7b08d9319562eb453c8a35173e266c4fb8b18990b32146904fad96da3eb46e182be9f5b285c6c98ccb191634cc8418c8d1eba2a9c508902d0722340c51a8fad19ea288c6908c850bfe3d827d6d083142e32347ae8aa708023d8435d879f1f59370e50b9083191a3d745538d8716692d1e6258feb2106285c6468f5d154e28d4508902d0722340c59a800d19fe2d1c6e19083142e32347ae8aa7166a00346518c4b1fd6284481683911a06342c2a98a350dd6397c7b08cf5190a0f9c5464dc396da370c8418a17191a3d745538b35001a336c1768ff49b8733d45118d21190a3a3a511ca1719562eb453c8b9f1422343419e8a2514461adc2de8dc29ea70b645a44feb9fd63d4c51a8cd914e229dc5194feb942240b41c88d031a16154c7a98d1d148228d466c8ed11c523faa818c9a320613d4e5fc8a17146a284481683911a06342c2a98cd915163d4c6b381e7151a364c6658c8b1a66149467a8c95195a0afc6468a9f1892420c7ae81311ec132566468a9f1892390a625cc4b192a320453f4f53946a3d4c6468a11205a0e446818d0b0aa62fe42f382c119ea2a3454f8c491c8632b415f8c8d2106285c7ae81311ec13236508902d0722340c6468d9b1566332c50e4c4982da00947d64991995a36a2646cc8d189e3b3c51a899113f22c624c8cc8d189e3b3c50b8cab175a29e45ce8991190a266c62489ab1316359a4c8cc8d1422285c6558bad14f22e744c88d0d067a28945118dd9132232346338d3920e234cc50b8cab175a29e45ce8a11205a0e446818d0d067a28945118dc1132232346338d39142e32ac5d68a79173a2844686890d0e8a24145168dd716f641c46998e2b189e3b3c6658a1719562eb453c8b9d142240b41c88d031a16) (ReplayFast.packedGroup 6 0x2cd65538f5d1669421e5ee85eb210e2fe46ee502b99c2347252cca5914ae40aa532ca651c6128c642386131461337e5768dcf0cc2133c6518ac115bd2c164358d32946328c476c4ccb9996264a53ac493076e39aa780c7071e012a7650f8bab0bd2396a5ddcbbb15ce2a7253bcaed1f962d32770cee117be3d2480c902c9dc340b450a8b1715da2b7c6b08aa715c63b8450a8b171ac23dfa770ce19179a2b0447784ed1dc23b3a533ca6714ee29d45824a67946629c45378b04a0e32eac65c49dd94c22772848cd2d0aa534de2a98d3d19b12b163ac8ae30efa2bb45628ce71a6e133c20e909095db0f5456f49d78d4a1c447674b11937a335c7a28b1094e73b845394ac187aa2b8c5e68e190aba23bc8488e6a9eff328c7bf4fe58d762b7a6b0cf5d02ae02046b08cd69c930d347da4bb1848a2b7a7d1c70b1f4531fe0b68c7e940f2e846608a06966f017459b8bb099f33d24837802118b53cf656f89850a163b3a5fec1bf0f2e34ca5adcf851f0e2d6a5bfcb7f13ee0acc5cf8b4f17fa3cf47248cf8999b3f946664e159fca3852837d06f15812f465e889d69c0738ac5768e0293ab3f944ea4ba9a0e22ea2711cde91c4540c66f49030948741c45214f879fca3e1a724ce491f5528f67f28a3c9e0b3f947824ecd9fca3b32588cfe51621425e84b8faa97fb2ff47d54fcba0de3f2a7f0cfe11f553ed67da8faa9bbf377c7d54d9d9b3a3eaa80cd0191f55408e8379022997332e47d54f5da0de3d727dbca671f6d3da67f28f689e673f947994bb7976e3eaa6e5cbd11b95426e7f2909a9e8b41bc7a249a59fca337c4d25073a0de41ca843d06f210d41268379048a04f3f94813499f9fca267a58dcb1b1f553e8e6f48fa29a87350c7d54a4d949a3eaa7eccfd91f552ade55b8faaa0d341bc83449e393c604ac13c8c36988f41bc6234f3d9e223eaa720ce411f5533d66ab8e2a986b3f9461a4e39a0de38e2735d06f1cd538de8378e369cd341bc7344c4b99ea312a6aed06f1ab9393e7278faa9cb7396c7d54e4b9c963eaa679d06f19e52b765338adc948b2f445224b4f94ce2d3a77dcfe51df53be67f28ef89def3f9477b4dfba0e237ea77acfe51de9313e627848c9b032bb46c04dc997a237226e3cbd11b8d33765768cdc9b7b2f446de4b639bd22d8a52ad06f19be29543c34e359e7a38d256fcadf205937763c186611bba2f3c5674c2fa0de3eac6178ac118b600847ed4a899e322a22795caed17122e1c6c04e2b9c56312a5e3cbc71e5534ce8378d331ad540ee73f86351ba5274e7f289d29de73f947798ef7173a40ec763831109ea3d1a81dd06f19e635aa79ec9b7137a3cf25d2cfe509122e926c4ca73205936965f38f1915c63692699cd5d1923316c6214a07940e3242731ca7114de398a504cc4f141141c619e8faa97a322847d54aed84ea3eaa627c4091f553f964868faa94cf04cc7d54de98d163eaa532ca6514ce37a25c6c9ad17193eae7d583911a06342c2a98d3d1fca2c644c9501f82622f32767cd37205933365018ccca0df41bc7678c4f203d3f465ee8fd0a0df41bc1c88d031a16154c69e8b1919962bb483783911a06342c2a98bd1193a41c46458d3319ea2a8c6c4903b1b362bd457c8fcd12362f8427c89e5124e30f44bf4aeda0e241bc1c88d031996322c6998cf51a16154c69e8af915ea2bb45758d2117f228446458d33157e300c838906f0722340c67a903d17ae41c483783911a0633d468585531a7a3364561860b0ae23bc47568e830f0619645988feb14ca2ecc7e78f6aa07b40f483783911a06342c2a98c9914822f5c5788aed1a9a29dc3b58e01176209226a6d06f0722340c6858553193229047a08c4f1a7a33647688e291f9e353453889b9186630e44c04c03957e300c5eb89f720e241bc1c88d03191634cc67a8af515f23d440998aed15d62b0c6cd8b9915ba309c58a8fcd0bd637d43308ead1de1284665e8c9d184e2c547e68be50bd637d4330800719d628446d6800719d6198466d84cf15ea2be47a8890d1e6625fc0628bc9155238326d6cd9b154a3392508c66120de0e446818d0b0aa628445958daca0772bd457c8f51121a40ec7c34bd1a0e241bc1c88d03191634cc67a8bd1154636225e8d07120de0e446818c8b1a6633d448d8be115ea2be47e68aa317a241c483783911a06322c6998cf512363fd4838906f0722340c6458d3319ea32ec3a28b6912362f8468585531a7a336467f8783001a348c83c8a33178a366c68c860b1a95348e67f800d0676348c331907120de0e446818c8b1a6633d465d8b6917c2342c2a98d3d19b22bc45768dfd14ce398c5388a33178a366c4938b349feb13e47214bd192fe30f65dc906f0722340c57a8af91ea224345788aeb1a8630f46218ecd1b362aac27c8ae31db2198c5e88a5b14ca398a65dc91b17c229dc53a876b19762ec43c14b69a0e241bc1c88d03191634cc67a891b17c2342c2a98af515f23d444868aa11b123f345b48aab20e241bc1c88d03191634cc67a8aa112362ee47fa8a6115c634225b4cd9b13f22e7481d8ecd13aa3e1c6218c9d187a2da457a8af91ea224347668c431a8630f25b4c97f16d22d0c3b58cbb196221525a1d06f0722340c68585531a7a336457a8af91ea235347ed8b429b13246c5f08aed15d617ac3f58df51b123b62619c2c103ce))) (q (q (ReplayFast.packedGroup 6 0x3c644fb8aa317623584733906b057e32b45f18bf91db127de66589f719163b8463f8d2d19823d245ce89f90aa634f466c8e3519ae33e461789d51cf93c664c98ee118fe34b42a98d3d163131fe63f8f1915462d625adcf8519f22d6a733cccb13263e5c4fb8c8b1dc22ec45518e6715462ec46b08ee11a7a154c696898f057e32b46d44e6796323c647338ccb15463b847998be9154635844c78991057d2fa66968553193a2f545fc8ed89ccf33046d48d2c9e332a8c5718d611772198c6568f19057e38645e6814f1cce2b7c5f488ef1cd53a5e53085ff1d2e3f125b5cf9b0ca62daa7f7ce6314b63fbc73249f793ee2ba45798adf17b62a7c6b08bb1199e3b5c2528ad71c320afc6c38e931d363b9c77549f79d9e2b7c5ed8a9f1ac22b8c5d888ef1c320afc6568bf915a12d8e28c8b629e773cec79b8d8f13ee2e7c0bc8a0e963f2b7c58f8d6115c604c46fc8ecf17da339c0988661099e328c6a08d2b1c362b546ed4ce799ce2b645698e1b0a4220446958fe89367322c6654f819f02342c2a94f81937234f466c49b9937226cc7c04a6d9eda29b265bcf6d196d3d067a08b6e9ac330c46b08dbf1f96275c7a4902d1f2e3b8479b8cd921223f9450f8adf174e26f44db8a6d19b234947c28b5b17422dfc6c78ba517722a8c5ea84a51dae3284331833b1a3a36946588c62a123424469e4a0f85662b727e5c99315fa335c7e58f491b7e3e5c5078d331ac230c48348d81173a37444c98cd71f963d246df8f97141e316c6c0906f163234f42a98f8b15d22fa456f8ee11a5a3f945518bb9026236aa6e8cf0513fa409c4ea821f1cf9360666589931ac2335c7e58f4915fa36fc7cb8a0f1a6641a47c58ae917d23b846458f8519822c646968fe5026226d46908bb915462b7c6d5c91b16b2198c65683f3057e36ac56a8a891b3d26d67688e29173e27dc8168ddf056626d45a78d80a0d333646928ecd1f0936fe6df906919ad3b8677083c91f2e37446df8a089ba3374457689be9ba3374469e85531a163b840e78b1d182e329c5718ca30a7a14844e08dd11a7a154c6858ee1039e2c741e48f971d9638e44078f9d0ce62fdc58b4ca79c3602e456f4bf797ee329a4e0cee11ba234f42a98d0b1a9240b414f8d9c9dc337447708f851a7a154c68589c115fa35e47858d33142a33744e089bf1e163e2c5f68aed14122b8c59d84cf0b6e3c7266ecd49112613c422b8f2b19ba29146e48bd1135e087c52780e11dea28344f589e9099a313c4ce89c29e1735e47858dd11a7a154c6858d791fc235244e08a391b1226fc5768a0915c619cc56f88ef187e32946b44f0b9f2e2a748164d799382335c6e88ee11f0a3d1450a8a391b12335c6e88ee11f0a3d147cb89bf15da28245718afd1a6223bc6b488111af20b1c61f4a159f2e270457e8f8b205a34c450a89bf17da2bb45048ae318221d64785841d1d6e26147428a931d52328c7578b3d1ad22974569873d1f5e2b124dfcf49203240b2504ccd71f963d2480c902c938327044d384c71412287c81649c1936e26f453689c1137e2a2c7128f3708a6363a545ca8b162e2b7c55189d71f222a2c58b8aa317c62b7c6568bf915a13e4615f8f911582198a7c8caa310de3e4456b8aba951728548164dd199b23cdc57e8d311326374466c8ed11c522a2c4da8e2515b62cbc4dd8be31ba233647688e29151626d47128f3715c6335c5518fcb19be2fb42928ecf14ce17fc6fc4adb88a63482597c9bb165e332c56d8c1f20aa061c66c8f3719ae3b841e489a9199626ec66c8c1f00a20f2456d8be31e6e335c7708c111b962a2c7688e290e16299c3b88a769b97372c6cd89ed1e8a30845e849a99cfa26a44728bb7043e27245d74bb799962edc6de8d491e8a366a597c2c71f2d2ebe6cd8baf1a91372e6818d491a2e115c6e54adb824226ea6e8c99313760f9c6908aa315be275c6e88663195a0afc5604dd1932626ec1f38d2115462ec45f28bf91db126ee7a49019205926d64da89bb1f013c263cb8c3493db342c625855313da2b7c5748bed13ae3c747848f070cc6133c1ea8d3d19b23b447148dd115b63a545978a8b19c23b541f38a8d17f23b6a76aced51dba336476b8aa10a4a299a76ec453151927b68168adf1d9e332c68585531a7a3b846cd83d519b23cdc7c58bab15c62c6c4f68f969b032a2c7124baf975e3602568ced915a23b727b6ce291eda0e4468189ee9edb27147b69087165e0032843c9b7210e362466b89c51eda37744d28e291da233647c29049154e3162843cddd134a38a47688cd91f0a34f42a990870e8a3b8469650879c523b444d28cd91f0a34f42a98bdd210e38a476889a519b23e146ee8aa718ed421e7708d2c934b27147b68ddd165e26946818391136e421c6c48e291da2335c8348def1a4a30bc7a45087934a340c1c889b719ae37747148ed1138a3db48348af3165e26148378d24934b38a44d28cd91da1269669e8d0b0aa527be68585531a7a33647684ddd9c52377476889ef07223e5c4db8cd71e8a087c47289a51a4927be7148ed119b234f42a98d031a15390677c8ef717122e1c07a8d33015a39044f78e5a9bbb38a46ee8f851a7a154c6858d0307223e5c69e85531a16340c1c88adf136e335c4e28f6d1dc234b45978e9b057e421c7a48a0f1f162ba45538f5d1fca407a6eeccd91da1) (ReplayFast.packedGroup 6 0x312c5f78cc89d730c0475c816118be0f9c62585eb143e26344fe8b99180a2b7465e89111fce274c7ad8f191f5638ac7888f631722321c6ab49c7938e0b045194e55942628bc72a49b7936e273472a8bab1cb52d7e5af8fe119e92a8e8118aa31436280c68589b3198230c46798be315421dc467f80891c8533ce6798c9d1631280e65b8d0b204626cc6608aa31862347468585531a7a336458c8a0313ee3be45c7899f16c639f40da8fd8993b342c2a98aa11f0e32745ea877119fe2b447644cff99fe31d46b68783002a382a551ca1b15463d2c0e08aa11d1e32b415f8c189e9733cc7d48a1b15423d2c65682bf18313d2e7478a1a9c17382c7a58e309547286c5518cf31f52342c2a98d3d2046286c58c8caf99b232dc6578bd519952a8e50d8aa31631347665b8d0b0aa634746708a411cf52a8e5f18cb71a16408c4d98cc10aa62a8c3f58c4b14ce34f466c4aa397c632dc68589b31982154c69e8cd91996299c6258aa31b5e14844c74aa39546263c15f8521195a39a42528ed6a05732dc6858553134641848154caf996e342c4d98cc119b2299c6258aa3131e0afc6568da896c7268c4fc8e231cfa368c1d98b631c49299e533823d0a4a268c7118e25199b368c73e4ccb9a1626cc660855314ce32746658ccd1cf92fbe5738bef17ca17ac31b8caea047408c68585531a062c645e98ce50bae312c5ee89a1154e2dac6708c9899cb33947704bd3996e3014685855318a632f46258bd3205a268653089a099cb408c6724e9b8bae312a672ccb71a06339465b8d031d36340c2f58b191b3e309c685855317be338464c4e9b98a6312a672caa518a633946254bdf97be3a6c7cd800702c2194c6e78ee317f22a145e34d9f97be40b2657c5ab195d40b66028d0b0aa632f48168ce1193140b67cd85710ca63b8a58ccd0b0aa634f458c4c5387ce114c7124ce597be3f4417685eb001a25945b38ce49a07408c65b8d0b0aa634f466c8a1b1a06309c6298c27153e32dc8168c4b1b5232b415f898e98a7314c5334d03996e342c2a98d031a7a336450d8a9f17722aac6cf8bdb153e32dc6798bb9155640b4625891b1dc236747648cf502da2b4440d866319fe35b45188a5b0f0629926cfca6714c2367c6258ee11b3a32e48388cf51722279c57485b71d6a3c1a544ca611772183c2378ad10cc60cec6568c7515123a026cfca6117b62a7c5b58cf30c1e11bc7708d9d1d9233d40b68ad1050a0cec6568c751d033a041f980151b3e3b7c5354d039436408c0e08cb71a16154c5ef8a9f16d633846818a9f209d340e625902d1a3a314e7478c531fa127be68189ee94cf3e045334ccb9996340c78b4cbd997a264a622cd0318893c367a08f0c9567340c5594d9b9a06366c6654f699ed2264a798cf411e6133d678c8cf498733e0461c4d0b9a06342a690cd211325312e6818c4a9c4b3d047c08e24993b32746654f0f9f023c3a58ccb19132538fe7a08f811c7d40b67c08f410a4a179c7124edf90063b7a50dcd031326342c2a98d3d1a412fc66b58ec6a09f1fac5dc8bdf155636a42f5891b0cc633fc6b68783001a29948278a5b15d22fc4573891b17c239a40b68a3097e3198c6d4816d0fd63d6c7648c471a8633ca59dcbf116752a263098a889403280450d8e4a9dc333cc7cc4f819a063e027a0cf411a07340c78cc39113263c64770902d1a5a154c69e89b51a4140b678c902d1b1e358c71a8e9519ae0afc56f8d5c9ac7264c6b18f19205a363c6908d17191635847c48cd71aba2b7c15f8cef19d631946c38e271da22aa47e882ed16b629645eb8a649da3264c8168f191c4e358c6c78f8919ae357456f82bf1b0e34847688b351f092b7e4c9902d15be3f940988ae3191635847a48f19179a387455388ef1e0a310a6b1c9931e3240b46c78d211fca04c45718c8b1ac23d244e38e271c6a3a6c73e8cd7057e30bc5e68aa71f0940b68168adf1fca04c45718c8b1ac23d245cf82b3136a34f42a98d0b1b3a377c6b18d49179a38744f988ef169e3b3c59b8bf50b6e3c1a6b1c8111ac6322c7a4902d05662e9c68b8fe502623ed46068bf91bc526d64c98cd919163d244da8b189da33b4471489b919163d2471a8a6719ae33e470a4d1793263c6468b8e2719163d248168ba7183e2e7c1598dfb1b3a3e5c4c98d1719163d2481682b31b3a0e1c6a48d0b0aa634f458c4f979f2e2c1457e8a051036352268bcd17205a322c7a48ba7183e3c646a18f371b1e2e7c1598ddf14863cec6aa4f379036264c78c8c8b1e9226d46908d3d0aa6342c6818d43183e3cdc6a48afd08ae25ac6998f2b10d624ac5d44d178e8a3e5a582cc8b1e92251c5824ba99752178c68b4c8b9996322c7708f4515da330469685eb163d2bb68168aed15be35845538ac51efe2b02562caa715c63b845628d2d0aa634f466c8bdf1ac2194c27685211dd62f3470c8e35161e29ca562c5eb163d3d167a282c71e8a2bb45718d6115be40b45628f3d15a6328c6b44f459dc23d1466c8d3d0aa634b42f58b1e9e8b3e5c71a8cd715fa3d145888d151c6a335c7a28afd1da238a44dc8aed043e23945268fd917ca2e2c5c38a6716363bec55485ff1a663e2c5278f83183e371a68ace7d1a2a409c6998a9d2059409e4c98f19204e389a588ce3519ae3d1457e89f9162239f410f8e4093ef10841d98e7c9e33)) (q (ReplayFast.packedGroup 5 0x3472690cd0b0aa634f4690502fa05e29d2648c02102d63242817d02f1631336681189f9173a342c2a989d51a7a336473e8c2f193940be81189f9173a40bc8118ecd004232447cc502f93aa28ba656c75915c6198c65682bf205e41ac70f8acd1cd138568118d0b0aa6385469e8cd8945f408c5178a131f3230bc71f4a75963229d450d8d9b20462aac54f8bdb2032312c5ac902b0c1e3d745688a891f36198a7aecf5d1d9140ae5ac8bdb196e342c2a9902b1aba34744fd88631f4634f466c8e7d1b4637a428c8e249bd337a47af4b59953e408c80c8c4b16b232b415f898e9abb249c7ae8bf0992332446ae4a7594ea2c62664cf5d1f3129d668589b31436330453a8cc913ca3d746b54a7593ca2aac5ed8a9f177229d44b7816117e61dc470589e314c22eea5f9ccb71a3a2fcc0128d0b0aa634f466c89e5153e34748158ae7124e2af476388631f4636a473e86630d3a2adc5fb4bf397e6312a53acaab20463e6c53a8ae51cd628ec5b68d431ca92fde5fb8cf493cb32dc4f28c4b17e634745ed8a9f1fa21dc4006896518d2336c5b38e0a97e714942f38e2493cb13e44f24a8982da2a22572cae517e63fba55ecabd1a61408e68585532046281c5518e7f1862332c7b48d3d19b23b845cc89fd1dea27544f08e7d1c6a272c4e489cd143e2e644fe8ef513c23e1c61a909712222b7450c8e4f1cae3e046ff4e57935a395a50fca1f212e3c347988ebd136e2e342828a19169e3bb456e4b8d936e27242828b8c9dc33b846858553199639fc6188aa3173227f469e8cd913aa3da473e821f16da41cc7cc4ccba046366a73fcb19196e342c2a98d3d19b22a8c81189b3198227f45cc8e7f199633347248c271d360bb45a64e49969e39247124ccd9cfe3b82665caa3196e408c6658bd7199939fe65b8d0b0aa634f466c9023136633045518a071cfe2f9475c8ccc9cff32dc6858aa3204626cc66089fd173239fc65b8d0b0aa634f466c8aa3204626cc6608a0717ca271c62982ed0bd630445f28b9917de332423789a7184e40ec7848c5f16be39524d3cc1113fa27844d38b991f6e2b74698898b0afa274c07a891114022882629cc53189539fe7128b4f03ce2fe42298d1d17ca312c5f7846f1992312c6138e7f0c6a374c7848bfd16be395275cceb905da394c4c44eb998a6312a4c4cbe513fa2e646858553169e3674712898919ea425c75c8da0999b32dc68e89c703ce38924e3cd1d138e3332729cc2705da2d324e9c9d316da3e645098e531e1e3a845c88a3d1b9e311c83384ce9c930f9c6258d9d1c9233d45d58d4513cd28864f089a72076395456e8a211222392a62fc3e717fa) (q (ReplayFast.packedGroup 4 0x3c0450d8be10fe626f44fc8f8d0cc226046228a6d1346108484d810b1c46312c77b90311de62e245c38b9d12c206d427c8c311676380a4e2c9c51a1634dc73e4a6d94e240844c08c45047a268c7118a6d14ce342c69b4c4594de311461c85531f6238a2780d02317663c02810d0231f1a398c810896f1766298c77f8e95154a2fe44ee4e959d2a27bc7144e9594e229bc4c08e951e6a38941608e949c4b079c7124e95a04629bc5388e631d2a38c43318a1b20422f6c54f89e317ce2fe45685021a0462acc8104be7a0462f9c5318a9f177638da4e2c9c5204529be537902297cf2f9c8114a7194e2408e58c902314ea34744fe8b9f196e377c7128b4f05663b3451789d500423952517ca2f1a39377e58c8a751a3a27f48118b9f1bbe3e645178c9113a9347653a8cb71a1634744d98cc114aa389463d8a7520462f7417689a11642332400a82b31b3a2d9c6d08cf498f7114c6254a5594ea29541f38c4a94ab29d48118ddf199229542008aa518f63f4454d8b569a3b347453a8cb703ce0b047124a558d761e7c52a4a75a04629d48178d211772302c5508cd9186210ac6488bf11f523b245718cad20323a5c6258bc10c1e2b4266ccc0b1a4229d466c8b18981734848118a751816342c2a98e15186232447d48b191a7a32ba70aca751c2a) (ReplayFast.packedGroup 2 0x1632271450d8c4517f22c82622cc4514e1286e50d909b20412c865908e6312dd29c653889809cc7398c8114a1b94362e648104a1ba046398c4b78a1b1f1a298c5d98a6f15421dc44ee8efe94df408c5378a7120423a9c58c89c51736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040000002000040040050200004000000440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040000002000040040050200004000000440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  exact peel_all [9,34,58,66,77,102,106,134,153,160,162,174,186,205,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b67,b76,b80,b81,b87,b93,b102,b117,b120]) rfl
