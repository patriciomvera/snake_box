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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56154801)) (leaf 58384717)) (.fork (leaf 4489697) (leaf 4276579))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 47380054034)) (leaf 1163737994057491022557568221270)) (.fork (leaf 53332287348809) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4571571)) (leaf 87421443301511)) (.fork (leaf 53330676293663) (leaf 58384765))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 140204577906811)) (leaf 476799378221)) (.fork (leaf 68727329169461) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 103915728511021)) (leaf 4587989)) (.fork (leaf 647) (leaf 4522487))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 56515293)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4358501) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4473303)) (leaf 473443525411)) (.fork (leaf 464449839883) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 57056031) (leaf 53002939)) (.fork (leaf 4407759) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1084509830141125496230477217846)) (leaf 57088803)) (.fork (leaf 469013799703) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 110512261243017)) (leaf 4440493)) (.fork (leaf 56908557) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 1049843277800703140339202981928)) (leaf 1188499817268446144018875940960)) (.fork (leaf 127007083520135) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 48185458718)) (.fork (leaf 24740152582149) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 461630923525)) (leaf 45631544647683)) (.fork (leaf 137997233119323) (leaf 57826173))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 33538661785629)) (leaf 41877512257)) (.fork (leaf 871577492225609516479488393248) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 66524279119897)) (leaf 95115071070253)) (.fork (leaf 68727597867061) (leaf 440556167885))) (.fork (.fork (leaf 140202833862871) (leaf 57731139051561)) (.fork (leaf 4407731) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4489645)) (leaf 98416693764227)) (.fork (leaf 4473317) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 58384705)) (leaf 871577492225609516479488393296)) (.fork (leaf 53959077) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 56875785)) (leaf 122608365592731)) (.fork (leaf 45636067449) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4424185) (leaf 136905641074869)) (.fork (leaf 1104319288879598739917588643902) (leaf 70926620958809))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 767577834835439091427274276902)) (leaf 4530727)) (.fork (leaf 4440475) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4555255)) (leaf 58384669)) (.fork (leaf 91818818592899) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 46173003905)) (leaf 990414901474535384244131266576)) (.fork (leaf 1158785629363652716749034520660) (leaf 141304358985967))) (.fork (.fork (leaf 35738356211743) (leaf 460288582399)) (.fork (leaf 136905372803303) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 107212249784323)) (leaf 87420906365063)) (.fork (leaf 70927023349823) (leaf 4571545))) (.fork (.fork (.fork (leaf 4227393) (leaf 4276569)) (leaf 53582199)) (.fork (leaf 4424105) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4440501)) (leaf 136905372803301)) (.fork (leaf 22541129293829) (leaf 53188935))) (.fork (.fork (leaf 134702591025205) (leaf 4571563)) (.fork (leaf 141304358772929) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136904835915945)) (leaf 58384685)) (.fork (leaf 70926889607261) (leaf 4243813))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 56924943)) (leaf 141304224751809)) (.fork (leaf 807196751205662006868798095366) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4588033)) (leaf 599)) (.fork (leaf 4260169) (leaf 99513654517813))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 40133315338245)) (.fork (leaf 464718308107) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 443375084243)) (leaf 4440531)) (.fork (leaf 1252872095844639916863203786938) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4538837) (leaf 737863646672391243276268879882)) (leaf 119309428007063)) (.fork (leaf 132506789388457) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 34636696870927)) (leaf 110512261111943)) (.fork (leaf 35737416622125) (leaf 470624609051))) (.fork (.fork (leaf 48453926946) (leaf 55827081)) (.fork (leaf 1129071441495703231432567619656) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4555237)) (leaf 43432789811215)) (.fork (leaf 4473267) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4588005) (leaf 1188490447982663666200514658400)) (leaf 792339655980340863884071403552)) (.fork (leaf 57729259741193) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1010224360840251973481320742936)) (leaf 4571547)) (.fork (leaf 123709085556881) (leaf 54319569))) (.fork (.fork (leaf 18143082831881) (leaf 26941189365777)) (.fork (leaf 4301323) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 97318390276241)) (leaf 56171187)) (.fork (leaf 4210971) (leaf 470356140827))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4292941)) (leaf 135805190037671)) (.fork (leaf 46734143692805) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 138005018534011)) (leaf 127005875314855)) (.fork (leaf 641) (leaf 4555189))) (.fork (.fork (leaf 55531042021381) (leaf 4276563)) (.fork (leaf 139103053652125) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 58219437)) (leaf 4260161)) (.fork (leaf 58384725) (leaf 4587993))) (.fork (.fork (.fork (leaf 54352341) (leaf 4227381)) (leaf 435857973953)) (.fork (leaf 1059748007188411278803332268172) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 138005287166179)) (leaf 4571537)) (.fork (leaf 141303956250817) (leaf 139104933028021))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 140202699579551)) (.fork (leaf 4497955) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 66528037642341)) (leaf 965653078595662189055595044870)) (.fork (leaf 623) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 70927023824991)) (leaf 53331750412365)) (.fork (leaf 583) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 55040553)) (leaf 123709622509769)) (.fork (leaf 136905775308983) (leaf 4456929))) (.fork (.fork (leaf 4571561) (leaf 1168690358751333830316596461656)) (.fork (leaf 72019286728707) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 469148033815)) (leaf 4325661)) (.fork (leaf 48051224604) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 57285435) (leaf 136904835899561)) (leaf 4268551)) (.fork (leaf 1163737994057491022556762914902) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4555261)) (leaf 1049843277800734667185996464168)) (.fork (leaf 118208171548823) (leaf 55810695))) (.fork (.fork (leaf 53017886822) (leaf 475322802985)) (.fork (leaf 4506061) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 447939044063)) (leaf 136905775440087)) (.fork (leaf 4391295) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 51129505521691)) (leaf 106114751766697)) (.fork (leaf 841863304062539150880236142612) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 35736342732825)) (leaf 111610833232003)) (.fork (leaf 136904298930329) (leaf 141304224751857))) (.fork (.fork (leaf 109411004637315) (leaf 452771472107)) (.fork (leaf 44533509398537) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 141304358772959)) (leaf 4358525)) (.fork (leaf 1079557465668652625655670014100) (leaf 451160662759))) (.fork (.fork (.fork (leaf 43756789853) (leaf 55531042086981)) (leaf 56351433)) (.fork (leaf 635) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 140203907735783)) (leaf 112707257376845)) (.fork (leaf 132505178595533) (leaf 133606166782051))) (.fork (.fork (leaf 56548065) (leaf 18144022454295)) (.fork (leaf 132505178546321) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 45099130993)) (leaf 4489643)) (.fork (leaf 732911281978543932467369525284) (leaf 4358465))) (.fork (.fork (.fork (leaf 4506029) (leaf 125909316690019)) (leaf 85218258313243)) (.fork (leaf 747768376060085868192602570766) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 141303956119769)) (leaf 629)) (.fork (leaf 57105189) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4538779) (leaf 4555257)) (leaf 891386950410734484999266435112)) (.fork (leaf 123709622493385) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4292989)) (leaf 127008023060679)) (.fork (leaf 136905641205941) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 140200551833759)) (leaf 463241732871)) (.fork (leaf 4473315) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 86322064891931)) (leaf 99513654485013)) (.fork (leaf 4325697) (leaf 5014111))) (.fork (.fork (leaf 70926889525313) (leaf 66526963769417)) (.fork (leaf 99517413531813) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 140202833862863)) (leaf 70926620958785)) (.fork (leaf 141304224751841) (leaf 4243789))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 112713163448397)) (leaf 4473301)) (.fork (leaf 4227429) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 72018481422339)) (leaf 114912858317001)) (.fork (leaf 53823291506) (leaf 55417431))) (.fork (.fork (leaf 4391269) (leaf 55024167)) (.fork (leaf 615) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 445120127705)) (leaf 133605897429091)) (.fork (leaf 1247920940039705221736103870584) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4456857) (leaf 103916265447477)) (leaf 1178595087991454503742496538716)) (.fork (leaf 35738356211759) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4440525)) (leaf 4596271)) (.fork (leaf 4407711) (leaf 66528440148023))) (.fork (.fork (leaf 4424177) (leaf 43085619283)) (.fork (leaf 569) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4522453)) (leaf 53332690001951)) (.fork (leaf 42334217707533) (leaf 4440517))) (.fork (.fork (.fork (leaf 42817151055) (leaf 34637770743847)) (leaf 69823350956087)) (.fork (leaf 473577759523) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 46734412161093)) (leaf 141304224555201)) (.fork (leaf 443643552467) (leaf 4342033))) (.fork (.fork (leaf 58384741) (leaf 68725718491165)) (.fork (leaf 4424161) (leaf 4260145))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 130306155323469)) (leaf 53332555767885)) (.fork (leaf 99515801968661) (leaf 44025258081))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 70926889590881)) (leaf 4407803)) (.fork (leaf 4432411) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 58039191)) (leaf 4391251)) (.fork (leaf 52212482138) (leaf 54628696190))) (.fork (.fork (leaf 4440533) (leaf 681)) (.fork (leaf 645) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4211019)) (leaf 70926621139049)) (.fork (leaf 58203051) (leaf 4227345))) (.fork (.fork (.fork (leaf 54696447) (leaf 99517815234611)) (leaf 4456945)) (.fork (leaf 130) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 121510330736797)) (leaf 101717107974313)) (.fork (leaf 53332555767837) (leaf 4334095))) (.fork (.fork (leaf 4325685) (leaf 125907840344261)) (.fork (leaf 68726792233005) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4571575)) (leaf 4522491)) (.fork (leaf 50601672770) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4276581)) (leaf 4243739)) (.fork (leaf 100615985488007) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4465183)) (leaf 91819355463811)) (.fork (leaf 1188499817268455153417153937504) (leaf 140203907735759))) (.fork (.fork (leaf 130307497500845) (leaf 99513654485043)) (.fork (leaf 54876693) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1143928535577249675704961974350)) (leaf 124808194449539)) (.fork (leaf 4243837) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 137997098901595)) (leaf 26939175854089)) (.fork (leaf 655) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 112706183602251)) (leaf 67627683438675)) (.fork (leaf 57729796874249) (leaf 136904298930389))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 43488321625)) (.fork (leaf 56531679) (leaf 141303419314385))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 42334217674757)) (leaf 35737953542169)) (.fork (leaf 575) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 123709085573321)) (leaf 54680061)) (.fork (leaf 4276533) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 106115557138605)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384693) (leaf 125906229502117))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 57730333745161)) (.fork (leaf 127008023044231) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4374835)) (leaf 45501833335)) (.fork (leaf 461496689413) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4489631)) (leaf 1084509830362490931463398277174)) (.fork (leaf 935920755438411884356153589818) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 125908377215173)) (leaf 66526426882133)) (.fork (leaf 4588017) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4538769) (leaf 58384727)) (.fork (leaf 114912724033613) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 140204578889967)) (leaf 448073278175)) (.fork (leaf 4276565) (leaf 466194883345))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 109410601984131)) (leaf 122606218076311)) (.fork (leaf 69827243729007) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 22541666164741)) (leaf 4260105)) (.fork (leaf 76425118900227) (leaf 51132995575837))) (.fork (.fork (leaf 123709622493337) (leaf 69827109511255)) (.fork (leaf 4587977) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 127008828350631)) (leaf 121509793849421)) (.fork (leaf 53330676293661) (leaf 42414448713))) (.fork (.fork (.fork (leaf 470893077275) (leaf 118207768879239)) (leaf 473980461859)) (.fork (leaf 83022322917507) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4325715)) (leaf 4473241)) (.fork (leaf 4235779) (leaf 58384657))) (.fork (.fork (leaf 139105067229307) (leaf 56859399)) (.fork (leaf 940910596906454227163330347068) (leaf 2698708711537573147103288501221146424141955106))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4292891)) (leaf 4292939)) (.fork (leaf 990414902064898750246514917392) (leaf 4260175))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 871577492225609516479219892256)) (leaf 55433817)) (.fork (leaf 101715094462601) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 119311441272983)) (leaf 1054795642494563965795006758954)) (.fork (leaf 437334549187) (leaf 43354087511))) (.fork (.fork (leaf 55614063) (leaf 4522493)) (.fork (leaf 57645927) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 123709085556937)) (leaf 4555181)) (.fork (leaf 457201197817) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 132507057823917)) (leaf 136903762026697)) (.fork (leaf 4243835) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 57219891)) (leaf 926053502972486242928262037558)) (.fork (leaf 4374813) (leaf 4587991))) (.fork (.fork (leaf 4407791) (leaf 5021748)) (.fork (leaf 5014110) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 30239724216359)) (leaf 51944013910)) (.fork (leaf 139103322218653) (leaf 4522489))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4456849)) (leaf 54335955)) (.fork (leaf 123710025162959) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 29139004465157)) (leaf 53332287332425)) (.fork (leaf 58399683) (leaf 132506252353681))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 56711925)) (.fork (leaf 48934106603603) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 44531361898505)) (leaf 98)) (.fork (leaf 54663675) (leaf 47245819920))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4374849)) (leaf 70926889394241)) (.fork (leaf 140204578824383) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 577)) (leaf 454248047345)) (.fork (leaf 4571549) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4440523) (leaf 841863304062557166928214392852)) (leaf 141304358985919)) (.fork (leaf 1228113899115955198964373258352) (leaf 4260151))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4440571)) (leaf 69827243532351)) (.fork (leaf 55528894341157) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4325757) (leaf 4260113)) (leaf 139104127393965)) (.fork (leaf 55530505150469) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 950815326183454880137059500096)) (leaf 653673446877058986333161201670)) (.fork (leaf 4522431) (leaf 56335047))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 467805692693)) (.fork (leaf 53331750395977) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 66524279136309)) (leaf 66526426865737)) (.fork (leaf 851768033450251791294590943256) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 437468783299)) (leaf 34637770743823)) (.fork (leaf 4424129) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 58384737)) (leaf 445254361817)) (.fork (leaf 66527500738601) (leaf 4440549))) (.fork (.fork (leaf 4571585) (leaf 990414902064898750246649135120)) (.fork (leaf 4522421) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 673482905652448238364382052364)) (leaf 4407743)) (.fork (leaf 4243795) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4325659) (leaf 473711993635)) (leaf 767577834835439091427274276886)) (.fork (leaf 665) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 53762445)) (leaf 4325755)) (.fork (leaf 1228113899115946189564484649072) (leaf 29140078338053))) (.fork (.fork (leaf 53565813) (leaf 55777923)) (.fork (leaf 68725718556749) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(endC h 47 true (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1257824460501553204927940493436)) (leaf 134702322458677)) (.fork (leaf 453979579121) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 141304224768237)) (leaf 671)) (.fork (leaf 4211023) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1109271653573455062323789299776)) (leaf 469282267927)) (.fork (leaf 113809185431687) (leaf 463107498759))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4522419)) (.fork (leaf 792339658304644129070137081888) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 92919001325703)) (leaf 106114751766673)) (.fork (leaf 464852542219) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 7129)) (leaf 97318390243373)) (.fork (leaf 57039645) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 443777786579)) (leaf 55056939)) (.fork (leaf 70927023825015) (leaf 122609976631495))) (.fork (.fork (leaf 44535523156041) (leaf 4342113)) (.fork (leaf 457066963705) (leaf 133605898084451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4243741)) (leaf 443509318355)) (.fork (leaf 444985893593) (leaf 56498907))) (.fork (.fork (.fork (leaf 4563499) (leaf 141303419248833)) (leaf 4260129)) (.fork (leaf 58384761) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 5021876)) (leaf 55958169)) (.fork (leaf 132503030833297) (leaf 53328528777233))) (.fork (.fork (leaf 40132468775) (leaf 742796666782183246296282071052)) (.fork (leaf 35737416605737) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 457335431929)) (leaf 130304007577645)) (.fork (leaf 117111747322053) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4489665)) (leaf 35737416605713)) (.fork (leaf 131407143526567) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 99509896421429)) (leaf 123709890928845)) (.fork (leaf 4538777) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 68725987057741)) (.fork (leaf 46732801122309) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 727958917284696616160911966214)) (leaf 70926889607285)) (.fork (leaf 4292909) (leaf 58384695))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 132506252353737)) (leaf 56138415)) (.fork (leaf 136901614297269) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4407755)) (leaf 53330676293649)) (.fork (leaf 4407767) (leaf 4276531))) (.fork (.fork (leaf 55530505183301) (leaf 4555191)) (.fork (leaf 132507057627309) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 454113813233)) (leaf 639)) (.fork (leaf 68725718556701) (leaf 4227433))) (.fork (.fork (.fork (leaf 55450203) (leaf 54499815)) (leaf 4522465)) (.fork (leaf 101716973494325) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 26940249612297)) (leaf 56892171)) (.fork (leaf 137997098901619) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 136901614280873) (leaf 698225385127853240133640929290)) (.fork (leaf 141304358985975) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 67626072694811)) (leaf 4260193)) (.fork (leaf 1010214688548219814063071363096) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 56679153) (leaf 1228113899115955198962762645616)) (leaf 455590388467)) (.fork (leaf 55073325) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 97318389293101)) (leaf 58383297)) (.fork (leaf 128106594902153) (leaf 41743278143))) (.fork (.fork (leaf 4506083) (leaf 1247920940039705221737177612408)) (.fork (leaf 35736342732817) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53332287348821)) (leaf 4588001)) (.fork (leaf 44) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 138003542139035)) (leaf 121510062301261)) (.fork (leaf 4424149) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 57629541)) (leaf 452368769771)) (.fork (leaf 123709622509721) (leaf 4440499))) (.fork (.fork (leaf 4325683) (leaf 53746059)) (.fork (leaf 52229017165851) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 53286355050)) (leaf 35736342749201)) (.fork (leaf 92918464454791) (leaf 105015642742935))) (.fork (.fork (.fork (leaf 4506097) (leaf 135805726941411)) (leaf 140204444672231)) (.fork (leaf 101716972740661) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 137996964618331)) (leaf 4342043)) (.fork (leaf 58022805) (leaf 4260217))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4489627)) (.fork (leaf 4227373) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 141304224686305)) (leaf 136904835801289)) (.fork (leaf 127008828317795) (leaf 442032743119))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 106115288703129)) (leaf 4506085)) (.fork (leaf 136905372803273) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4260167)) (leaf 250)) (.fork (leaf 631) (leaf 4473271))) (.fork (.fork (leaf 135805190037703) (leaf 66528440164439)) (.fork (leaf 138005018599603) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4227369)) (leaf 58006419)) (.fork (leaf 132506789404841) (leaf 54483429))) (.fork (.fork (.fork (leaf 58384681) (leaf 1129071441495734758279226654792)) (leaf 67626341195803)) (.fork (leaf 140204713140347) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 112707257475149)) (leaf 53942691)) (.fork (leaf 4432411) (leaf 26941055115281))) (.fork (.fork (leaf 112706183635021) (leaf 69825498701855)) (.fork (leaf 139100905971885) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 85221748859011)) (leaf 121510330736837)) (.fork (leaf 53332689936415) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4407775) (leaf 4407779)) (leaf 106115691372703)) (.fork (leaf 35737953558581) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 464584073995)) (leaf 4456943)) (.fork (leaf 931005867408065628105368862776) (leaf 54893079))) (.fork (.fork (leaf 4374801) (leaf 4473289)) (.fork (leaf 137997233119347) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 35738356146207)) (leaf 140204578857083)) (.fork (leaf 4276601) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 4424189) (leaf 54843921)) (leaf 132506789159081)) (.fork (leaf 70927023611969) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4563499)) (leaf 4210999)) (.fork (leaf 141304358969569) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4473257)) (leaf 136904835915977)) (.fork (leaf 51129237069845) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 114912724066501)) (leaf 62129454227497)) (.fork (leaf 57662313) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1105924)) (leaf 125909315919971)) (.fork (leaf 4506001) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 68726792429613)) (leaf 4596271)) (.fork (leaf 448207512287) (leaf 113810124955783))) (.fork (.fork (leaf 136905372803241) (leaf 141304358969537)) (.fork (leaf 58186665) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4489713)) (leaf 119307280490633)) (.fork (leaf 4227457) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4292893) (leaf 66528305913909)) (leaf 69827243728959)) (.fork (leaf 48856629288) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4342101)) (leaf 931005867666333555936184696888)) (.fork (leaf 4473319) (leaf 24740957921293))) (.fork (.fork (leaf 49796268086) (leaf 4309291)) (.fork (leaf 767577834835439090877182820374) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53331750395921)) (leaf 46843117578)) (.fork (leaf 1049843277800734667185862017064) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 56367819) (leaf 585)) (leaf 110510650499207)) (.fork (leaf 473846227747) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 69827109511223)) (leaf 4555235)) (.fork (leaf 4227417) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 67626206978075) (leaf 66524279119913)) (.fork (leaf 99509627953173) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 127007486189767)) (leaf 139103322218701)) (.fork (leaf 4571573) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1158785629363652716749034913876)) (leaf 4391287)) (.fork (leaf 99517816021045) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 990414902064898750246649167888)) (leaf 752720740753933180650568089616)) (.fork (leaf 1143928535577249675705230868558) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 122) (leaf 38655893521)) (.fork (leaf 54532587) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 67627817787491)) (leaf 136904298930377)) (.fork (leaf 64328477483107) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 85218258296859)) (leaf 4309293)) (.fork (leaf 747768374289135386171611070478) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4268551)) (leaf 4456953)) (.fork (leaf 128108608643271) (leaf 132506789404873))) (.fork (.fork (leaf 69827243728991) (leaf 4210983)) (.fork (leaf 29140078370853) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4538849)) (leaf 53331750412361)) (.fork (leaf 4334095) (leaf 133))) (.fork (.fork (.fork (leaf 4260137) (leaf 119311441666201)) (leaf 470758843163)) (.fork (leaf 4555177) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4505991)) (leaf 653)) (.fork (leaf 4522497) (leaf 57252663))) (.fork (.fork (leaf 138003407790235) (leaf 117110136316053)) (.fork (leaf 1010224360840251973481320841240) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 649)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99516339658901) (leaf 4424081))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 49259331630)) (leaf 812149115899509319876720771140)) (.fork (leaf 455456154355) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4506057)) (leaf 112713566560333)) (.fork (leaf 57727649128457) (leaf 4407707))) (.fork (.fork (leaf 120407060602907) (leaf 136903761928345)) (.fork (leaf 4210987) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 57990033)) (leaf 134705812644067)) (.fork (leaf 51407077454) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 455724622579) (leaf 836910939368709853920291733522)) (leaf 136901614280857)) (.fork (leaf 112711552868493) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4522395)) (leaf 822024830477183337389646970892)) (.fork (leaf 56187573) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 450892194535) (leaf 85221614641283)) (.fork (leaf 4309265) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 625)) (leaf 140202833862815)) (.fork (leaf 4530727) (leaf 55990941))) (.fork (.fork (.fork (leaf 42145980485) (leaf 931005867666333557036501762104)) (leaf 4301323)) (.fork (leaf 138003407855771) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4366867)) (leaf 42336097181701)) (.fork (leaf 4588027) (leaf 476665144109))) (.fork (.fork (leaf 44964896879) (leaf 1010224360840251973481186525208)) (.fork (leaf 54494462076) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 119311307448473)) (leaf 69823350956063)) (.fork (leaf 124802288099427) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 57432909)) (leaf 123710025162911)) (.fork (leaf 4497955) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 117110136348821)) (leaf 85214231765019)) (.fork (leaf 57613155) (leaf 84122371432583))) (.fork (.fork (leaf 55220799) (leaf 172)) (.fork (leaf 39033266823171) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 70927023808609)) (leaf 114912724066449)) (.fork (leaf 140204578660475) (leaf 4456897))) (.fork (.fork (.fork (leaf 476933612333) (leaf 112705378295877)) (leaf 57269049)) (.fork (leaf 52883652708) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 53332555702301)) (leaf 103915996749877)) (.fork (leaf 18143888236565) (leaf 38521659407))) (.fork (.fork (leaf 107211712913411) (leaf 138005152948451)) (.fork (leaf 1015176725534081272640691126410) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 55630449)) (leaf 4522397)) (.fork (leaf 105014032031895) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 633)) (leaf 74225826193411)) (.fork (leaf 1223161534422098876556561989742) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1247920940039705221737177874552)) (leaf 461765157637)) (.fork (leaf 4489725) (leaf 4243757))) (.fork (.fork (leaf 95111044505613) (leaf 1109271653573446052925511303232)) (.fork (leaf 55401045) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4424089)) (leaf 120407194820635)) (.fork (leaf 4292907) (leaf 4440565))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 657)) (leaf 24740957888517)) (.fork (leaf 101716973658265) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 643)) (leaf 841863303177095435342177665044)) (.fork (leaf 121509793800269) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 31339772813353) (leaf 4235779)) (.fork (leaf 40134925950981) (leaf 4407723))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 58384671)) (leaf 4440573)) (.fork (leaf 4522423) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4489723) (leaf 87421711769627)) (leaf 4227357)) (.fork (leaf 4555201) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 141304358904033)) (leaf 134705544077493)) (.fork (leaf 4456905) (leaf 120406925860891))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 139103053717709)) (.fork (leaf 54303183) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 139104664461493)) (leaf 131407277777123)) (.fork (leaf 4456839) (leaf 4456873))) (.fork (.fork (.fork (leaf 53926305) (leaf 95115071037483)) (leaf 4506063)) (.fork (leaf 121509793341517) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4309347)) (leaf 4210991)) (.fork (leaf 11545476112387) (leaf 4211027))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4555199)) (.fork (leaf 1247920940039705215139034103928) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e6e13c8b0897332c2438b8b0a972f2c242098b0a972b2c240718b0a97272c242778b0a97232c240d88b0a971f2c241a58b0a971b2c2400a8b0a97172c244b28b0a97132c243318b0a970f2c2418b8b0a970b2c2436685ae97072c241e285ae970322bc5844b7f8b6e2c225bec27716112dee3428b0a96f30e045854b7780962c2a5bac92716152dce3118b0a96e30b845854b6f961600c413549e993d22c2a5b6cb0b0cae09aa5b5c8e116152da62f38b0a96cf1d2c5854b65889a2c2a5b1c11716152d864118b0a96bf077c5854b5d86f62c2a5adcb090cce2c2a5accb0906362c2a5abc7c716152d5658584c516112d4e58586f116112d4658483e716152d3e58580b916112d3658588f316112d2e58585f516112d26585893516112d1e585824304d52d1658586e304d5272e4e58b0a96872c2c12a8b0896830fcc5854b3f81862c2a59ec8fd16152cee3b08b0a9673237c2f280ce966f178c259850b0d8608b440081470f6e20bc59ac3d300e52cce3a182749663004c596c32f09392bfe57f8afb12a600d428e829b054a08d40b7864316052cbe40d85fd09962c9c5548aa7154614dc1ee8b2f15f6254c57f8aa9154e08d40b78b250c860b5458183f1054a0c8428e8421048e04745964b2f853600d41b38247054a04744f98b1586de2c540ec4b2d89260762593c7f9154e2c9a595c22103b12ca63fc8b2790b20762592cafb12a6284c507823502de190c5804b238ade14dc1ee89f3006a0d9c12382a5023a2a9424981d89643220c2cb825c963f2bec4a9823502de190c5834b1d8bd62c6e0f18b1b163a262c4a34b1d946228cc23389010b820b743584b1b931a251a58cc9cd12112c5e14d836707b92c56249872296271fe42b788590e462c32588c5a113560962587c1590842170c2498b0d86de2a7c0ec4b0991662c22585c5bd16131b141de4b0795b22b74582c3cf14161b52581ca0d14222c061e78ad70da92bfe46a8afd90d22bee4a982fc95f3192426d4af78606136a57ac7ad09b52bce0b884da95e321b426d4aef8b06136a576c6d109b52bae1e584da95d300e426d4ae79226136a572c60f09b52b8e10484da95c3136c454819695bf136c137819695bb136c203819695b7136c3f1819695b3136c0ce819695af136c19d819695ab136c1ed870295a7136c057870295a3136c4748702959f136c2f78702959b150c2d74acb83ea16ba564c38b0b5d2b1e02d85ae958b24f42d74ac3903a1c0a560c5290e052afe0ed8702957b0dcc3814abb807e1c0a55cc91b0e052ade30b8702956b0b5c3814ab38ef61c0a558c47f0e052abe3888702955b103c3814aab8cea1c0a554c7030fa6100a553c70304b6100a552c7030df2100a551c703120a100a550c7030c0e100a54fc7030ed2100a54ec4db036e035254dc4db069e035254cc4db0032035254bc4db12d6035254ac7030e1a0cd2549c703081a0cd2548c70301ba0cd2547c7030fce0cd2546c8cd0b5d2a2e15985ae95131d5c2d74a8788a616ba542c11f0b5d2a0e41485ae950314e42d74a7f86d216ba53ec5af006e09aa53dc5af0c1a09aa53cc5af0ee609aa53bc5af08e609aa53ac5af027a09aa539c5af108209aa538c5af0aa609aa537c49101a929b62b680d494d7087c06a4a6987de0352533c0d508be1f72532c0d503ee1f72531c0d500ba1f72530c0d5127e1f7252fc0d50e260cd252ec0d508220cd252dc6590b5d296618785ae94af1ef42d74a55866a12e406a4a53866a05f406a4a51866a21ec06a4a4f866a163c06a4a4d81d60cd2525c7f30669292627a8334948f06e419a4a4586a20cd2521c01b066929064b68334947f19ac19a4a3d863a0cd251dc7c9066928e619a8831000128de19a81ef000128d619a8057000128ce19a862f000128c619a82ed000128be2218196945b149c0cb4a2b83ae065a514c36d032d289e48c8196944b184c0cb4a2385a6065a510c271032d287e3858196943b102c0cb4a1b832e260426d4a19832e19ec26d4a17865a065a50ac1971136136a509c19704c2136a508c19707f6136a507c197121a136a506c1970596136a505c1970ede136a504c1970f12100a503c197091a100a502c19702ae100a501c19710ae100a500c3b504d527fe044826a93fb231c13549fb84ae100a4fcc40308ca1c0a4fbc4030a8e1c0a4fac1fd080527ce201822f0e0527c60cb81210fb927be0cb882b0fb927b60cb853b0fb927ae0cb81e70fb927a64b0826a93cf057c13549e58ae609aa4f1c6bb04d527861d9826a93bf172413549dd851209aa4edc72704d5276613588ab0b5d275e2d9826a93ab09ac38485ae93a709ac27085ae93a309ac0cf85ae939f09ac4bf85ae939b09ac06585ae93970f5c13549c991121f724e3c3eb0fb9271605d87dc938717e43ee49c1870e1f724dfc9390fb926f617787dc93771f7435f80d493731f7404380d4936f1f7446280d4936b172c3ee49b38fba03cc06a49b18fba141406a49af8fba255c06a49ad8fba1ec406a49ab8fba12bc06a49a98fba118400049a78fba04b400049a5829a09aa4d1c84d04d526862af826a933f0854135499d8d4e09aa4cdc3a104d5266600080770fb9265e1d78000932b1914000499385fe00024c8c7ab0001263e000851f0669263600083990669262e000806f0669262600088a50669) (ReplayFast.packedGroup 6 0x196a68ac1471a2701cc24f823d0852193a652cae1194a0a92688c66d0bf9343e24f84289a1b2e145e087b5191d342e05187b710022a6c56d8adf079e1b5440d8bff0b0210ec33083dd0a6e2c4c26585fd071a218465b814703aa23d40b28b7f1496023265fc64f197d317662e8b1c9a13093c47b4d0395362b6c56f8d03079e1b5440d8b131a0f2ffc29b8d058b020f7421d86609a03028c3db88010d86250447d83210cda0fc401e838d0af2218421481470c9e08f46804d0381461edc40086c312821d7c26587cd0bfa00f41c6857910c232dc214814703aa193c47a823d057e3406039827319d933fe34486b699fb0f7429b4cfb97e20f4467cc7d116e6027a648cc910311316662c889899ef337c3b68139007a01cc00e823d07e2333267acbb3102531766208c5d064d31065c18c4099e7028c3db880110c2051c2bc84290c9e08f4039827312761d7415f82bb11ea25ec0ea8cb715a62aaa678c355051533be033857c99db20f40f94ceb826a33a6033886496172f445854ce791ea0fa421f849d10262e642e74ce591f62502584ca9515222a3c2f184b30a16023c31989af0996330464882d5058223ec3e68941007a1b0c1168801028e1edc65983d303aa01cc47a883d19b1330626585fd071a15e4214864f152a2a4454780a3196e08f43db81d500e6200447a86c3057e25040f9875f107a3302585c3a70d5a2c2c0918b0899c72c9c1c684cb0bf933864b88cdf850a2bfe0ac8c939926091c01a8aff163e0a6a66ecb5d0a91336e2bc84290c9e028c65b823d0f6e0754039880111ea04e443082bf028e09cc0f94cd9857e07ca65bc0a30f6e32dc4004cd797e2161266ac38d0aba334e2bc810f0852334632786d8995f32bc2be4ccf96461082662c0a30f6e2004361894111f60c8433683f1007a0e342bc88610852051c3278cc4999b193c1c68ccb8af210a2664cc750bf5331e3db84cb100217f4361838d128215e4430875f0852051c3e6864f007a331611e838500e5330e5948cc18f9a00f265fc23d00e532f61b38afd013d32ee47d866d007932e64438750996f15e44308429028e193c659823d04e601ca65ac4c70c6132ce48b8b990c2132c637d876a995f019c3f48135195b1c54655c4d307e932a64d58a670b421fa45fe87150866134c4328ca787ea04d40334ca595b60f3c58bc81b15f62c5c29b4c5b98b608ca651cbb3151a07a2650ca5f152a2a6c56981a0993f03c44484c45991a26bc352821319361c3c16a8a8d188932765968200993726ac53385a10fd22ff406f84331933226464bc6c9019215344a54c958e46132a649c11d1035311647d866d007a1db44998c450b3d32464d58a670b4232043f44c8f80ea24ec63c86a2991b321c27587e8991727a44db88330d3e32260f888bb13ad321e2d28c85920e080c641c63b077e2c72640cbfd08661b244a5854d0192226406f86a50a5628d413a4c7f828e01cc43083d310021eda63ecb67013d31ee263819898f31cec15f4c7787261c3a63ac32f104d31ce228811a987f296461f4c719706064a637c193064d31b655381d898d71fa40d387150fad31a650c839c98cf136451f826698cb27a459e88ef03e1318e36487e91296037c2a6889901913186518846698bf14c4370825898bb08cc62dc94b0a9a032444c8c5981be1fa2610cc21130d315e5f583a9082e096401e89e9167a1acc0f84c5597ca09cc4178b7f0281314e1938b83174a05d41334c3d866e30f40c64c5191ea19bc2cf4c4f986e209a626cb8517860ac42f8832700e62a045d280270b6a312e13380750cfe1cec3514c49814a311e1aa8330988b0bd4621c33f026620da620cbab0fb530fe304818c987b221c0d64c3b9026131c04d4c2b98561d3a61cc1190e6130de1978986986b1cec4724c3397660eac359870f0b3e125401e4c31837e1fdc47a8699094130be1aa83c0985b221c19f4c2b91ca1cec4be4c29898e13a2613c2bf184b1cec0ea4c238d3220dc47a88870fee0cfc0df8b8f0b3d30861978012983f0d1c228800a983b099c60dc59f1833261c1978972982f0ddc51a8274982b238c2984c13963612ec2198188963b0624404817f163930465518aa706de076442c80f0981f0f3c1528afb181b0a6c1b34c0b97fe1b52604c275162b2a8c5538b14980f08d414d836707ba14dc40d4c058876300e2c083ce9803077405187b710021b0c4a088fb099615bc593842106420fc41c685790852193c36c810f04e92ffe4a9864295f72bec0b74afd95fa02625fec7bf16392c6e0558b1a97f7025c4684bf98baa0a425fbc72f08592fd607c880497e7144c0e74bf186c600ba5f7c95f0ca92fb618687ba97d712dc0bc4be990ee16325f3c2410db92f961ea80a697c7237c2f24be185521d225efc44b02292f761bc804497b7247c30e4bd985b61e025ebc485029d2f56427856097a708643554bd1874a01ea5e7c0e70fd92f3627881b29797259c3324bc986321f125e3c8830b2d2f1612686ee97870f9405b4bc1897e2c225dfc18116112ef643f8b08977716445844bb9848a2c225dbc6e916112ed631b86a097672c241dd85ae97632c2404985ae951b2a345844baf8a1e2c225d6c1cb16112eae1af8b08975300ac5844ba792b62c225d2c65116112e8e1858b0897431ee45844b9f896a2c225cec1771611)) (q (ReplayFast.packedGroup 6 0x10a42e8849f041e051c3d08a950aba043c439807304e6205c6598d250e612a5654e8a9919520c9c04e87a70e620f0415d8331150a3102604c3210d86250454b82d511f60fc4336838d007a2184279814699832a7454d8a9901461edc40086c312821d7c26587cd0bfa00f41c6857910c232dc214872b028e0dac0ea864f041e0aec47a823d0f420f0415f869900e603f4032827300fe24ea695c0a30f6e20043618941135e0724286899313222d1469589cf140227fc6828c89053a2c343b289f49a5725dc05187b710021b0c4a089af039214344c98991168a34ac649897701461edc40086c3128227a44db89af03921d5415885f1178a264c4c88bc3168a262c4c489cd12120fdc12f85a7053a0f2411b853f12d216a430084e303e231945f58595198227cc5018a0914222c3c5ab832116b2340c5898d0703120b541f8838d0af2218421481470c9e08f40398c09192609cc4f98b0f064226bc5898d0705aa0fc41c685790852193c36c8d5d0cda00f4087855d107a2a54249872306de2b2c58e89f306de2f046478027064e32b41194a95963a26ac0ec87e90e2a134c1fa846d12961b241198433064e2ff40ba85a112761d743d382a109020aec38e8418998326bc4c68b39142e33046528a95135e329416a89f519ee336c66f8c9301461edc40086c3128223ec00e866d07e210841c684930af221840ec8429028e193c40d86d9047a2c8c08780730536157457d8d5b079d336e564803d19c2324c67b825303f2059c147802919b6108424981d910362c8c14d8afb079e2ecc42d87e918de252c23683f509a61c542ae810f0db221cc327807308521b5c24f8147177e09cc6b04cdb8642336c1f88cd499b70c841f8838d0af210a4327823d00e620f46af83cf15f60a6c66d8b1d01461edc4008861028e15e4214864f047a01cc1398ad3196e1fa40ea871511ea134c15f83f5127611b4283894b04660c9a66dc2a506ce0f7429b881a952b09d45488a95165e0e3466d4cc19982062456480a30f6e200436189411aba132c3fc88590ade1084336803d03b215bc2108321018207e40b3828f005226bc6ab82d501461edc400856f08420c841f8838d10c2051c2bc84290c9e08f40398273107a1b5c49d82bf11ea10fc6ac856f08420c841f8838d0af210a4327823d00e6028c3db880110c2051c139893b0eba0aec2aa8aa514362b8a695cd2b191212ac5868c07132607244db899113d22d1428689d70aae08dc22c81f117d631942f88bc3198215bc2108321132607244db899113d22d1428689d70aae08dc22c81f117d631944d78d2b01461edc40086c31282322458684ab056217c45e18d691ace0b5447d8c0107e2132c336855d071a2ca401e857910c22a94214814710360a943278689047a23ac0398963107a10ec6ad8c029ad31adc3fc8189099635726b3cadb15c20f3c152881b0b021a246b2c43b1ac7258c4754cad995a252a685cc9313e62c3c19083f1071a15e4214864f047a01cc41e80a30f6e2004430814704e62c4c6838a0713f22fd46af8d0d06de1c8c24981d90dae24ec3ae85fb05760fa42aa882715c622fc47c86869a07028c3db88010d8625044d784cb11f60b546858d029ac3204c49d8c79087d31be58e8bf504660c9c5c18a8504760b8c41387a707d2261c6374cd3871a334a6afc0a30f6e200419083f1071a21840a385790852193c11e807304e620f45d98d3d10b62efc4098107087e0aec47a80d9057e1a646508d010da60192660c275164e33026aec9af135617f447d838d05aa15e453384290b421fa43278bfd0db210cc08786c90aba252c38a8cab995611b26adcb1d04e62efc3f4871509a60fd4236894b04660c9c0ba893b057e23d40ea8c549ab32ecc42d8bbf1025355e2c48743029626ac53385a10fd22ff42dc843306561b2437d894b058e11b403383f510ca134c19387151706157408788730f4e01cc11d8bab054220f46aac8a11a820162656c46d195a1fa26a9c7b707a53546190866d07e200f41c681ed10c2051a6a7cce51a9932264f489b7191135366a68b3706ed353651a82749a972c3c5898cc51a0e0b526a4c49f0e55331e66380a2991315442388c889a8f1b546a2c7a90d9d350e5018a070009350605e8d3f82660cda69ecbb30d8621844a0814711f632cc5df866d0a4a00f41f4885b053e204a66cc5e30966142c04786330582132c3e688fb007a2504361822d100203d40a387b7041e32cc1e98cd89a770fc41c64d3996fe2f0404682d1123a34de5f18ca098b7316c58e4d35865e17ea683ca1115b62b7c1e786d51a0e206a586c75f112227cc5868a111a62132c47d82d515b62b7c1e786d510361ea43448d338d9e23ac40787c2961b070435b822101e22c32698cd2d087619841ee89f3162634be29b881a9a5b12ac1e385810f522c0a66cc1d500e623d44a68cd89a5727a44db8a010b2a34a64eb81f10aae1ad422c4d2788762c061e385810f522c02692cc2f06d5323e5c28c8e9a472f743484d2199be2bfc05187b710021b0c4a088fb003a19b41f885c3071a0dbc2bc88610852051c327823d00e601a4686c8ad1a19347e19788c09a0b27a44db853f07363222603cc07054a2b64682881a9a3b301c152881b15b2341629b8d05079d346e24f81469a3308f43278429093e07b40a34d17852a) (ReplayFast.packedGroup 6 0x1f342b78b2708421c8c13a866d06de14ac47d8acb00e22f04352894118b61b0c193880101ea1edc10783d300e612940138c8e99cf1a6467382009ad7083c3d08119129130e62f184b313562a3c5488a93165e0e34430880101ea1edc10783d30f4201cc0f9875d0fd20aec64083c1187216826afccc70d4a14ac51a82749aaf32443528c5b064e34745d58bff18060f3c6ab8a1b16fe2eac4778beb13561fa464085a11a962b3c6af4c0391de2fac4d58bbf0fd2352c64085a09a972dfc2e7885f02ca127415d88f507d203640ea820102820b441d68be3194214bc4a44d69992233e44bb87451ad2352c0214d698ade26bc16a86a51ad21a944d782d519ee33626b4ca95028d33062f1822d0a1612ca54ac42106420fc41c6886110021edc6468c5b073e0c9c60b8b831756178c1e984b300e6142c07a883d045a083c4a0810b11f6132c391836f159616d401381f3191e23dc05e8b99049e221c3cc8337011a29244504b3997662b345df881318aa0a7c19785249a7b2eac54085cf0fb633ee3cc8d6188a2000a6afcae30aaa0aec42f85ce99b3132c47d89410d8620043db8c8d18b60e7c1938c170bc60f4c5d58b7f096601cc07a883d04e6083c0858cd903e62f8c3ae88f70576093c06c8799194224740464cf78ade1c8c1b78c5b00e22f041938bab16fe05040ea88f502ca173a67ccc831072032444c81af073e305c66386a51a9714ac13a81891a432c9c5844cc7990620e4064889901be1fa2695c9e9136e07244c98995132234ac5f48cc717ca1bb40f8853f024e0a741e4876504da137c4c18a0716f627d2663cd2b17d2028c3db88010d8625044d781c9100614342f8899313222d1466389cf140222ec6458d051912235c14e84ab161a10ac0048a17144e356c68e82d50ade10846624cc7992634ac4d785f1195a16544778cc71a4227cc6a54d219a5632b4477859519c2337c2f889af1ab60b5412981f901461edc4008d210be207b40a3849f0852193c11e875900e5348601e801d07e20e342bc88610852051c327823d105e01ca513cbef0ca6289c0e64d5b81461edc4008ca50ade108419080c103f2340c01e866d0bfa0e342bc88610852051c327823d105e01ca685c70f02e60e4a681cd190eb201ca68dc167051e00a436c88730c9e01cc21483851a3534ae4c981c9136e26444f48d2b0dda07c42a880a30f6e20043618941135e32b44ff8a01161a264c4db899113d207c429f829d0eca27d252fc3fd121d32b64c981c9136e26444f481f108b208dc02685570a7e0a7441a83f7135e200c2868995168a262c4eb848f139a24245ee87450d2134ae6498d2b0e8a028c3db88010d8625044f489b7135e072440187550be2264c4c88bc3168a32b452f89f3140628245088b0d161e154416681f118ca2d5c5f58b591a062c4c68382d511f619b401e8ac91a15297e0e4850d132626445a28a5f139e27fc682829d0eca27d252fccdf192634ac3a280a30f6e2004361894113d226dc4d781c9100617c44c989911786336c52f8ca505aa23ec68e84ab0aa207c45f58d5b1a4226bc65282d51a3a12ac0ca85f1132a2f0c5a28cf9154a206c152853707ba0d9c14d8afd15f60f3c6708acd1766094c0fc8bf519ee216c6af8acd1766059c05187b70ba21cac327849f047a051c0398bbf04e61b5c6b04d5f841e02fc6af89f719f5357e3438535104e23d41f4843f0bf6204c5df8147093e10a4327823d1ab201ca67ccac91926028c3db8801135e329416a81d90926108419083f1071a21840a385f10af210a4327823d00e609cc395820f0f4234742558195132a2f0c5a2881b0a6e0f7467c8afb079e357c5f18d3c99f3198405187b7100221840a385790852193c11e807304e627dc14d83670bb20a945698cb703aa23d415f893b17e20d6c67c4d21807a007433683f108420e34249857910c20764214872b028e193c107881b047a2c8c039829b04e6129440b8afb03e60f3c15f8bbf11ea075462a4d5b992626bc65282d5131a356c66f8aff01461edc40086c3128223ec00e866d07e2170c1c6836f0af22b2c3958d21041d356e01e8d5b154a27d4587881b054a23fc29b823707ba22741b38b3905362bec1e78acd1abd356e64980a30f6e20043618941135e329416a88fb09962c3c0ec832109260fc4391838d1ab60dba52fcd2b0e8a0ac42f88bc3135e028c3db88010ade108460483210d8625045e28a5f135e028c3db88010ade10846048a951981297e16a88fb07e2132c336838d164e2ca401e8579154a10a4395864f041e08f43d08073102e34043ae82bf057623d41e080d90516075465b8a5f17c606845f3837d101a2ae448e8358995b27a44db89af132626544c8898b1402165465681f09ab3205c02c4d5795f61b5414d8add19ab0a94637c81b06ce33f26adcacb01461edc400857910c210a439581470c9e083c11e87a11a1a01ca66dc9b7135e26544c8898b18ca23bc656c53f08b20a7411b8835009a348c2474a95953626bc05187b7100215bc2108c09064203040fc8b271652062413a8a95007a19b42fe838d0af2218465b84290e56051c0ea864f041e23d411e82bf00e609cc252881703e52a5654a864f0db208f408780730aba20f46548327170608ec15087a700b22eac692c3ed18f6228254aca9d15362a640b3828f0052))) (q (q (ReplayFast.packedGroup 6 0x2bf41098afb013e0f3c5b987a715ae2ecc5668bbf0fa21b545f88d0b1142057461d819898972e0c1b78acb00e22f04542830918952a562b784210cda07b401e4d73998226bc69589e9136e072428687550be2264c4c88bc3168a35cc5018a09152a273c45d8c8903e22c34093894107921b0c1a6880116ae1edc5ac8c8d1abe0e7c4bb8c170e8a178c1e984b300e6142c07a820f045a051c2528273021607cc47b8b7f049e1e642e74a959ae632b44778a95195a06246498bc30be20ac43aa8d2b1ae62fac4778cf913e62c3c5048a07140627e44d78c9105aa27a44c98b45191a357c1cf8977182e1d142f184b30a16023c31982c11af623bc5f58a09140627a43aa82b10be2264c5e18b451aee300c64982b119b20c9c5c18c8d11de2fac5048a0313e627a44d5875513262f0c5a284ab17fe0b345818b5715f62d6440d87e90a6e0f7433085d919ee0dbc391849303b22a9c13a852b04261e9c64085a116fe352c69e8bbb18fa1c3a601cd31059a206c5ab853716b20f74330843b0b02300c1e74d7b807a19b43e688fb1a62250416686c316ae200407a8b590f6e083c1e9807304e6129458a8a33021607cc3ae82bf11ee2dfc15d88f5049e03640ea87991af52a560a38c93135e34ac64882d513e62c3c19083f1071a218440087b71412280c4f48755056217c44c98bc3168a32346af8cd9073e25dc1938c170e8a2e0c2f183d3096601cc28580f5045a083c4a084a511f62c34265866d059a2c5401e8b5704ea2d6429586a5152a042c2498d2503b12c062558b00998328042ca8cac9a8f351c4074c1193e6304258acc9313e62c526bbcc8d073e305c4d78c9105aa2c246bb4cf791de2fac4d58bc11902352c2d04cf993e626bc64882d5162633e4265897711f61d144a08189191a33dc1cf81471982305a67bc9af19220b546468cf7073e00f46b68c169ae70724286899313222d146b989cf13fe341414e876513e935ce0c48cdf192635cc4fb8cad11de2fac4d78d2b19220b543aa82b10be22f145e18c8d1abe0e7c4bb8c170e8a178c259850b1a4235f46908c8d073e305c2f184b31a56357c4bb87451ae627dc65688ef17d626bc64882d5135607242868755056217c45e2899313222f0c5a28c391a561d541588bc3146a09d42958d569873051c61c82750a561a941098d1d18b612ac1938c891756148c6bf8b1f10361fa414d8b23190210842d0832109020fc4464838d093a21841f480f5040235aa6bfcbab17063474255891117fe27a44d582a51afe0a6c57e8afb079e2b5c5d98acd10b61b543f48c810b421204464885f02ca0aec47a897b087e2aac40987a717322edc69e8d549aff0d9c1ee8537103535f601e801d07e20e346be8c911356262451a82750a561a9462d832717562dfc6bf8d6f0fd2075464088f50b420594240808c9aff2dfc5d58a3313560a946bf829b15f60f3c5df87e919021684240808d10be059415d88f50e3a03644bd81d515560b443d38be31ae206826bfc36707ba14dc40d4d7d828e08b44308941100203d447d87b7041e19b41e9842100e6124c25281d9154e205c13a852b0d4a316c1938b83175634926bcc8eb12c60a9266ccc5b0d4a14ac51a82749af732cc046891d03413556685809e9a4326bc6958c9105aa32341cf8c170bc612cc285808f0c660b046af89770e8a32b44778beb056217c45e1856f1a42108413a852b0d4a316c1938b83175635546958bc30be232b45f588ef191a0e7c60b8d2104ea14ac35282b118b60c9c5d58b83135e324416a856f08420c841f8838d0bc612cc2858d5f12ee1d146bd87551a562f0c2f88cad17d623bc646839f182e348413a852b0d4a0ac462d832717562e0c1098d5f12ee1d146b989f7135e324416a89e9039214344c9899513222d145bf8c0319b20f3c3fc8b2915f61adc55287a710360a9469e86890e1e23ac4b1843b0bb216042558911032a322429183930a922fec5a98b670fa2027c5f88bbb1af222826bdc14710c208b440080f512821edc10788fb07a61e8426580731652042c6924d55807a1f343368b2911f61e9c4a086c3100203d43db820f07a6027403984a502ea3552692c17500b21e9c6924d7981a235a600184510cf935ce65688ef17d634ac3aa82b10be22f0c6b988ef17d635a46bc818917d623bc6b48d570a5628d413a4d79828e06244d78c9105aa26ac5e28c8d073e305c2f184b31abe25dc3a28c3904ea14ac3528c5b064e2eac6bc829b15f60f3c3f48c810b421204464849d07d2080442d876d094135e657f89ab0fd232042d08481119212741f48201103614dc1ee8367054a2a841b785c306420fc41c6886101ea35aa6b9c03d0312324c4d78c9105aa2f146468d5f073e25dc60b87450bc612cc2858d73028e08b44a088fb161e19b26bbccd91aeb09d429586a499ef32341cf8c17135e324416a8d2104ea14ac3528cf719b135ce646839f182e26bc64882d5135626246b68a3504ea14ac3528c5b14660c9c5c18bab16fe35cc14d8afb163e0f3c5d98bbf0fd232042d08481011a217c0b282bb11ea1c741f080d912f622c40ea8b9b02820b445a4807117c602cc55581a1095235c26b9cb7f13561fa464085a1090202340b288f503aa35bc152836707ba14dc40d4d71879a10626b7cacf15a60b426b6c5e30966142c04786330582) (ReplayFast.packedGroup 6 0x8046c38a6f1291366e43180ff1b2a083c3f48c811b3534765e389a1136e219c6328863106615644a14d9b9b36168269ec75503120ac466c832717562e0c6468d910d4a2cf44d08cc1198e25dc4ef8d850be226545e18bc713d226dc4d5870f150234f43fc8d1d141a16546ab81f110b220cc09388d70792250c136886310ce1fa464085a1090235443cc824f00061f6c3d381d89a3b34f43fc82b1031233641938c8d1b221c3c540875517562e0c3528b3d13423304663897713be361425585f1132a2f0c4f489b7135634c468e88590fd232042d084811b42219c0dd81f1024e0f241368d510f32093c00187db0f4e07626d0c189191a3644387875513562cf44d08cc10d4a331c4bb89df1b0a12ac69e8d310fd232042d084811a3a15bc21082b119b20c9c5408bab17060e7c4d78c9105aa17c45e18bc713d226dc431894311ae20cc0f88c650dda353c4648799049e000c3ed87a7165135462b78723084233641938c8d17560e7c4d78c9105aa2cf4464822b17d2353c5bf898316f60dbc54f8b289a9f305c6a88d4e9a7b0ac40c48cd9064e32346c8870f135e324416a839f182e178c259850b011e18cc160875517561a94663897713be33042f88bc3178e26844d584cb0f9a23ec4a086c3100203d43db83d300e634f441988d71286218c5f080ff10ce083c6ca803d1b36168464087e89a7b32341cf8c17135e324416a84cb11f6250436188010f6e0f4c03985e30966142c1168cd9064e2eac5c189a1167a27a44db81f118ca1bb46a6814716fe09cc2e78d3d0f32293412788f719d9367e4b983e91b3b12744c388c914921f6a6cdc75909021b1c08c88c910be1e6415d824f078223dc39884f703e5360e5e389e9136e11a416288d7046e20cc1c78d8299db178c259850b011e18cc16084cb0f9a23ec01e89410d8620043db83d300e61d646764b2b9656070263ccc7911c934a621d83c70b021ea45824d9990362aa455381c10cc20f7429b8d9896331d644644c8b978e268459e89e9136e2d144c58c8b16320fdc14e86350a7e360a645cbc713d226dc64588d71286218c0dd84f91a51366660882a512c607644758d978d1208826cac5e30966200407a87b7041e0f4c08580729b271b0c07a4d91842614ac51a827499bb33743874d8f87a617dc0394d8d9626132a6c5c29d0012285a6c4c7f90995361e0d386191b0d33761b28cdc9b0f1d1c0d34d85978e27a44db869d0aa2360e43181bb03e136062a881f09ae3083c039872b1aa535ae5468bd50f9d35fe5478a910d1d355e58383dd0a6e206a61cc5fd07e2132c16a87f91aca1ada6becbe5067134862da8c8e9adb27cc58783210bfa0fc426582d51a0e2c4a692cbe5130531f626381a299ef120c3874b038ade108433687cd0bfa2c9c669ccd304e9300e5fb86ca9aef15e4395820e98df2bf42ec8b1f18de0a9267eccfd103535ee49984a099f3128461dcc430b3d35563f4871509a5313604f83cf15f61762697c66107ba34ba647cbb90c9a323a685c6a9173531461f8832115fe33541b7829b0b6a2bec1e78bbd0f6a323a623c2a100b12a8e292832f0159359656f8ae10daa0a9440d87a90d120f1c6b24c8988761b54682c7a9078d2c1e2558235053619841b3843b054a0f1c2c087a9160d33562108aff0ade0dbc5508cd499272c8c40d4cad980e15bc21083210bfa0fc426582d50ff2359c35b4cc1967a07244db89a113d2330437681f10a7e0a743b28cad13fe265409383c904da27d46a1cbe51a85321e2758c86990b063c6424c839072320a66fccdf00392c761198b1c961f324c5874ce199c2094a57fcaff0b85312e6498492966b0b8c62782669a57141c1334d738bf60cbc1004cc1998235cc69581c90be2264459a81891ae62fa44d78d2b19220b540e488030a1a17c44c98991168a32341cf8c171a9a250447d8c4b139e22ec6458d051912235c14e84ab085600246038a170ade289c2108d5098972bfc6498cdf135e34ac64882d50be21d546b98c8d073e35344a088fb182e178c25982b119b20c9c5d58b831abe25dc3a28c4b028e27a44d581c9100614345e2899313222f0c5a28989195a336c5f58d510842170c2b78493180e12ac5ff89111912148c55181d9154e206c13a8b230a560a6c57e821315f60f3c3d38ad7159a1b543f48c810b4212046238bb317560ae442d8c51013e2e64685822b17aa2a041798c2d0b3d311e01e801d07e20e3443080f5041e027411d84191142311c38e4aa399be301c255891117fe0ac419385f106de2a845518acb10360a9413a85370a560f74109836705362bf457d83cf15ae2ef436a8c51007a00741f8838d10c220043db83d300e631342fb8d54966b324c4f98b0f135e324416a89b7191a0e7c60b8d4d128223ec5868d510aa23192628cbb317560ae442d809f1026342c21f8bd5150231426a8c66d1aa200f440087590f6e2cd2625cd7317d226bc6958c9105aa0724401850d0be2264c4c88b45191a0e7c6a6894111f6312c4e788bb1916341464488d7053a12ac2158009180e285c5138a9498972bfc64982b11a5633641938bab024a07b45c18d5f12ee1d1464689e90392200c2868993132a26445e18b45195a336c5f58a95180e12ac5ff8911032a3224291803d0cda10842e18493189627dc0ec8aa7103609d4591852b0536)) (q (ReplayFast.packedGroup 6 0x14dc1ee8d3105aa0fc41c685790852193c36c810f10960eac3878d071ad6155453582bb10be23226a7c495094130ce1aa80a49a632b7c6984d078d6600f41d589af1a0e0b541f8838d0af210a432786d9021e212c619870f15c62a341d8859e9b3f15444d089b718c933b623e800507fa260a640cb7f105e173a698cd071416283436a82a517fe36561b382350535329626585fd071a15e4214864f047a01cc05189af0f6e2004361894111f60b5454c8a97130e0fa4100867f11ea07546c88bef0eb220f44a44d079a0e32926c8cb3d136e26844f481f117d6028c3db88010d8625043af89af09961f342fe88fb007a0e3416a82b50af2218454d81470852193c11e80731a7b20bc65b4c91992214ac51a827499232f0c2f882b10eaa26bc64882d51a7a0eac359818919b20c9c646839f182e36443878d9515022eac5c189ab1a62282c5068c8114022f0c2f882b10eaa34f41d586b319b20c9c6468d910e1e2a045d58b83137e2654134868119da34bc6cf8a01191a36443878cd9064e2a045d58b83073e26bc64882d5167a2fa46a7897307d212744c387db0f4e29246c78a950455353e5068a0b191a36443878a8d073e26bc64882d513d2167c3e78bfb15de31a436a8b7916ee2ffc6a78235053633526cfcd9f14162a345408bab13d2167c3e78bfb15de31a436a8b7117fe08d42ec82e9013d33b65e185f105621d544d78c9105aa34f41d586b3031233641938c8d073e305c6c8870f1b2a2a045d58b83137e265467687db0f4e2ca2640cd570fd2358c640843b0b420f1c3d486d50f3635ac4b983e9130e1f6c3d38b289a632f0c2f882b10eaa26bc64882d51a7a0eac359818919b20c9c646839f182e364438786a51b2a2a045d589bf132a2cf44d58d31178617c41588755135e324416a8d3d07561acc0c48cd9064e32341cf8c171b221c3c5468a8117562e0c6af8977012226fc4658cc1132a26843b8840104d20ccc5128d2f087632ec3528c8d1b221c3c546839f146228cc4d78c9105aa2cf44db83310cfe261c00182bb11ea0fa412786f70f0a25cc3cc859f0f9e2bbc3f48a6901be12042bd8a6f190a232411581a717d22dfc6a68941188a27cc6a18b0f1a9d31165fd89b7180e31bc5ff86d512660ba40ae8565013e0f3c5b088e715f61e8c31f829b13f633546224cbb98ce1f6c5e687a7149a29240b68a451b1e0c841f8838d0af232ec464885f093a0aec1f48463078225cc2cf87cf15de2f4c1c88a6f06ae0c144e7848f17ba3684094878d0a0e1cc46b84da18daa2ffc2c0815d079d28965e185f105621d544d78c9105aa34f41d586b3031233641938c8d073e305c6c8870f1b2a2a045d58b83137e265467687db0f4e2ca2698c4ab1a62301c3f4856f1902037c21085a1190a12046b18a25130e000c1f4824f12e61e644648be91a9e2f94546859f0f9e36845fd84ab046a10ec2ec8b010b020f3c2b8809f16c2239c5ba89830c7e1c1c2ac869a9b4315ec0d34a2597061f6c3d38b28952b353c5bf8d4a9ac71fe442c86b703b22a9440d82a51ac61a2265dcc8d073e26bc64882d5167a2fa46a78be51b36353415c8cbb1281363e2108c4b03b135365f48c8d073e305c59e86c31a9a20046cd87b71b1d33b62b7842104d232341cf8a31146626bc64882d5167a26dc19880030576093c37b879914d21204464822b17d2353c5bf898316f62c4a6cac9ab1b2a178c259850b011e18cc16087cd007a132c47d89410d8620043db83d300e620f43ac8a8d15022eac5c18481163212743cc83e9049e25cc100800311ee1f3c3ed8a6f149a252416f8cec9b2b168464087e89aa334bc40d853707ba366c1348d31160d366e6a1898318de34ae5ba809e9a7b26bc64882d519820ac42f88bc313422cf469e80430a56178c13a84b3151e2a44285808f1abe33643198977064e0b044ef8b83175622446c28d1d1b32206c21d8d2d160e0f7429b8b27099633b447d80bd1282221c361833710021edc1e98073150a34aa69eccc10eaa0ac42f8899517862f1c4d08b3d13d226dc4d586a5198e25dc4ef8d851b0606246468cd91b220c9c5c18bab1a7a2f5466e8d1d1b3628342ca8d5703e21fa441981271902037c46b83c90b4232144a1826d034e218c0b680ff1aa212042b78421191a0e7c60b89af19220b5459e89890662000c15d824f0e3a1e646ca86c3128223ec4648be91a9e2a546a54d958bc612cc07a8d95041e1b1c20c4d51950a1f6a6cdcd9b13d21a94663897713be2cf44d08cc11b0632346c88d3d17aa33741588cd9064e36144db89af131234c43f480df190a069c0b68d51037607c429f829d0bae13fc0048a1701f631dc512880b0609354635282b119b20c9c4f48cc712ee277c59e89a11982360c6468d911a7a2f5466e8d851b3634c43f480df190a069c0b689af178e26244318635053a175c27f8009142e03ec63b8a2510160c126a5cb791305366e2f88189191a0e7c60b89af19220b5426588fb12821b0c40087b707a601cc2f184b30a16023c31982c10f9a33043528cc712ee277c68e803d107a03d41168d3d0eaa0ac466c83271756364459e89a11b062f0c5e389ab1b3620f43ac89e917aa33745d589b71356250c46b883303e22fac376814716fe1fa464080df0b4232142408d4b034e02345c4816d10be127415d83e9014a) (ReplayFast.packedGroup 6 0x32345338a97153634c42d087e90ade2c9c5fe842104ea10cc19086c90182252c0fc8167051e00a46b28551182e07c454a80a31a6215bc2108321018207e46b38073047a193c2148579071a17f4336803d0dda346254aca9500e621cc087855d0e2a134c1fa846d1b0a277c4bb4c8d9b3e324405187b710021b0c4a08755056217c45e189a1167a27a44db89af05aa33840fc8c8d19b6355c2a88cb7167a268464889af05aa323405189e9136e15440f88d110f6e20044d782d50eb220bc01e8cdf07e20e3443086ed028d344659e89a1135e0b546488cc1056217c45e189b713d215440f88beb15022e0c6c286ed13ce04e42838ac904ce261c19b83e9110e080441380bd1af6013c6738d7f00b200f455d8cdf1a7633ca65bc1f100e62fac11e864f085215e424f838d07e2337c01e8cb703da1bb40a34cb78dda051c5bf876d1af632742e74a958ade10845408b831aba099c33f833711ea221c0ea80bd152a1bb441e8cb7007a34441c64a95988e2ca26b3c7b7100234c42b78421105e1d6401e866d0bfa0e3443086ed028d35962558b0d1aca282c6b34c17934226dc2a88c649aaf2c346ab4ce7804e29ae2da893a9ab305d46ac4b0f93e62c3a591cb2319a9336e05187b710021b0c4a089af05aa23ec5408b8317aa2a342b78421064219b41f8803d071a15e443084290c9e08f40398cdb0ff221645408b8313d226dc2a881f10dda051c640879903b2093c0ba800304cd336e2558b0d1ac610ec1e385810f523574133898707d225cc2cf83b1092a2c1267ccbd5151a125420b8cf89abb05d45944c8d9922028c3db88010d8625044d78c8d161a355c6cf8a81191a26bc64880a30f6e20043618941161a2e0c15885f1178626844db856f1ac6108421d8321078e0fc43d4838d0af210a4327823d00e635744e989e7077231944778cdb0a7e20cc14e88d7001210ac5358a0b0daa141c564808304ce261c1978139104e0b8a6aeccc11a3929ae5f78b8314d6209c28383e9130e099a6c8c54f04d932364d089b70aa231926cfc1891922028c3db88010d8625043af88910eaa0ac42f88bc3135e132c2fe88fb071a0b542bc8adb15be326c214864f0db230441938d311b3e32345f78d910a7e20cc2a8829d11ae12ac586800908d2357450586d50f520f1c21d8d9904ea043c425870f13ca339a6c8cbef099617f41c685790852193c11e807301461edc400886113422cf44f489b703e2364415a81d5028e23d40b28c80991b17c464884cb0bfa0e342bc84290c9e08f403986d9014626bc3db88010d86250447d82d5152e1d7c3e68189191a0e7c60b88911786268459e89e9136e00f43ac8a9514162834645810f04ea2a9c5848b2a991726bc64880a30f6e20043618941099623ec16a85f10bfa0e342bc84290c9e08f4039875f0f9a00f415881890db230441938d311b3e26ac53385a117fa10cc364894b0a9a03243f48c9b19821d545e189a1167a157442587150e1e1f5c4f28c8b107a2a1438787591b062e0c5e98365034e05b430c87db0662000c15d824f014a1e646c38b8701192a5626585fd071a15e4214864f0db22a540878a3504e92a564d78c9101461edc40086c31282132c47d82d515b60f3c2f885fd071a15e4214864f047a01cc3af87cd007a1d6415881890db230441938d311b3e26ac53385a117fa10cc364894b0a9a032444881c10102206c02882af0fd2326c5708adf19822f0c4d08b3d0aba212c38a870f0fae27946458a95161a0a9418a880f0d9e1ea436a80fb12162a146c1c70f13ca2e0c54c8a9713d2360c66e8c77034e2fec0b680650fb630dc1004c4782ea311a54ac70f13ca36126aecc9101461edc40086c312821d7c4488cc113d226bc1e78a170b0210ec6cc8275021e212c38789e5060e322c07d8c769a63206c57085371a620f72608cca90aba043c51a82749b3f17c464884cb0bfa0e342bc84290c9e08f40398d9f0eb22fbc05189af0f6e2004361894111f60b5454b8189191a0e7c60b875f11222f0c4d08b3d13d226dc5408c110be2324426585fd071a15e4214864f047a01cc3ac8bef0db226bc05187b710021b0c4a088fb05aa2a6454b81890ebe224466082b117862f1c4d08d5d021e1574654897713be2a546528b0d141635946294ca5935e324405187b710021b0c4a084cb11f60b540c48ca90be217f41c685790852193c11e80730eb22fbc54c8a970ebe224466082b117862f1c4d08a9509562c346b38c52982309d45538c11165632945058b08994b26bc64880a30f6e20043618941099623ec16a8b830bfa0e342bc84290c9e17c411e807305622f0c6b384ab0aa2329428382669b3f132c4d78c9101461edc40086c3128223ec16a875f0f9a22444d08b3d13d226dc01e8d9f1922028c3db88010d86250426581891aba339c4ef89769b3f09d45538c111656367c50580b51b023592584cd650aa207c41258b0898a7314c4c38ca507d220cc10088d71292250c6af4c539502314c5954d5f97c2218a54accc113422cf46c24d9f935e324405187b710021b0c4a088fb05aa359c6cf84aa94d726bc5868a170e3200b409c850715922fec1714b0d941a2c32673cc9101461edc40086c312821d7c3e6803d19823472675c3f519d60c9a62bca8d007a1d545e1849518ae339c01e849518ae1282683c9af1036)))) (q (q (q (ReplayFast.packedGroup 6 0x219442584330e1e2ff46ac85a10902232424e83e912e62a241d5870f151a167c646866d08422c3c0ae83cf15f60a6c6498cd494df061c537879e991b0eac3878a8d0b3e1acc499803c94db12044644d599a5e2fa441785f71b3634ea6a7cb8312e60fa44c3850704cd367e2ae80a30f6e20043618941135e0b5447d84cb0d660eac2b78c3b08420c8433683f1007a0e342bc84290c9e08f40398d9f064e316c425870f0eb220f4594c9ab0fd21c5426983f5026a019c432843317fa168424088c910be127415d83e90aaa25cc1008b2915c6105c6a74b29951a0ec43cd81869b3f1acc01e8d5d1706367c3ac883d1aba0cc44c38003066e0aec1f4824f110e05ec1008799017a232449d805916520b7c2228d59094225245f68a6d10f202a26cfc8a10f4e2ca2632c16911a536166c28c910be23194039823d0c9e10a42bc838d1b3e34c45978275135e0b5467081f902ce0a3c0148873021e32346454d859b3e32444d78b3d1342028c3db88010d8625046ab8cc11b09367e64885f118ca01cc11e864f085215e41c68c8d1b3e1fe435b818901461edc40086c3128233044d08b3d135e15bc593842104ea0c8406083f103f20b540b38c9b1aca0a3c0148873021e212c38789e51b0931966cf8c651a622c9c13a856f08420c8406081f902ce0a3c01485890e8606244d58a670b422ff421986c912961fa46468b1f13be279438784830e2a134c1fa846d12ed2c7e4d78c9101461edc40086c31282367c63287f90d6e2cf44d08d651982361268ec32f0fb1319659e89b7134227a44d78c9101461edc40086c31282367c6328d570aa207c45f58d1d05aa23ec64681890eaa0ac42f88bc3163e27644f389e50e1e04e42ca86ed1a7633cc1938c5b1096206c66d8537007a0f7458a8b330906327258fcb3d134226bc64880a30f6e2004361894118ca355c6608d8499e72b2409c8b830a0e099c1988987066e0aec1f4888712f6209c05e804f19ce01646bf8abb1556206c67989f9163e0e3414d83f118a2333c1904b3385aa33840fc8167051e00a42c4881f16661b645978ccc966b2e0c283885b16692c5e56b8add079e2c5c1524c659a3a324405187b710021b0c4a089af05aa23ec2b78c0108420c8433683f1071a15e43958c6517d6367c5898d630876324405187b7100226bc16a856f08420c841f8838d10c23474361894111f619b401e8c01191a33044d08b3d0b2a1bb40a38c8b1b0a12ac2c083cf10b62ce2632cd9f16262cf44db89a113d207c42a88d63087612ac2c08127079209b441988d7128614fc14e86ff078e1ea401e87590aba15bc2108c8d0312324405187b7100233043aa82b10be226545e18bc7135620f46328b3d135e263420b8a5e98cb31945e38d1110c6277c4f289770e1e212c6634c65864e316c425870f13ca218c6328a0b0daa1fa438a80ff09a6083c1fa88bf104a04d40328067040221941f48433093a2ff465585a09a47262c6914cab89022c62688cd5d170603fc1078a8504ce0cdc44380bd1a2131d663a87d89a2335645944c8b93be2794387884b198e25da632c4ab0b0200f441e81890eaa2f0c64e83ce962727cc5894c9d8eb226ac42d87e90e2a134c1fa813500ce21942198bfd0b4212042508c9d163134764d782d51922028c3db88010d8625044d089b71a3a355c2a88c649a3b32346608c011a3a277c4f2870f1096331c4bb4c8d9b3e1fe435b81891922028c3db88010d8625043af8755056217c45e189a1167a27a44db89af191a0c9c6458a97153234c46b28ca9182215bc2a8855d0db210840f88b030c9e0c8421480c103f2059c24f828f005221cc0398d11007a1d643768147190212741f4820112162522645c2b1191a0c9c58e894b1922028c3db88010d86250466085f113422cf44d782d519c207e40b3828f0052322c6558c9101461edc40086c3128226bc16a82b1191a0c9c5868d570fd2324405187b710022cf44db89a113d215440f886ed1a762fac361894111f62c744a58cc11b0a27644ef81391af600f466d855d0e2a134c1fa846d12ed2c366558c9101461edc40086c3128226bc16a88fb0ade1084336803d0eb2367c3aa85f1132a2f0c4d08b3d13d226dc4c6883d161a028c3db88010d86250447d866d007a20f419083f1071a21843ac8beb0dda051c1398c8110be059424e8799057623d41f4824f01b2075410088f7196625246808be30da63282586c1f10a7e049c2a8829d079212ac58686ff04da358c21d8581151235ec67c8a5e991701cc11e88730c9e10a42bc838d07e22cbc19082750842043c2b7855d1aae1fa438a84d307ea11b44bb89df1b0934464db89a118c934ee4178759028e00f44308cdf1a75297e60484f3079e2de44c1800517c6297a65bc273190224ec6848798962b206c1e78afb05360d9c58a8275021e1b6432784290af20e341f88d6d06422c8c2104b1595522c541524cdb99be19b41f88cd318db10846258c6c98772a945944d7b97aa2a344998c3b1af532ae4d782d5056232341938b1d1296324405187b710021b0c4a08cc1195626844db855118c932ae6ab8c010aba34744ef87e90e2a32ac4bb4d1987ea11b26b3cc7300152a562198bfd0b41305e5968972991b367c3fc86b70312324405187b710021b0c4a08cc1056217c45e189a1167a27a44db89af1356) (ReplayFast.packedGroup 6 0x10cc3878bfd151a168424088c910be127450082bb07d215544b9859f1ac62fec5718c6915422ddc1b74b13954a07626c7ca7113562a04387884b01be2264064854d12961b242198bfd0b4212044648799049e000c6c78c1d82ea1e9c4504c8b8e1e212c6458a311466000c534824f09021e644644d3b97d234ec4178d4a9ab70fa44c3826702ea07626b1ca8d0b3e04bc3e74cc595c62a940ec4d9f9b0a1acc4df83ab031232443aa82b10be226545e18b3d1b3e2b6c64d8d31079e15bc57d8421064203040fc8167051e00a4581803d198a34c42b78421064203040fc8167051e00a456d83cf15f6326c59e89af17d21d64039823d10e6193c6088429064e15e45c1838d0bfa35b465684cb1ac6356c2558b270e4617645f2826904ea260c0878b7b16ea212c1b7809f0e1e22144ac8a8d15023072662ccc51a6215bc2108321018207e40b3828f005216245708a99152e2c4c6498a71107a346c4a44c93864e32a460886d90c9e10a42bc838d0bfa132c59382750e86120c544870e962734c42b78421064203040fc8167051e00a42c48adb079e2bec54c8a97135e2c4c2148579093e0e342a285fd1ada32b42658d6309562c9c2ec826904ea1d0c41e8949040220dc1f48887093a261c19f8c93170635741334c93864e32a4241870f151a167c315809f190223240a3891d16ea11f4256898296272b8454c8a970c9e1b646088b13064d3316039823d10e6193c6088429064e15e41c685fd09962c9c13a810f109635943878a8d1b3a0fa44b989330b3d367e6c286b3137e0eac64880a30f6e200436189410eaa0ac42f8899517862cf44d782d519c223ec0fc84cb02ce0a3c0148d9f19b62ccc01e8d4f00e63314649870f09062cd460087e90e2a134c1fa813500ce26bc40d853707ba2c546978ce103f2062459e89ab082e20f4542832710ca10cc5fe85a1146a120413a88c9021e059424e86d911ea0fa432781d5040210a425089490af2127c1128ae50a5e0e342a28c5508fa35b40a38c6f1aa12cd664880a30f6e20043618941135e0b5447d84cb1b3e30043f4881b166636141d58c930e1e120c38a84d307ea04d403385f10d6633840fc8167051e00a46a780730a6e0f7458a8cdb007a06241588bc3166a0c9c62d88650866341a6cecb831b39359664d855d109632a43878a81064d2c4e5c1883d1292346e1ca820105760fa44bd89870bf6346a581cd310ade108464d80a30f6e200436189410ebe26bc3e6866d16061fe458985fd0aba212c35b8d63071a32a43878d650bb215e4430832704d210a45c18a810c9e08f40398d5d04ce000c19b824f110e1e6405e8c81028e34ac4648a4b00b2211c1c44d2b97d217dc69589829a37339c68d88a11afe01645618aaa966b20f45668bf51669346e0ba8d1a9a0f17c464889af05aa33840fc8167051e00a46cf8d4f00e6361435980a30f6e2004361894111f6336c01e883d0996300440d853707ba2c5420b8b3d132a26fc6628ad91a5e1d545e189ab17fa16842408a35119209d40b2849d021e23d41f486d903aa25cc100864f1a0e12844a4842906420894572852f0af2127c5878c550a8a051c637847d1aa33544256809e992717c464889af05aa33840fc8167051e00a46cf8d4f00e6028c3db88010d86250447d84cb18021fa440d8b33029616e419586fb0ed60e5c29b83dd162a355c13485511b0a1acc66d803d1a5e26fc1d581890eaa0ac44ca8bc3167a324c3ac8d131b35324e6498a7715020c9c2518295107a3614359803d082e12543aa8bc3134226ac62b84a11636080432d83e90b4212745364c93892a2ecc2cf866f12e623d41f4843f093a173c5cc8c929a372aac548ca8f152207ca662c0a30f6e2004361894111f6336c01e8c01099633840fc8be908ae0e146a88cc51a3631b408782749a9f08f4439864f021e10a413a8579165e0e32649cbb3082e2b344094d9f9922028c3db88010d8625044d782d519c207e46c286b3137e0eac0c48755056217c44ca8bc3167a26ac6cf8d2f1aae1fa41348c9300e608f432784290af2127c1c683f10642337c01e8d4f1512361435989af05aa32442f88c9300e608f432784290af20e341f88cdf007a0c8467081f9093e06242ae80a30f6e200436189411786265415887551b3e1fa438a84d307ea04d40338d5704d234bc4df83ab167a26ac6cd8c8d151a10846258b831266167c4b983e9130e099c6208ab703b132361938c5b10ca212c2198bfd0b4212044648c171919353e387884b18b6037c19388990192366c2a6894b0d9210cc5fe85a1090223243cc824f00062a14645cc5b064e2e0c1338c41156e363a6cdcbe9057207b46cd81469ab30aec4bd8aaa9927157464880a30f6e20043618941135e0b5447d8bc3132a17c41588755031236146cf87e90e2a134c1fa813500ce355c13486b3137e0eac59e89ab192626bc64880a30f6e2004361894105aa23ec5e189950be20ac43aa81891b0a367c6ab82690d6626fc59e89b71ab22a145c18bc305621d540c48d850fd20eac4d58c8b17860ac46c283ab151a353c499859e99171c3c42580df113203243ac854d12961b242198bfd0b4212044648799049e000c28382669ab300f43368421150a312c5c181d902ea099c19880030576093c37b8799146228cc53484811ab22322649c32718b6)) (q (ReplayFast.packedGroup 6 0x2c4e45e8b12992718cc537c08f191f142c599c4b30bc631b2593c14b19ab33545938c0716652bf660382d499ab34c45934b1386a616740958633011e142c25985e318db28dc3f48c8706ee0e7a583c661160e10ea51bca3504e935b65068a151ad9316e4c5894694732fe41324d5797aa167a591c71f10ce00b2587c421161e2c8c40d4c9b979e2e0c5e38c9b0fa9363e2dc832a980f28545098a0f180d30ee4c6898b0c6a0a7411489b496232f444284b1b963609625fecbcb045531765b680fb13ba07fa66cca3504ea14ac3528cd918ba214c1934c138312299c532843318262ff45884c8581be3212650cbe30fca328269dccb90359353e4db81f099532a5c54e874e9abb1b045c788c89553248c2b44a9191ae1a7c4eb4ce397a2158a681c75f1281306e36188009a5b272c1024cbd997a0a926cecbcf1b392c9e2b78421064203040fc8167051e00a42c4881f0e861b6413a864f164e10a426585790bfa0e32603cc07162e302a583cd2d160d359635a838e982314ac1094d9992961b22653cca70af929065ed893b14821502699c3cf0daa1ea46994c0d951a2f543e74b25942a2c9460682a4960b2a345ea889297ff01ac5a987a295f72b7c56d823515f62ffc5824c9981be326261cc451068d326e61087da9b3b1e1c6204b0387fe2e4444f4cdb979e1e1c6cf4b6597aa2db43fa8b650a91367e5c187db18422c826c2cd850d6626fc1d5818919221d5415885f1132a2f0c59e8d9f1416336c56f8d310daa15bc5ff8421046a0c8458180c1007a07e46ce8a0d01461edc40086c312821d7c4488d310ade10841908a0b15be1b5464d89af04d230e43d4838d078e15e421d84291b32193c13a86d9047a30440878073064e35944258b830a0e1c3c1338a8d1266306a6cecd9d17d2340c0f68d4a9b3b34c42b78421064203040fc8167051e00a46ce8ce31a6215bc2108321018207e40b3828f0052162456f8a6715322a5c41e8949072a080441b82bb07d2221c231849d0bf60cfc54882750e86043c36c864f085215e41c685fd09961fe442c8aa91aba0c9c65484830e1e2a34499818717a60e4430c88c899c701cc11e88730c9e043c214827519c615e26cecc9b15322a5c2ae8d65109632a438783271b3a24cc1f482010c71336e6cf8d850d6626fc1d581891922028c3db88010d8625043aa82b10be226545e189af05aa33840fc8167051e00a466d803d1a9e36143598bc3132a17c41588755192206241d589bf1b3e336c01e89af05aa33840fc80a30f6e20043618941141a282c59e89ab1a7630ec69d8bc305621d545428b83136e363c1f4859b146228cc534848111921e6412780030a0e099a61dc3271876355c3f482690d0228e453a8a7718b6206c29b8b33107a0f7451b8c6d162609d4152810f06ce1b6414d864f046a10a45ff8579093e1b542a28cd5117e2bf410083e9093a2a246474a37935e0b5419083f1071a15e4214864f0db2043c13a8a93152217ec1f48a01146d316e5398c5b1356157442587150e1e134c1fa813500ce219441e843317fa168424088c9093a0fa44b98201126629ba51cc9af0f6e2004361894105aa30ec6ab868104d21fa467081f9143228345058b3d13d226ac51c881b0a6e2ccc41e83dd19260fa424e85fb152209d408786d90c9e10a42bc849f071a15141f8832115fe29ac66a839d17f62c4c1528367053608d45ff86d515fa20dc443833f1ac6323a649c9af0fd228e459982d519c207e450c8b3d13d226ac1008c930e1e120c38a84d307ea04d4033886508662ff42d08481146a232413a81650f32043c47a824f0db2075447b864f085215e424f838d0a8a0fc41908aff14d633b45ad8b791812051a676c39d17f612843cf84f30a5e33b26a7c073047a353c32784290af20e341f88321084215bc6ab8269165232444d782d5047a193c2148ce103f2127c6c286b3007a26fc4ca8b3d17d207b46ad4b29965226bc16a83f106422c4c3f48b2f031228e41938b8319160fa44c3834504ce1f6c55b83091555322e4db859b1926322a594c76d135e0b541f8832116261574542832718b62ca4662c84b0e1d356e6a58146991f1c3c241871509a60fd44648c81026a051c0338005130621941fe843308fa2ff416c85a095fb12843cf84f303c233b2589c42118962c4a66acaff141a2de45bb8b71028e33541b7827315fa2b2c647809e99db33b40a34c0989e63152554c05905420762535c9fd06de1ed45354a3998b626ac2ae884b0e2a1c3c2698a8d07ea04d4033886508662ff42d08481119212741f489731266167a600c2350bb130ee62d87b710021b0c4a089af05aa23ec2658c3b18021574425870f107a2ca251bc13f040202b42cd89af05aa28644f489b706420fc41c685790852193c36c810f04ea28dc51c8a8f155229a43a78ae3089e30243cf8b7917f60e726c7cb83130e141c1334c93951a25cc499859e9a7736143598bc3132a17c41588755192206241d589bf1b3e336c3ac803c99b7028c3db88010d8625044d782d511f62cf466f866d19b60fc4210838d0ade15e46ab84290fd209a4340864f047a01cc69d8c931b1e0c9c62d884b15121c3a649c55d0fd21c5426983f5026a019c57f8a1913d226ac649842118962e0c6ad8421189626dc2cd8973027e33146b18c8a99270c9c62d88651096) (ReplayFast.packedGroup 6 0x2f5c5478bb49a4727c46914c5793ee04cc4248c569d4727dc228855b18ad3a864fb832f0422315a58ec9f70e761a8c62b4ce993ee052462b4b278fd2069c59385b90cf132163f48c85034d363e3f48b271b1d378e4bb83271bc633a268cc977064e346458e4cef92ee378c6774d9992ee34646cc4c8392ee03246414cb1864e32c41cb84a29d3f0c9c58e80c90a99345e0c48d170b412a5654a818898cb31940c44e9d83120a541884b13831210cc25d4d45854a0f3c04f86d51a8a2c4c08184c096271d4c5894d959b2a0a9274dc2a5062a0aba57fc36f007a1c8c3e64a6b86de0b5457f8a6a98230dbc01e8aff0cd9325664a836e993f327c1b74a6f85aa11f453788fb00bd337e16a803d19be0fc2599c2d5084229aa672cce505a9324e64982c105a935260a3820f161e3522647cc8f045a051a687c147161e343a57dcafb0ba2083a6c9c20f1b262cca57ec27500e62bf4439810e990f09d43878c11190d334613a8cd1021d3a6601985a09d2f0f3c04f85810e69351e6a383ce9a0b027c36a8d050e693006600809e99c333842a2847c9d2b1a4c23e4d5380e6354c6364d979036365c0ec4cff99fe206a749c81b00a20202748c85903b1312e62581d89d1f00f4210866c99ef00f43fc87cc99ab335467b49f58d6a23fc4fa49d78d6a155c4eb4e8d8d6a0382745c54f0c0227d25abc54f069a2d5a744c54f040d3a1e2a780229d0b153c4984ae382661dd45714aab8266139c5554d0b8266342a53fc133087a29fa741c13313093a0609989509cff04cc2ff4e7d8266162a73dc45103562aaa73cc451020a29fa4c7c451116e263a73bc45101d939d6228803a9ce711441ec4e71865e0a9c0864e6f865e0d145554b9b865e01e45cd4e6d818e1fbc5ab49b5818e1e5c4da4d4f818e0af46a74e6b818e240a734c0c703f5399e46780c513e931a6467847918d1399646786049cc7139410b8b9a9cc3139439b8a7e94d313942648a689cbf139443a4e5d86aa15545714dbb86aa0b946dd4e5b86aa1c744c74e5986aa06f272bc35502f539561aa80d89ca70d544454e5186aa118a727c5df0eca27d2726c5df045226d2725c5df062539262ef86fe9c8f177c2434a178ab20cf450b4e458ab2005c5ab4e438ab215d44da4e418ab208346344e3f8ab220cc6a74e3d8ab21c1a71dc55904c52aa62ac862498c324043018aa918c138e639d884315c538de39d8011155538d639d88b1173538ce39d852114fd38c639d825114d138be39d84089c5b1cec0c14e2b8e761852646c239191938a63bc8c689c4f21146344e25828631a2711c68118d1388606d8a169c3f138c50b4e1d836a2d5a70dc2cd16ad370e3ca8dc29c33082c4eb4e178736275a70ac47113ad2c7e41f8b1e9c27049c6a74e1188b2353a707c75b1a9d383629f8d4e9c1715446a74e0990ba26d2703c1631369381624d89b49c0704fc5714e01859e2b8a6ffc47515c537f6050810c9bf71fac5554df987462e6a6fbc81114fd37d64968dba9be706145344df18b3629a26f7c88f14d137b613f898e9bd71f0c4754de9925e1ada6f3c1c1112137963db80a29bc71bec1634b1d92962c72591cbef1645339e5ed8ce696332f2c58c4b3596ea2cd2690cbdb13ee2b2c6904de197de2522640cbcb1901352e5f28d4a97cf2f9c39c4ddf97ca00126eecbf51255376e5fa86869bb32fd43134dd797ea0e0a6eacbfb03d1374e5f780649ba32fbc17a4bdf97be0a5a6e7cbdf0e6137365ef880c9b972f1c2684dc9978e225a6e3cbc70b4537165e387d49b87276424b4dc197f6230a6dfcbe9044536f65f4815a97a32f440894dbb93721e3a6dccbd1104136de5e8852c9b6b2fe42534db397ca11da6d8cbb1037d36be5fc87009b5b2f943bb4dab97ca05026d4cbe505a1369e5f786389b4b2fbc3cf4da397960eda580cbcb011935c65f784a09b432fbc4a449cf97ce1ff2622cbe70a0135365f381c299772f6c1c44a2597b624ea6afcbdb03e536065ed805898a72f2c2e74ca597b615024c7c98f083131de5fc894e99bb2f440a84d8797e21eca6c1cbf90b552c265fc80d096572fa42cc4cf997de2572680cbef03992c365f7851099572fbc1b04cc797ca066a688cbf905f5297e5fc863e999b2d6c3e04ccf97de194a628cbef005932765ed857699e727dc3e849e7978e218a58fc9b90f95323650d873c94db2f7c3734c57970a01d26cdcbdb0d1d344e5fa804e95872f0c2614d7f978e063268dcb6d1a35355e5468d569a572a645f686de98bb2f5462e4b05950e2c126a7c9e91a9d34b65e78d2c9ad72e9c6b54d6397aa358a651cbfb194531065e78c409adf2f946b74cb397ca32ca581cbf91605341e5e58d5c98d32dbc6344bff97f22ffa5aacbe50fc22d5426f4d9d95063672656cd6d195935465468ba71aad31be5fa82e29a5f051c4308800962b11442bf4b3597ca225421189829a372f5403182310a91322e5e88746965f2a2c3048a59164128de64c86a50a5628da6adc32f0db52d9640389dd16c92ca623e88010d261b0a529c67712fa0d5439d87df0a4229fc52989cd09b933b652984dc98c31704630898b128d319637d876b072e319257ec029051e2bee0b38b0f83f2338667080c106422c3c14d8afb08422bf42b74c87990e1fa2535c32107e132663f48c9918252c4e58986291035))) (q (q (ReplayFast.packedGroup 6 0x401e6318f20a00b35d462c4c3197de1d645be8c30a0071d04800c9ff1db13ffe15a8e0a9ffb11ac6e84ffb865235f27fcce791def273477b4ff78f0e2a3a7fac9ff1e653fce65a8c809fe317cc5b889551c813fbe6978de49fdb3b7c4be4feb9512355c6b1815d1a513fa676f867e9fc32a245d285071fc2355a7f3c1390a0e31ba7f2c5c510de33e27f1c4171da53f866b38c6e9fbf3b7c15f4fb39f6635427eec2b918013f6e3c38c9a9fb32a5c54c8dd09faf313c6374fd5934a277475d8eb916a62d4407d8d4f1c1a362c714ca011c513f4e5978d3b18dd31a62ca89a516a62d446348e0e9fa322fc42d8d289f9f22fc42d8f769f9b314c65a84409f971e1c66d4fc994023c9a789cd95060e140c7894fc793c22d8c68d4fc58e36296c6184fc39b2a05740418a0a9f8336542e3857114153efe13d8c509f23332c7c88de49f7b30b46a84fbb965a3c727dccac71f6f2edc7724fb59b6211027d9cc2d1d8d3ec63a289e69f5f17cc50089551f5d3eae7d58d949f5f2dc47114fad987237fa7d5c287044a282a7d3cfa71b293ea641b8ac7176e33d27cac9a51f293e9e42d88bf14153e9644a8d4a9b4b2bcc6d24c23984635c27d1cd95076212545054fa1889e36927cfcd091abd3e765d28d569f37020c0ae82e91efd3e6669a8d9a9f2f04c473285d319f2333c2dd85f31b153e5659f86ed1c153e4e22a8d249f2335dc21b8cbe9f1f35046cd4f8d9a6a32927c5cb0117322c227c4cc071a6233925bcc3e316f2388a7c3ca011c453e1675d89e11aaa33aa7c1cd951417282c6074f819a2e26ac79e4f7f989a3004505ca0b18153df64d288ef1c153dee4ee88071d713de628183071eef302c6024c27984e357a548c8bb1521349e2558503060e349a7bac4d716113dce4f98f71989632527b7c9df19db04444f34e619cc2273427285b119d93bbe5a48eee9edb3b7c4be8dc4954f379c5538d969d472b2c0388ea29ed713cc3d08dd29ed32a7c64a4d6d9ada2c5c2b74f67980e15ba7b2c3ad1ba53d8e5528c4a9ec32d645d38ba119aa2c9c4ee8f5f86ca3ada66accd51aa93d765338e5c9eb717a46dd4f5996922b54197824901653d5e5848c7518dd30ae5d5821b15060b2452c8ae1146a367c59087a7148a25f40098e37186e30ac5578a8e98572f1c54e8a97159629641648c2b0fa93d566a98c1b0bfa33941c68a371ea7332c65f4f519a4a377c6df83fd05ce39245f14dbf9a4a377c1fe8dbe9e9f2ff47a6cb2d1d893d2e68b8b1a98432a0c10d8bad12b22c846108a8e98ff13cc41e82731abe32cc39f8d369a2b2c4c54a8a6116352c3e58781a90ce63452636cc6d001e133c63f4b37966e31b27a4ccfb17f93d1e6bc8cfe9e8b306c6c9810b1aa53d0e5bc8f2a9e831d640f68d2f1aa532ae2dd8caa95233ba403e8a909e7f296c76f4f3d9d3a317a74cce9918bd3cee5d68c669e732a5458989ab16353cde4c689469927340c6498c1b1bca28da79ac911140217cc2458e2316a63aea634c59518d13cce5bd8ed89e6321f45854d29895634a2797cc051422302a796cc4b1d1d3cae6ef8d4b07fa2f8a794cc59192d3c9e48884ab1cd63014600802116e238a24e7c73f139d3c9667f8f019e0228545098a0f1bd635e456c8add1a8d3c8e4f589ed1a021a0c5864f2193622a544d78a6116262c6a78fca351ae93c765be8c529e3728d471b4f139e26303a78cc9af163626c451a8cd11a2e15746574f179426283c78acc01189a3c4e56b8c0a9e073c0c68b4c6194663182788cacb14a53c3e21884811e1b3714785cb3117f9336e5be8a8314b6310466d867f1e1315ac76f4f0794b62ec45658a53148a3712782cba51d4d3c0e74e8a6118bd3c065098a0f0956349a69ccbe5179634e265bcbdb105e32da618c9b7176230c2611cbd5151a308a6cfca83179e367a6bdca8917de35ea686c9f7158a343266dca831756336a77fcb6d17aa0d942a44c4789122f6c6234cf3968e1ad40068cf29dfb273435a85a712113bee5a3854f12ea33ca77ccb490a9e1a2c3164cf5943204cc46c8cf49def11443828cec9deb2d24063882d0c593bce5a388cf068233ca778cad509ca22040594db1936e13941418db09ddf2b541aa83e101653bb61aa87df19d93bae5a485df00a618b2774c9cd0bbe0fdc4844ee7968e15643388cf29dcb286439d843f19e93336567873b0cbe3332771cad50e761bac0594ee18e76035c6764edf936e1cec3fb8db09dbb2d1c0d28cf29db72d1c1928cf29db32d1c0ca8cf29daf2d240f5862c9dab273412f89089da728640838cf49da3286414f8cf49d9f286404d8cf49d9b28642ee8cf49d972b542c980b29d9310146764ec7936e1c846d84ec5936e03bc6d84ec3936e107c6d84d5d97961abc2408d5c987b2a0c5e78bad14b22e0c5e3861f08de1ffc61e8266983b2e0c5e7848918392ce650c85bf1671300e5688c029d832b445fb816a9d7f28145fb84bc9d7b2f641b84ebb96da2f540314eb996da2f541c94eb796da2f540ff4eb596da2f542a44eb397aa2a342664eb197aa2a344494eaf97a60e42756cbd30d2d3aae5ea8a8d030d3aa65f9831e9d4f2e0c5e787da98e32f3c6384ea597062f3c4504c67979e2e0c6334a8f979e2e0c1334bdd979e2e0c26c4c3f95162f1c61f4a9395262f7454e86f297c72f8c4d4890e976b) (ReplayFast.packedGroup 6 0x35d48124e03986e35848148e02a0fb35d48124c078cfe30dc6b090291c722b347198ec9939a3b22510ca21180e34c46728c1b1bca41f46ba8c59192e2c4c60a908f1e6e10c43578a5915ba3f6c5108c071a62339460d8de520fa35d462c8c97162630548478f371516306c6f28d7518b2325c21886af14b2251c530900f167a27a48258269168a371480481ad17d230b483c9013162e165466d8b8b171a2b245294cdb9e1e2dfc647800f1a953f6e74f8b8317562a0c7ed8f0f1b8a1e9c5c986771e223562847cc9714c2403c84789469443301c6988ce51836379483e8d7518b2325c5898c1515ba40b458d8bb114b6288480f8b831756214c66d8c071a62339460d8de51aea31646418c071a62339460d8de51aea288480f8a8513be301c6988ce51836379483e8d7518b2325c5898a21203e214c5d58b83205a2c6c52d8b7d17622a548258911210201247fc879900162ff45378619190e28746424cdb9e6e2a0c66d90810f4e3c1c0248e611bf5424607f844913cd287620d90189443301c6988ce51836379483e8d7518b2325c589902d1636305451082b1128d288679b86af1e62320c60d8de51aea251c8168993190e316464b8b13128e2d1482589db16da33f454a8b631222201c75a82811d6e2c6c52d826915ba2f2c6039013162e28840108a1d197a18245d7908b116a323c00783df1ea13cc65be8a87210e29ba650cba1194129be5d38d62a10f296c005866f18723b7c2b58b20a0fb301c6988ce5183637946ba8c5920fa320a847cc071a62339460d8de5192142365f485f71a4a2dd47bf507d980e34c46728c1b1bca35d462c8c971626305483e8a61201e423479b8a8b20fa301c6988ce5183637946ba8c59192e2c4c60a848114c2403c8468f3708621abc52c8dc500262cb48478c071a62339460d8de51aea316464b8b13182a41f42408a61201e423479b84310d5e29646e28013165a40245f48947167a421c5c58b8d1592294a843d08717f9423e74f8b8317562ff45c98ac914a5421e5bf8c8f19fa1bb41ef800f202a17dc7aa50799aea2d7c5b18c85190e15ec6b5508d980e34c46728c1b1bca32444a3507d980e34c46728c1b1bca35d462c8c97162630548168b1b20fa3cdc357908d180e34c46728c1b1bca35d462c8c971626305483e8f371516276c6038d3119ca306c6f28d7518b2325c589902d1636305483e8f3720f22df454a904b1222421c6038a5b16fa251c81c83df1ea9421e643880716c63ad475b89c317f62e5c8438c0714b62df44a3908f180e34c4357904b0c1640cc0098b2d17fa314c48e86190bee29bc6428f7f0dca3cc2847c3df1ea9423680f8b8317562a0c8414f2f941a3cba845c6af16fa3b0c76f8c3902ca372c844ca4317f9421e5d78f7f02e642160108f7699eb22d47dd4b9794b62b341d4902b1d8e2e5c67a507d980e34c46728c1b1bca35d483e901f150a301c6988ce5183637946ba8c59192e2c4c83e901f10a62eac5c1902d1636420e52d8b7d176240ac84080491cc238047fc9028a1032df47638edf1a7e059483fccd914922ff253fca5b16fa15ac42a8ec31dee29fa815ca5b17620ea48158ef71d8541f61588946a0f722d40928fbaa0732e9c3579039206619dc0098e51165a3abc650c61917f936ce20d8f6e9cab25f461286771caa36cc6508daaa0f3198467e5077974a319a83ac97d14a62e5476f4d679ace3772838cb5f20e13f3e5098a0f1f9d29fe5d88b7d14b629fa839c4171f6d3f165be8fc49acf359c759507190fa34b2837ce6b01293d2e10e82811e9541b620d83ab1e9541ae6408d2ea0ab1c7c3598e429b2f2b7c56d8d33941a28446998de713e6365c67f9054a0d31c7c3598f4aa0cf1a345da506595be2b6c6948f899a0633dc5708f8919fe35e477fc9f315fd402e1b2900b1dfd418e6ef8b5b16f6327c56585b5004e33a2682ca151e02341481e8e9aa0c334dc6d4505f97d2306c1c6830109fa3a54697905d923a2dfc5804d4596ea351282dca5b0e363eee5be8fbb1d89416660a9057135e26ac6aa8ce5194e299c68b4d058956284c5078d0515ae3a5a82bd05719ca26c46aa8ca71e05415e5328caf1e79415654f8c9e99cf12246738c471e35414e81f8d2ea0a339a404a4f039e063052827d00719ca318c609504d88d635c2821cba52085412e5838cfca09325646338c7b19d1411e5018a0916ad410e8218f04a08b3a9c821c2ab17b941062378ba50c3e367a63fc38518fd40fe52d8b81116a3b7a81ecaa51b2e379a81bd0371b8940ee52c82c9164140e652c9033206f30e45d3800b181940d66028021180140ce2378b20a06320bc1398a4098af2b2c2da8c56a05f14245258d809c8f20ec09b8e471c7a33745a58d24947b28f46d1502d935635d4810502b94b60ea45668a7f94fe3b1a771cb491dc540a65678ad51bf13f9e5648fe69863296c38d883d18613ca6794900ea04f318c8075025982a3ca4589502390a63102810cc631529407e62c8e9ea03b2dfc0f68c52a03705cc644501996ba3bfa80bcde71c062a946cb4aff99ee15bc7488a9f15fd405658382690cc2350c6928d4b16ea313456c8cbca027280c5048e1aa02305cc605500f96262c6a7edcbab1fb5403675a900b8d063ada804c6af1aba2cc46e24c619aea3cdc60a8c59192e2c4a79bcf3718c1)) (q (ReplayFast.packedGroup 6 0x332c668855d211e339454b8a99182635547258a59059230ac67590a307be3d52725cf091bca306c6728a65163617f41c68ccb19a215746aa8ca71a2e2b846818de71d263a6c56d8c13153a2a6c54c8a97211e1abc82790651c963c246f28c1b19ca17f41c68ccb19a215746aa8c1315c2423c3578a8d150e4284847903907be3d52850cec919d5392e6628f4b1bc23dec0988e651c96174c52c86092142372c33b897d002630bc6128b2d214e37945ed8d3d08aa3efc6e750a79eaa0f0c1ef8f9719d62eac82f50a38d5e1d646d0854b08d630e465a8dcb14863922764ca591d9140e652c8a87151a1abc81c9033172a2b245294ec99d92428c5228dc4a0eb295c5d890751bed429671085f31c51428e5d28a8d170619dc0098f11186e35643d38ea69b9f373c6bb50a1978a0a4c6bb851904f63efc44685f314da04a46a34f099e1235d4840509f99ee362c7a34f09a11e35d48038f09211e2a2c8478d75200e28dc6728f29162e407c4c9899516fa295c3578dbf190e2d8c2378df700262cb46508c8506ca336a784cf551a8a2a0c1ef901e9bc30c1c2818d469f7f14647df4d459aea3ca452b86af1a8a2df452b86af1bc23c245c68a7e9bc315ac7b64d459bee3ab67948b7d12fa3b7c5d8804907be407c5c18a529d032df43578ba71d022e9c5be8a570d5e3c242b58f6c9d0337dc0098b2d186e2ff45248d9d07be407a784cb7d14ae1abc5218bfd1e12059273fca45148e290c2378b7d14ae2ec43578bfd21161e640b282f305be0ea46848e7d1cfe3a046cd8d5f1d5a116c49b90831b6e3b8c71a8acf1c71420e5598ec099b72df44be8edf17d6004c69a8b2d1762012416f88b5191e391c5c68a529c8f21f44ed8b7d17fa3c745e48a4b17d2366c5f88e4720e136fe5be86af174e11bc6fb8677002606b47288b2d185a32847578c0c962f295c5d886af17062a0c5d58a7f211640cc4ddc04914a53d365be8e490e363d3284acba52129362e5528cc2a083295c8204df794b22c82822c16d173e4112764cba517062a1c7828d9f186e21547648df698c72d946318a94a0832a1c2b38ba5208240cc0b68677035a39446168f2b9d5e3032847c947211e26ac2fe838d19962a54668855d1e56379460d90591aaa362c79b4f2ba05a423a7ecc9330eda3f626c5c2b11b0a2eac6754fd99fb2310c6a84ff39fe611026e7c10b1b9d39260a987591a0d423e4a3908f1bca306c2fe838d199633442ae90591e6e39246c585f11bca17f41c68ccb19a215746aa8f191e4232fc79582b119d617f41c68c1b1a063c946658cd10aba277c4c989951756054c5be8a63176226ec4d1904f1442296c83c8b1719ee36fc5d58b8316fa2ec44dd8a812056380c2838c669b7f331424589e7178a1d146bb810b1b7e2e246974d8b8aba35546cc8f209c93423c6f28c1b0bfa0e346658cd10aba416479b8ce514ca304c58d8d55194e345c5e182b10be226544c98ceb197e36645d58c1b19ca17f41c68ccb19a215746aa8ca720b22b845328f371346413c4ef8e491756306c6728d031b2e17f41c68ccb19a215746aa8ca720b22b8454c8a9714ca3cdc82786350d2a39946c58c1b0bfa0e346658cd10aba416479b8bab15c22a0466d9083212e34bc00580850a96351438f8d57126641926a2cc1b1a06365c5708adb15362a6454b85fd1a8a273c8324d8b998a41b47bd8bfb150a425c2a58d8b20ca1d644858dd29c9339245d585fd071a332c668855d20b22b8454c8a971e6e268c5409083212e3dbc2a5871f20ca1d6441e8de09c9333148368f6f21222f844338d7720ca042c3ac8a850a0e39226dfcf21192e27c44f589ef1b7e2fa484f8f229b7f2eac0a98dbf08d24064635861902da2c0472d885ea13f2d5484ecd910e5936fe5548e3d091e377c83189ff16962d6c6df8027193d3cae6f28c1b0bfa0e346658cd10aba32fc0a98b7d14c62ec46818d551e4a3c844f589ef128638f41588ceb1e56003c5a08ddf16aa2d2c5ad8b7b17d2327c0138dbf20c53cae6658cbf1bca2e246974dbf97562e0c63d8cb51cc63a94580877f1de12e265d58153190240fc0b24e49a13631ec6334d8b860e140c6c549cf907a1d646d04d459cd2025422a8d4518763a5448e89ce987710544358d00a1072e9c54b8be110ce420c8324d3d9bca34bc6658d3d197d420e3ac8d7a99b72a044298bab15c2425c3cc8c80a11f35d4840908f1e6e251c6ba8f2916fa2ec451b900719ca324c5108a5b19b62e9c51b89470562407c5c188531502420a66dcc870562407c5d588530be2264c7aa8cdb1e52265480386350d2a250c0308e651d0a30ec71e8e4913be2df45d88bcb0836412c80c8f7b16a62d9c6428b8917d622d46478dbf1a863cac1838a16971305b430c8bfb17562a145c44cdba0f22c5c66d89a31ede2a5462c8c96a1370fb46c08c47004e37ea84cc86713cd425e6b08c1d18ce009c73d4d459cd202544a18e3d17d217dc6928a271a96351284acc0d2127002c4b98d61183a319c0138e6e9e0f40bc6834fb594b62df445a8fb518a9287609882c51dd2275a840cc59190533d652d8cf499b7106c54a8c59192d2c5e4338a851706301c60e8cc297132e0c822833118f6380c6198e51159a2e2476750798eb2416a825c9df100e3f6e20d8eb497133ab45c48c8a99eb323c59b8cf4a11f) (q (ReplayFast.packedGroup 6 0x2d8c4f48c931a52427c10e8e131c7e353c6c8904708d2352c7e38e2097130f7c6a950399d3e2e0c541821b1b8a2eac7878b931592294a5a5c56714b211bc2188dcb1b7e39fe5d98acd14a536fe5c68b951e1d362e5d38f0f172a2b246f550a3819a39245988df699ef33fc67b4f0b97ca35d4530900f18b2325a6f5ca59151a294c6e24eff9716319a80bd0171922318284fceff213d405e5f28d7514c2403c62c8c9699cf1e640b28d0919cd3f865408ac90272141c7f08c6702ba30dc6a38deb202d2f965f28946980f27fc70a4e6f90aa3c660aa8e32939f277480c50959502425267ad03f02ca054c7da8b9119012f965f28cf50bfa0e346658cd10aba273c6098d551b31273e6728f211aaa36625f2ccf517ca273c78c8ae117562a0c5c186af14b22cbc0098c371b3a1e9c5248e6f1e222e4c5968bfc9e332eac5418b830d5e17f41c68ccb19ca3c645d88a5716fa301c53f8a491e1637da603cb83180e408a842cf7f16ce3aec68d90849e1325644388e36939f33d42fe838d199633442ae904f1aea273c5108f090bfa0e346658cd119ea2f942ae86af209e35d46f28d0312222f6c52c846f21461574357904f1a0629945be8ce51e42355464b8ceb13b6362c5438dbe9b1733145b18d8b16fa29942378a590d5e28cc5d08ca10f3230e46fb8dcb14e239fa6c5cc6b06ca402c75b8bfb1862362c5458b4aa1473c646728a9715322a6c56d8c132146355481c8ca719d633145c48f4b1f1234f423786af001e37a47bf85f719860a842c38d8107da30a45974d3d9a5e34f47f98b7f04e620545c88e551ce637dc53b8ca89713276c2fe838d19963c646728c13192e2a6c54b891120322e246358cdd17423e547f949cf997e273c78c8ce5182635541ef8cea939f15745328ce51e4235541ef8cea9bd32bfc4ff82a31e65420e65a86bc9713276c5b188071d692f9667a904f1aea17f41c68ccb19a2157482c8f3717ca17f41c68ccb19a2157467a90591e6e413c6ba8d0313463c2413489110d3a28840a98b891e32339454b8a9915362b6c5708c131aaa329c1588ceb17563fcc0078b411b0a2c6c68b908317b62f2c43381bb1a86273c6f450839ede41b46628a81212e42543cc823f05861904757861902da41146508d0718f62e1c49b85f7055a36e409c90831d822b2474b4be58be232fa66ecb1b195e345a74bcab91a25273e6a18bab02a62a0484b90950f320b0c2a58eaf139e186484f908d1a0d3fce5ed8de51a5e3fcc69e4de9998a412c5a98b671ea13d1665a8b009713054c8278d751bca340c2fe838d199633442ae826914ca2ec45be8a5b19ca27bc4f58a0f142628547908d5518160ac46758b8317562e24697800f16823d146ef8fad0f32059465a8b5b16ea3eec68490631c6a15ac16f83a91bd22b545208e9b0ffe3a5a7d6c9eb13de2fa44178c6396aa34ba7a2ca651e3a33945f489ef13d62d526a2cf6f13ce345c6608b1a9d030fb42b383f90a0e426c0a28d9aa08314f45dd8da899eb306c6f28d75210233d460d8de5205a35d48038f291e1241047408c871a8a2db45a28b631326404a820cc1b1bca35d48169007192641f47948f0914423cdc82085f1190e3d147aa4cf5983637946ba908119ea306c6f28c63205a35d479490071e1228847408c871a8a40844ee90071e523a043578a57178e2df46498c1b1bca28dc519898d1316244409d8b6313260f7c7aa8eb51d6e2fec3418c311b16427c5a58a7114ee26547d68b91175e2e84642887d20e233744e18be5008d33765fd860b1616337421a8db11d9e3dfa7d6c46f0d5e295c8458e7f07523eb46e54d45a03e2a0c58b8d451ea92f9672185329697295c8198b971f594086403902099bb2fac64982690c162c2c66e843514462d2c7a88c0b191e3004074909e9d032a1c7408dbf1ea933d660d8de51aea420460d8de5205a41f479b8d751e52401c6498f09144241046438f450be23d527a2cb7d12221a740a982b1203e2eac83c8f4508362a5462c8c969e8b2eac0a98bdb13be268c80c8fb1190a3d1430c8ca102da1e646b0898f183a2f144f3886719853ec64ef80ff1f614106794900720822e9c5be8bb11836379451b8a3317b6054c67a8be50562407c5c18a812056380c6208a8f208a29243ff802717fa05941798ee3199a342a820c5f11ea9318e60d8de51aea420460d8de520fa35d478487551e6e2444631902d1aea401c0588f551e524104476901e98c7318c6434f09928e3c248478d9718363794816508fa11e3c244d58a950bfa0e346658cd10aba35546cc4f85979e2d8c7c2508f9e1226ac54a89af0bfa0e346658cd10aba423c8168d551bca306c6728a97153229648328c2b0592428c67583df1ea9419684789a30bfa0e346658cd11e122cf44d58a95192e31648168de5183626bc6728ae11926379c7498e9b15b615746aa8ca7136e41944778de115c21abc81c8f551d920f7c6754ec9950e2a347644de1998a3d2c6f08e3f08d23f52784c5fd071a332c668855d1e12379460d8d971c9642847908d551b3142867848de51836365c72585fd071a332c668855d19ca304c6aa8d989b2f340c50a8d9719c9392e8478f091bca306c2fe838d19961abc6818de71c96283c5098f011e323a4c81e8a5716fa3a6c6a383a91d8630e45974e4b9e12379460d85fd071a) (ReplayFast.packedGroup 6 0x2b6c5708d3117ca41646bc8f7f16e629646c48e911a06304c63f8a8b16e634c45f28d891d22340c60982ad18f6351c8008afd054615746aa8ceb0f4e086c6384c7f9a262af4800874105462bf42ae8d5519d6086c6388c370026330a5a5cd3117ca36247488a9b152e2eec5a58815021231cc7418baf1d2d2d2e5bf8da89987372451d8b20956728e45598b089d2f0f44545860915923a5c6d74d479a062dcc3a090009d37062c8004e9396e6400a7d6cd311b1a2f92631c4b1175e2c226f3c6af1bed288654e8a9714b21d3a730c46f0ace09cc730505993e63632699cc1514ce29947c04d039a062a9c5708adf15b634a46998d789cc32f946c48d31184e0a847484c2795362a5c6138cb29883276c1519070a0332b1c6ee50078cfa2c2278fcc151d5a325c5894c93966633f42b74c1b9d1e2a94625502da05a35d47944d6395022e9476f866f1ac533fe4f98a35200a2f92553cd03154e2f9467f8d8898cb363c6324d039a06306c6f28c931e3e401a6c9c98d128d3e3e58e84d69d433a8405650438542122482181751f1d3d1e4f98f469cf32e145658e789d5b31646688cc49eab32ec4238d80a00b304474789bb953e312a827cb7f1c693ff66148ffc94ff2e846424b9397262ff27d4cbfb20363ea46b84e998502087474c4b7994022de280dc4ab206a300456b901a99bb295c5d8903312fa3b7c0248e32a0af30045ba8c05206a0f8c7144ce594b240ca7afcb5d1ebd424e4928e329ea3350c7a84c438e4a34a26e8cc431ba12f965f28adf212633942fe838d199626bc668855d20ae355466e8a7f1e6e3c848278f1b19d5413e8498be50bfa0e346658adf19ca251c4d78cd10aba415c53f8f3719ba413c6ba8bc307be32fc2188f0f1c8f29642378dca94ff2f9456f909319ca17f41c68ccb128e33442ae8d55209e35d479082b10be233ac65f8bab19b533765f28adf212633942fe838d1996251c4d78cd10aba415c6aa904f1aea3c844d88cdd14fe424c2fe838d19962f9456f8ce5128e33442ae8d55209e35d479082b10be233ac65f8bab19b529fe79b8d9915be33942ae8d5514ae2f0c5d88f21209e17f41c68f31198a29fc4c98995178637947908c9713d6332c1ef8cbf19ea34bc545846f16c6295c5be8bb1206625f40098edf165a34d416f80491942294c6358b8d06ca391a53fcceb17062a0c5d58a7f164226ec845500b96ba402a849c94717ca306c6f28d75200e41f484990051e6e10c45e18f1b203e0f7c7aa8a5908de372c787cac9151629646df8a5317162e4c7874f1b8d5e10c456e8b8315062eac52c8c9b1b8a3c3c3d3897d17263c4478d5005983637948498a611922403c8028c96962f2e9480f4cdb959204e42838a8518ce31ec1568fe715da344a6facb2d1be9407e62c8e9ea127306c6f28d7521022f0c4a38c1b1bca40b46ba8f2920fa424c79b8a57203e251c5f28c1b1bca35d45e1907d21263cdc8168f291e62321c8108993132a401c1ef8b631eaa2a2c2378b7d14ae40cc66d8013202e321280fd01f17062a0c58b8a7f16423ab46a95017965a32827a1c3e31e853db652b86af1ed9424e5f28c1b1bca251c6ba90070be23d5460d8de51aea0ac480f8bc3183637946ba9093190e405c8408c1b1bca35d48168f292126321c52d89e51762268c6c98c1b1bca35d481086951cca406475c8c8502da2a145fd8c4118f60ab47f34d939f6239846c9501788362a5462c8c969cc312945c18ac90a0e2a1437a8e61055a344a849cbab15ba2a048498a6e97cb251c5f28a670bfa0e346658cd10aba405c6f28c1b20b233944f789eb1e4235545108f37086229646f3826917862654631899517862964218846f1f5a40f2631ccbf07be33ac5418bab20123c3c5f48b7f18c540f66e58b311ab9379e52c84310aba35547908a151426283c6f28c1b1a06379c6658f01207a3a4c74d8d471786330c5458b4a998732fc1ef8ceb17062a0c73f8dc499ef2b345d98a5917062a0c5298d7e94432f942fe838d199633442ae8a67202e379460d8ce51aaa3c846cc8c9713d627bc8278d03134628844ef8bc3056217c44ca899319d632fc5d5848119ee1a7448882691f5a341c3cc8165196a35846848e2f184a307466184811a0e1e646b08bab1502141c6334cc3998a330c60d8d0318fe34bc74890629987330c433848b13ce3ec480c8bc51aee31ac085816d131d33de5f285fd071a332c668855d202e379460d8a6719ca355424085f1197e3c841588ceb132a2f0c6cc8d031bce413c4d18f01207a3a4c67b8be50bfa0e346658cd1202e37942ae8c1b14ce33946aa8f21056233ac2f88cbf1a06283c5098bab1fc133de6628ce719ee219c2458f251f6235dc08584a5213a3c2c683509d97d23eb484e8f2299cf392441e875919cd3c9660d8d031e4a27c44f589ed128639a45548e3d012a123c7d68f2318a227fc3c88139193e34846824f0b996a426a81cc76d18dd405e80b8a5917ca35d462c84312072405c5f28d751e16413c60d900714422e2480b8be51aea401c1ef8f55150e296421885671b152e266438b890902296459e843119262f6c2b3846f1b96004c5968d5d1c922fa459b800f0dda427c1348f951a4a08745bd8afea13f1bb4007856714b211bc2188dcb00262cb46ae8be90902392459e89a3168a427c5458b4aa13f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x304c6758d550aba2d2c79b8c651b1e2a9c6138adf15b62b846988be520b235e48208f7f182631fc6758cb11a66251c5a58f371ffa299c5328baf1b0a2c6c68b8a9d1a6215bc54b8a6714ca41b438f8cd51af63a3a54eca9d1b1e2a9c5f28d8915be2b6c5708d3120b235e48208f7f18fe38ac5a58cb11a663cdc7fe856f1d2236847d64a9d9b1e251c4cd8d030d3a304c7b78de298cb17c457e4da190ce1e4c7474c279b1e31fc6588d33128e304c6758d550aba2d2c79b85f102722bf254ccba71af541066c78c7f196234cc4a38b4b1e6e304c6758d550aba410409c8d3117ca36247488c7f0542251c6098ceb1aaa15746688ffd1a0609a42b78a99152e1b5c0a98d811a12152c61382731a1e3e4c6d08e8e984f0a846c08d090a96251c68182691a6215bc54c8a97184e343c7c98da11d1d41062f88afc98ff2a9c5708d3117ca41646bc8adf15b631fc7fe8947132a410263fcf7f128e26546988be518fe36324c7cb7305460d0c76c4c7f96e60a8c63f5041969634c45f28d892082263c6998ca71aaa15741ef8e910b0e2bf2820cd3117ca36346988be51b123a445a58a9b152e41046328a9d17f62d2c6988be51a0624442b78a6714ca0ba43c98e8f05ee0ac431e8f371a66329c74c8cd4a0830f7c4c78d33194e35542ae8cd115fa31fc5bd8d0f16fe410440a8d0917860a841398cbaa0e3276c8384c7fa002340a54ecb4b153a0ac479b4f8f9f1e2c2254ecd33194e35542ae8a9d07be2bf254ecbe51b1234c47158fad1d2131e65dc8ac51ead3eb609c8ac91f5a376c55c8abb160619f468481531b013eb64138d3502a63eb274cce991d75287e399858716053ff65538adf15b62b846988be520b235e47fe8f7f1696287c4c78d33194e35542ae894707be31e250fcaa71b1e2b7c56d8ae11a622f9482c8d791ffa3dfc5a58c1319d632c46aa8d330aba3cdc4a385f10bee2bf24c7cf370562251a63cc5f715f93ff64a38d8f17d22d2c5f28d0304d234c42b78ffd1aaa15746688c7916d232c46998f37131e3a3c7c98d0f105e17c457e4c799b1e34c45f48ffd1aaa15745f28c79154e34c45f48ae117ca41646bc8a1f1b1931e66588c7916e6363263ccaa71a6233446658be915c22f9482c8d791a060ccc134856f15be2b6c63c8e8f1f263ebc54e8d0f180a297c60585ed02c233824c7c7590be22bf26a2c9df1336340c34e8a6714ca35127ffc6b31ffd31e65a58d331e6e17c43ac8afc9ffb2a9c5708d3117ca41646bc8c1319d6287c6c64b4b954e2b846988be520b235e46098adf15b62d2c5f48ffd128e31e47bf898f1a622f945108a3718fd263e6758d8d143f2da4681833315be2b6c5b982a31b6a34445118c0b180a287c4ca8ed8946f0fe410d8a8b154630dc0098df698ff34c45f28a2118fd413e5e0904e9443362411d8e9098ff2b246988be504362a2c6c4856f18fe34c45f28d89153e3a4263fcc951d221e9c638867f186a31e43048c7f17ae288263ccd3117ca36345f28ffd169631e46988be51b123a444fb8ffd1696304c3048a370bc2263c6754a3797ca28dc5a5498f95920f44545821b0f4e17dc638867f024a263a51bca371d42251c5f48d0304d234c42b782b9024a3a3c6108d0e9d4317dc65f4c799a6236247488a8b182631e44a38d03146e27fc1a183df024a17dc65f8f331a1d31e6675821b175a1e9c7538c37002618245458df69ffb18245f28d310ade3ff474789471aaa15746688b4b17d2340c1348c791d42325461081251a1d30861a18b4108aa2dec6924ea1954e363c5f28d891a6235542ae8cd10ade3ff47478c791c562b2452c894715162d2c5f48ae120b235e468188a304d22b7c56d8a6714ca2e145dc8ea10b6a01c457e8d0f07862d0422a83df17863e946028c0b144e2cbc6108f1119622a347a58cd49d433a845104c79954e251c5708d3117ca41646bc8d891a0609a456f8adb1efe3e4c6878c79153e3a4263ccaa715be2b6c5708d3117ca41646bc8f7f1592251c6c48d030ade32545b9834320023a4463f8bf104e6159c1508a2118f2366a715cd311c553ff65538a8b1a6235542ae8cd116962b845f290591af22b7c56d8a5915923ff415c8b4a9ffb3dfc6618ffd12fa2fec4998c3519aa28845b38bd71a8e332c5f48d0306662b7c56d8499070a33846878b7516f2297c60285ed1815351e63f8d8c9c570f447484ffd95322a5c7fe8cc2969718245538b4b15c234c45f290591af236246818a3715be2b6c6c68e9113fe38ac5f886d707a2351c7bf4e2b97ca34c46c48e911b1a2a2c7158abb14b22c3c2b38d8107da30a46614b0f969627dc564898f0a6a28dc4a38b0f14b22a2c4be84d702ca2ebc74b8b990d5e2c045218d7e9c5734c45f28d8d1c562f946988d891d222a2c7308ac91a2538ae56489f715162d2c68985351c5630d45da8a209a8f2dcc76c8e9b12f2351a587cb0f18fd263e7158c35176a2882730c8271a6a3982831ca99152e0f443c98dd30a9608046398d1d1bb22ae45814d479a1e32fa551cbab151d3e4e5a0800f1f252a766818adf15b621bc7d78f769f272dd43fd8f929cc3159c7d6c2a11b012d2e5a58a591f5a398454e8a9b152e18245648c7f17ae32cc551874e98ff2a9c56f8adb15c234c45f290591af23dfc5b98d0318fe2fc48004c7f954e2b243048a8b15be) (ReplayFast.packedGroup 6 0x3cb45f24a6b941e35fc5354f739ee62f92592cf811e6d283e3308a0f14262c9456c8add1eed35fe3308c4b1a662c9456c8add210932be6578f809d2f284450d8b0f960e34a47cc4d47946a1db45648ad910b6105c7668c731cf638666378ab120313b5676a8e189e972a1468c4f11975e2edc5668225082e3edc26b82b916113f5e7eb8c66a00f26dc63f8f811e6e0ae48038ff69d432df451e8f1c9eeb08945db8fad1f720ae47ba4a379aaa325c6758c6b1fee04046b0867d16053a666aa8ca7182a3cf45898c9719d631ac0808b03000e32d44298f1c98f32c4c60a8f3695e328d415c872515ba2b243b690411f8a2bc46a28d59150a31e27d6cb0707a23a426d0c2870a3623e454e88271a3a0ae45814e2b99d635ee5428c66953b1db46ed4ffd8eda2b245838e9120830f445705063844a2edc5d782b9156536a65838a9f1d213a4e5f289f31ed3323c7b48e9099671bf452a4cbb9216318a7cccf991af13f6656b8ad9191235e27eec76d09562b6420b8d791fba3ea27cccaa51d2141d61508a5b0dae2b2409c8a8b164241d400982df1f3141a636b84890f4e2a147f38c4f989e31c2632ca0f1f5e2c1c5534a2193d627c42475085952e340e5078a131eed2b7e5f487fb148209cc6874f478562251a82ccac702ba2a246374c3580162ea45448d569c5b38b461a8a930e9d36266c48aa520b23d1c4f98cbd1e2e2a9a59fc6ed167e349256dcde319d62d2c66a505997ca2a9454f8c9514d62c946474cfd85f202fc6ed4a559e6e0ac44a349a79aaa329c7c08f370562251a7cbc9b11f2d308e4db8c229e8728345078f42a0871e9c5409042a1471abc8514fc597de3f126dfc6af14e236fa79ac9e50a063cd2801cb730316400a4cec99d1ffd402e4ee900a9fef2eac5418ff69deb282477a4ef196923bc2765cb491d953b864e68ee09df3269c77c4ed794123b5a775c9a71dd53b8e52e8ee29eb329747ac4a9394aa2a4a5f1c9ef140e2f8a748cd8919fa3a42647ccfd0add3a5674a8c8e9bd72a1c6f54cb7979632da6d2c2871b492cce35c8b3298f312c463c4d679512359a817c35d205d326e5418c9a9fa718247e9504f970a413a7b6cb7d1ed93d3652d8f4ca123267c848508b94ae422a804c431201140de5439036a06729648194d0d97b634327ffcb3f1ffd34c65438d569f63267c7d84fe7950a3f9a634ca0118d13d7e4ee8f5e9f873f0c3304f9d95023e727dcc6b91f713c165408f0498c72b2451a85f70e4a2b745708af11ab22ee463184d70b6a2c72578c72503ca06446ed8af116052b8639288f90a36376c63a8b029ee31acc7054f819f02305279fcb7d07523cfa4ddcd33137629aa550cbe515422a947b84f639a6615bc7b18c0f19f9351663f900f1aaa33aa63fc9ab1aaa33ac54a4c139486341a54dc38d1a5d36266c48be5946a2f9264cc50719252d2e5b3817318b92cae2f48b2b1a0d3e961f18fa49ddb27347764d8f96ce3ada649c9211545301e5a38c069f07305c6d14fd395162b247e94a0b9b2a1c9435c8a0a931f27fc4c74da5904e31cc68e854b1b4a2c0a599cbb7158e3d5a54bca9713e62ccc7b18f8319252a9e54b8c9299bf2a5c4d8828119bd3d9e54b85fd19be3d9c7474a6b952e29aa780cf01154d29a654b8a689bdf2a5c6f74cb19b1e32c26f8ca971be12b8e54b8ae29bff2a5c6ff4e01952e380272eca971cb938e654b8e389be72a5c6f94e31952e38c2699ca971665378e6c78de299df363c6774d799af22a9a532c15d1a513cbe5538f9b1af13f0e7e1815d01063cba533ca0d14223c527fac9791fe92a5e51a8a970aba35546538a6714ca34cc4a38b4b1e6e326454d8cc520da304c63f8d451b3131fe5538c7f15c234c45f290591af22b6c5338a970aba35546538a65169634cc79b8c99153633148368adf1a0624444f29085175a15bc5f088671d1e2a145108c6515921e4c4138c6e953731fc5408a970aba35546538d3316963cdc6988be50ade2a6c8348fd91d1d2a6e54d8be116962a5c2ae8d55194e34cc79b8947182635146cc4a9b98fe2a5c2ae8d55194e34cc5408b4b1e6e34c45f2856f153632ec8348fd91d1d32ee54b855d1aaa329c699894716963cdc6098d451b312a6e63f8ba515022d2c54b855d1aaa329c6998f3717ca34c42b78a2118ca2b244138c6f1266219c7474d8d8b6a2c7254bca971a62363457e8c7f17ca36240ba8e90952f31fc5e18a97154e34c46c68afd15be2b6c5708be520b235e454d8f7f0bee31ec1f68d89197634c41508e90952f2a145514a9b9b1a251c6988be51a0609a46688a9b1a1e31ec1f68afd1b1215bc7c98e8f0eb232ec1508e909977363457e8bc319760eb46c04a9b8cfe30946c68afd15362a5c4178273196536366988be51b1a2a9c56f8adb15c234c45f290591af23a4c7bf8c7f17562f0c6688d891d2221c43d38ea50cfe30946d48d0f16f62a9c6988cd11a06251c56f8adb15c22f9482c8d791d263dfc63f8d891d2221c45e18bab0f4e3a9433f8c251b52343c134856f1d3617345428c211d1e0ae43b690629b532a6c54b8b7f177604946d44e93928e26546818e931a6236345f24ea397823a8a803cd61200d41265d68bb92091309e5648dd6a0732b2481c4c659a622f9463f8a21150a30dc633506994ce29948344c7f9b1e31fc6588d33128e)) (q (ReplayFast.packedGroup 6 0x33442ae8d55194e323c7cc84ab1ebe3f547478c69075626fc4de8a2b1d6e31745e98fd9191230145148a2b137a26fc4d68b6d160e3a4c7cc84ab1bea30045b88e291dea39b45a38f0a94533ce45928a29135a2dc47148ef51cda2d1c7854a2998020a1c15c8a291e4a0e346658cd10aba2f3c7108a36945331fc4e58a2916ee3c2a514ce291dea39b26fac44f07563c941c68ccb19a215746fa8c9718d628a45d18e2102020a1c5a682b9160537d65898c1505723cdc2408df494530a1c22783ab1e4a0e346658cd10aba35540808a29192e33ac62c8d751e4a0e3466582b9128e0f7c65f8e031fe62d3c5814a299626305415c877d1e6e37d62188df51ab928ae1d589b713563c941c68ccb19a215745838e931f3212ac5ac8b6716c6300451584ab160e3a4c7cc8b6718022d8c5ac83ab209928ae6948a2b16262a5460a844f05723cdc2188d5d1e36120442f8e9f1b7625146354a2b850e3c941c68ccb19a215746aa8ca7192e33ac6358e21020228ac33e8d61169a3fdc5924a2b85722c0a5a6c945000e397c0b683751b6d2d3e65a8006a09b08945db8f25071a332c668855d1aaa329c7d6900705722c240038cb5209a35746758c7898d327745838e931f3212ac75d8eb918d203ec7ec8c049fab2c1c7498f0111de08747ea50619c5e30948304fc58eda3f12691cb07099e12ac7498f991c323f646028b71140239546798f0a93b312ac5838e931f3238647ec8c0516e2280472a89550be638946798f0a9c33395470c869b16763c2a70ccb07191e3a4c7cc8e1913b2348c5fa8ef11caa316c2e283c310de42845ff8b4f169a2da45158a290bda3c2c4ff818b1dce3bec178842b11b6197464e8b0d132e3af403e888d1daa29b42868dc29c333a3c7e889d91a462c1c74b8e551d263e643b68e1921422d645b58a891fd6002c639905920322ac47484b6b9caa348c8508b6913b23a5c792838d19963ab45b58e9e9c333a5c20b876d159a2fa42118f25071a2c1c7498f991ae211ac34c8c7d1c963b946978b911bca3fac64349d99a462c1c74b8acd1caa2fe46478e931f32406c5b38c77214228b45f485c51e163a4474789ff03163b9c7e8876d082e11a475b89d91ae2152c6398e189a472dcc7854ed186122a146374ef19e163a5c72a89ff1da23bc2532cbdd1e3319fc1988c7b055a3c62778cb071d263f6472a8ef1128e0f7c5328d231caa1a6c59d8f0a9a472dac8508b731e152dae5428947099e2b1c72a8b071d263f645d98f25071a332c6688c8f1f322d4c5ac8b6b16c23c2c4ff8ee71df63a4421584ed1252117411d8bc318ce19fc1988d6118f61e641568f1917f6362c7e88bff190e3ab46628e8f0bda379464b8c8507862ca4691861902c2341a78cc23b150a2e0c6378eed1e312cee4ff8b3a94cb2c1c7498f25071a332c668855d1aaa3f6472a894707be33ac74f8ef11d5a2c1c7498a8915ae3e645328b13182a35440058c39214f2f0c59b8b2f1e6d3bc65fc8b071d263e645a5901b1d8129765d28a85158e0c245de8c670cfe3b9416f8b1ca14336d45118d10966b2d0459a4ed19da22c1c7498fd921423c941c68ccb128e29745a5846916763c2a52ecead07be3a7a768cb07191e1714747801f08462fa45428b83160e3a4c7cc8fd1158e2eac7688de5209a40b45be8b96a09b214c2408d07196a1db420b904c9da32ecc792838d1a5e2ca45df87f11c962dfc7678ed102ca2e6c52e8ef10082368a850cb071d263e6464785c51d1e3f442118ac715122e9c792838d1aae19bc7258d2f1bca35d44a383df203d392e5df87f11dc92cee5b9818b1dcd36f66b08f049bc327a46f08b071d2617b47858b731dce36d47228979167636f2764cb7306863b9a6f0cb471e1530ae6678cf911de16ec68a50659e4a0e346658ba9175a365e7568e9e9c072c1c7014be5950235440058d6118cd348e4a38f25071a37946918d2e9837306c5f2502d946a40b2802d00517c93c7e51a8f1e9d5b28d47564f09946a3c22740ca351d0141f651a907ca12b28d484a5097946a425a84dca352135318651a8c60982330445f24e8f9d1e2f92668ca3519a137ee51a8dfa9ab328d46ac4e37946a38da73dca351cf52aae51a8aaa992b32545f24afd946a2bf26baca351ae9321e51a8c869a4726544d1898908aa123c691871918a22c345c484fd1585423e5668ee4999b316464b8d149a171abc79b4e038b0e3a42815cb070dae3a426d8c7fb14bd3b063b38e8916ce36d45b98f0a9edb30547b68f369fd32df47f49022995322b458e4e459c8a31dc4738eea98872c1c7498c431f3139563a08f0aa01329648044ff3890239226f4cb331a5134f61518f0a9f132f945838c8f1d263e642558bbd176e32541518c009b1b2b2c5dc8d8c9c432c1c4388e90a08f0ac44a34e13932a251a57fc23b1d213e56748909f8a3634a259bc5f1128d3dee1408f7a98871ae46214d8b960e3a4c7cc808314c92e26359871f1a29341652c8a531985327e1518aa095532cf410e8f7c9cd3086c787c4311e1e30fa4ddcf2313753da67b48be49e472f945078f689d173c2c8098e8b1da93c2e5f28b071b52323c64a4cd3946a28544f98d551376334a84ec8ed128d3c965838f01154d3f863cd8eb099a7334c2ae4d798cc23a4c6bc4bb5946a3ab2730c5670862372c53a8df69e5b) (ReplayFast.packedGroup 6 0x3c9e7d68c431e4a0e346658cd10aba35546538baf0572427c0038cb51d4237a45924c47988e27fc7854c479b1e0b1473584ab160e3a4c7cc8c01191e3a3c6238f270ece3a240988e451b523bc474b89b9160e323c7478e091d2232545b9894706863b9c5f88ac717662c1c7498f991fa23c941c68ccb19a215746b98b071d263e647e88f25071a332c54287a7189e32fc78c8cd89ae7351480f827d1aea32fc3ac815312160a846b88d731b013c9e7ec8c891e4e415c4a38d2313462fac4dc82c51aca3c941c68b811e4a0e346658de5197e34bc1c2890b20562c1c7498f991fa23a4447c8dd90542209c6398d350a9636046e98a3f15e639c25c0d07d205a2e045838e93137240b47cc8fd118612e066a98d2f17021db40dd8a5b1b663cdc5458fed1985311e6c784ab160e3a4c7cc8c01191e3a3c7048c5b1e02390c6238ef11382369c77887671d123a140988b671c123c2c1518b731bc231da6d3c947134a0b147468e6513122cf470788b907562b0a623cb071d263e647808fd9142e16547934dd99bb229dc6ed4cc99fce33246234e4596ce38245b68b071d26272c78582a316e639144c98946989f2a144858489189e31ba5abcac7160e3a4c7cc8fd11da22a146a349c193822dcc78549c1960e3a4c7cc8fd11d2e2b1c5f586ed1de2251c5a289c101f61d9c7448e6b02622d9c7048b6d16ae39147758bf111ce297c5f48da7160e3a4c7cc8fd11e4a0e347c48bbf1a5e3a446f28d531aea41a480f4da79dca1a6429a8a9d17e632345f68da69b1f12ac5838e931f3230045b38e0913ba316c7808d8f16963aec4038a171c8628045b889bf1c8126b65838e931f320a1c1128d28a13f2c1c84f8e909c1338246218fad1e4a0e346658cd10aba355465389ad213a3ff44038f0317863f4c52a4ffda13a2d8c7fe89ad08d227745838e93191e3e646c78eb71a4e3a3c77c89b920960ae45d7876d15923c941c68ccb19a215746aa8ca716ca2a2c7e28b249df32c1c6478e931f32349c7478f25071a332c668855d1aaa329c4a38f031a2a0f7c64b8c5918d635d45d18cbf1216115c5648b6515162952704cb071d2626b46c9846913ba2db47cc8c5b1e0212ac600901b1b1e2d9c5a58f5f100e3f644a38e09180a2d1477c8b7113262d5a5b2cb071d263e645998c6f1b4a34a284ecffd1e4a0e346658cd10aba35544d68469213a2d944a38d15192e33ac0588c5918d62e7c5428c671aea31ec65f82ad1fcd42765838e931e4a0e346658cd10aba35544d68f99213a429c07d88071912251c68a85f1192e33ac62c8bab1aea336c65f50a7960e323c85390a51d1e26b423489dd1e4a0e346658cd10aba355475a8d8f16b23a6468a8ceb150a319c6b08e910cfa427a74cc2b9160e3a4c7cc89b91d323c941c68ccb19a215745784e999a522edc5638b0920e6135a84ecb07191e429c8528e8f1ffa26b423489dd213a201c75a8d8f16b20ae484e89b9160e3a4c792838d199633442ae8d55194e3e646f48f37164a3a64694827d1ee937a615c8b071d263e6454586fd18d237a284ecf25071a332c668855d1aaa329c7818f370d5e3f4a852cb071d2626b46c9846913ba3e6462d8f011a4e3dec75d8eb9136a2d4c07d90a4a14f3ff44d68469160e3a4c792838d199633442ae8d55194e323c7cc90a7213a26b47fe90a7160e14cc23489dd17de011c4038d8f1d222c1c7498f991f522af45638d28a13b3a3c6938f7b1e063cdc3578fd29b1f2c1c7498f990956300480d8d8ea14f2c1c792838d199633442ae8d55194e323c20d848b1e0634547478c9719d631646358bab150a319c6ba86191ac230dc3cc80131c92429c65f4ffd95922c1c647846920163a3c7498f991ebe406c4e78365135a14cc3c18ffd10fa411c84e804713862c2c5118e91191223e454e88271a3a427a7fecb07191e11a48058e8f1d263e647af901b16ba273c4d685331e4a0e346658cd10aba35545e58baf1d222af48258d1519d63ff484f4fa9960e3c941c68ccb19a215746aa8baf191e3a3c653804713720ae484f8c69000e2c9465a8ea09ffb2a146b48c66957b2c1c792838d199633442ae8d55175e323c7478ca7008e26e415c909f0cfa001c6b08c73196a2a747508abd1a8a367459249ad88d22c1c4d68ffd139e3a445838e931f32406c6478d271d1e2fec7d483ab197626f27d4cd290eda105c15c8fa89ffb2c1c7498f99135a406c7d68c8f1a4e3a3c4ee8ffd160e3a4c7cc89ad2036323c6938e8f08d227745b1904d160e3a4c7cc901b191e349c7478bf917f63f741d58cba9fbb3f74694504d9a36322458382b90eda2b248208e909ffb3ff41d58baf209a34a47488ac91b413ff65838e931f32406c6478d271d1e2fec7fe8e9116b23eb45838e931e4a0e346658cd10aba3e6463f8a77150a368474f8d29082e31ac5db8fb70e66135c6c14c7f96b23c941c68ccb19a2157415c909f0cfa001c6b08e5f196a31fc5e18aa298ff31fc74f848118d6368c399806d170e36e27fecb071d263e6480d8c8f1a4e3a3c2348d1b19120ae47fe49bd9f5a2c1c7498f99175e41346948ac91b41427e15c8b071d263e64831909f160532ee7d68f25071a332c65d8c6918c2251c1ef8cbe98d30ae47d68b0715161bf46d28dd911f23a424d6c9b7135a11a44ee8b6d160e3a4c792838d1996))) (q (q (ReplayFast.packedGroup 6 0x3c941c68ccb1d26323c7cc90471e4a0e3450b8d3d160e323c7488d8f12862fc45638e93199633442ae8d551f32362c6598d8b1512285c5f88ba51e322f0c5474cb399d62c4c60a8bc3174e32cc7f58e8f00161d6460f50479d5a3c7c64b8e9f17062a1424487a718e23c647e88e8f19da411c6828f369e332b1c5d98f1894cb3f546ba8c87162e2992615c7a718e1363e50b8d3d17e22c1c7498fd91de22b647ea8f25071a332c6478e3d1b1e3a3c4378c2b14ca379465f9055160e323c50b8c2b1d263f647788f25071a332c69e8a65197e362c6f28d8f1d1e38f45f88bbf1a5e3e4c4a350559d5a3c7c4a38e9f1f262a146339097091234bc63d87991d220a847408f3720aa2fa4323905d165130ae5838e931fb2323c6c78e8f1c7a285c69e8bf11de23c941c68ccb1856362c5d28e9f18b2251c6ba8f931bca32fc5df8d2e9857285c69e8fd51e4a0e346658ead17563a7a82acfd51e4a0e346658ead192e364c62d8f0120aa219c67690511855363e50b8d3d1faa3c941c68ccb1b1e2e9c7568bab1d3d363e5838e931f323f4450b8d3d17e23f647788ac71e4a0e346658a65197e242c7eb9059055a31f46c74a17942e27fc7854bbf977e2b1c09c85bf20b231cc7664a17942e251c7648f0a9f632a2c8514a179faa3c941c68ccb19a204dc50b8ba71d5a33145d08bab190a41c474f4a17960e3a4c7ec869b191e285c7478943026e3bc4792838d19963ec44e58b6920e23c2c74889471786264c4ca8b731db63b748508eeb17d21fec73689e91cd2362c5c88c9718b235d46f28cbf167234ba5c8cb071d263e648078f1d182e3faa734cfd51e4a0e346658cd1198a3c7c6438f2914aa41d465f4fb19faa3c941c68ccb14ca379465f8fb11b162ba47568f1f192e3a7c8238ced1e6e39a48458f389f6340ac7ea8f25071a332c668855d1aaa3ec460a8f1f16262e446754fb1a05629946f28ac71faa3c941c68ccb19663ab47eb8c971f6133b67ea894713463c941c68ccb1d5a325c4ef8867171233b44f38cc11a29411e792838d1f6132ce583902b14ca37947498f25071a332c668855d1aaa3e645c88ceb1fd6002c63990591f630fe40348f371aee2e247d84b919512324c63d82ad1fcd2f965f2901e94cb2c1c5638bb31faa35d46438a891b16299250bcb07158e2ecc7ea8e931f323f4450b8d75190e2a245c88a65142e2e445838e9320fa3e647e88fd51966411c6984a65a03e3a443d3823b14c92e467ea8ba7190d285e09b8b071d263f647788fd51e4a0e346658cd1197e285c5c89071174e331453f4a17960e3a4c7ec8ef11e4a0e346658cbf121640ac7cc8fd1158e285c7eb9059055a31f46c74b9197222c1c4858e931f323f445638fd51e4a0e346658ba71d5a3a7c5ab8535082e3b926c7cb071d263fac7cc4fd79faa3c941c68ccb1d5a3a7c5428fd6942f2c1c8158e931f323f4434d8ac71fb23f54792838d19962da47858e9117862dcc8508be9183e002c6f38f1f1fa629526f3cb071d263fac7cc4c1f921631cc6848a9d15763602698cc8720fa3cdc5438d31183e379a735cd75203e2a046338d6100163e724d2cf25071a332c668855d203e35146ba903f1fdd38260b68ea4a0e729dc8394ced971233b24e3ccbf1d3e35d462c4ccf999e271c586501b950e355a7cbcb0915d636ba7eacfd51f2e406c7048d9318b63c044d28e6b1f2e2c1c7498f992036349c7048f01142e406c1408807137202547cb8d8f18863eb45838e931f32349c792838d199633442ae8d55194e3a5c65585bb158e2fa46288b2317c2323480d8be11b1e3a5c50d8c431f5a2fbc5838f25071a2fcc6ec8e910a6a209c0f28fb91a6a34746178e57160610e455f8d2b083a0ea416f8bdf205a32947c84c8d991a2fdc581867d09ae31cc7dc8c6f15160ea45924a17942e38a45bb8f0a934b390c4d2821d1c7e2cf44a34fd5960e3a4c7cc901b1a4e38246c98c5b1e023dec7ea8e429f2f363c6218fad160e3a4c7cc901b1a4e38246c98c5b1e0212ac5f585f30f1623bc6028e43176e3ee47bd82811f2e135c5f48baf1611363e5838e931f32406c6938e091b26316c78084ab1802363c09882c50ece35947468e89189e390c4a3898913462f2c4d685f30f16285c6918db31c8a2b0a4d6d01b160e3a4c7cc8d27095630046c98d8f1796262473580950ece3a241628e8d026238247e48ef11c8a16ec5918ac29f932c1c7498f991e023f647e48a16989f406c70489a511de087471f8b3d128d406e6c98b071d263e6480d8c4f128e2cf47d68b07191e3a3c4d689a51c12427c4a38e09160e323c7478c4f05722ebc6f28d73167a3eb44d689a5136e3c941c68ccb19a215746aa8ca71612001c26b90571c7e0eac6d28e991649427e83e8baf213e37a426b8f3720ae0eac71f501ba036311a82bcb071d263e642558beb0b2a3ee46024e99996a12045e18d069e4f392c26b4c4f960e323c7478e091b263a4c7cc8c5b1e02390c4dc8c4f17f6406c793894718b6364c7048f011c863eb41588baf1d31313e62d8d931c123c047218b07191e3a3c6238c431f5a251c62782b1175e3a62627cc5b1b2638247808e4313723c9a6b9ce3b1c7a3c941c68b071d263e642558bbb176e34bc6028ee7801e2d047a14da59f5a310c5838e931f322a2c37e8b331d2234a447c8da51bb1) (ReplayFast.packedGroup 6 0x316464b89ab201e2df46ab800b12e635845968bc314aa41fa844c6af16fa295c5438d57001625cc61c8b2d21123712563c9f31e162d645d4901316da321a5dec85b177937be5188a331bdd34a67e98f369cef2a944dd8f959afe3a425decbbd082e3b92535cf25137627cc8018d8914d6312c7cc8f171a653f5e2c3864d14d63a427f5cd5516de04ec64b8ceb20e231aa4e7cb6f1222273a7edcb5d03a23f6a5b7cb071d263e645b78fad18863fac6398fd71f2a135c73b8d29158e3ee46138fd71faa3c941c68ccb1e3e41945458a54984f15ac6374e77a0ca3c941c68ccb1faa3f5c78f8e771516295273bcb071cee23e47484e779fd631cc5b78c431f5a2b246eb4fd796de2c1c5448feb18e6310c7d68e931f323f5c6948e9111f22b246eb4fd796de2ea47eb8e771fd53f5e5448feb18e62dbc6218fad159231ba7f5cb0716de3a4c7cc800b0cfa3e545d48fea9f2b41945b78fd51e4a0e346658c87128e2ebc7ca85f707be32fa832cb0716de3eb47ea8e931e4a0e346658cd10aba35547cc90651fae309c60a8f1f16262a246758e2500163faa613cb6f1faa2c1c6218f25071a332c61390591d5a35ec74f8f191d21309e5b78fd520ca2c1c6218fad1d263e646948c2709562c1c7498f99180a2dbc7ea8f25071a323c71d813916de3f548328c431f5a3c941c68ccb17ca35d465f8609166e3cda71dcc87128e379415c81251d1e34bc71d894319da182479b4c279f2a19f40038d6118e631f46bd8a89184e3aca7ebcb6f18863eb47eb8d6118e635ec5448ac918dd3f5e5b78fd520ca310c7d68fd7160e3a4c7cc800b16de3f548328fea9faf2b247eb4e259ac2319a73bca8916de2b1c6218fad18e639dc6eb8ef1976e2b5c2b582f91f723aa426b8ab91b05309e57b8c269af72dbc7ea90651f5a3c941c68ccb1d5a35ec74f505996de2ea46218fad176e41645838e9116de2b1c5448c431f5a2ae46eb8c73186941666c1867d09ae31cc7dc856b20b13e565838b6f18863eb47498f9916122c0c5db8f9496df3f545b78ef11aea321c6c5901f1c7a2e945f24ef19bca251c2558b071d263e646008ef1180a2dc45008f25071a332c6478e251bca2dbc5838e931f3212ac6008ef11a523f54792838d199633442ae8d551fa2379c6758e9f1532251c00784ab160e3a4c7cc8c011de230141f18de71fa22dc45008d291faa3c941c68ccb19a215746aa8c8f19d63a7c5898ead182a2a246a8800b18e63e8458388f91d213e867d08a9f192a3b9c6ec8bf120563bcc65f88a716693e865838e9095332c4c7568d2f182a2a240f68ee71aa22a6461680e9106e3e846a24e259d1e17cc4aa8e251c4e36447c98d2f1fe2348c09c8cbe9fe32dbc5838e931f3212ac6008ef11a523f54792838d199633442ae8d551fe22c4c64b8ceb1d5a2a1471e8bab1b16319c6b08c7b00160ab47598af71bb13fc67f88943182a3d0c5458a8919da3cda7a1cc1516de3fc44a18fd51e4a0e346658f431b163ab46768e9f10a63cdc71e8aa3186e004c6fb4f43982a12ac5838e931f3230044a38ef1180a17cc5008b7112aa389c6c88f931c4a2dbc7f889431a523f54792838d19963d0c5d38a8d16fe251c5198b07191e3544005866f12e60c8c6398b2d1d922c1c6478af915ea359c6ec8ac517e232541a18cf29d933b2464a8ac5209e37747778af71942186451d8dbb1da226927a1cead19da3a7c4298f371c7a2eac5518fd7186e29f40098cc29d932c1c1a18e9119e623e45f88dd896df3fc409b84ab160e3a4c7cc8c0116de3c2a773cf25071a332c7734de7960e3a4c7cc84ab18023bc46948bab1bce23e47484de7960e38f45428e931f323f447ea8f25071a332c6338d6118f6002c1568de71bb23c7c773c90b0dfa32fc59b8f369c7b2c1c57f4e3b9c7638f47734ff1928e12ac5838e931f3230047788c0514023fc469e8ec91e153fc65838c8f09563a4c7cc8c011de230147f88e8f128e3f546c98f25071a332c668855d18b63c047a18b41167a390c4dc8d0d1bca34bc0f68e6b160e323c2558e931f3230047788c051fe23a3c4a38f4316823c941c68c5b1b263c0459e8e43137234346f28d2f03da28cc5188a8510a62eac6648e55167632541848aa30cfe35847178c251c621e640748d389cd73a7c6a28ead174e379c4b98b2d1d4134365838e931f323f447ea8d75190e407c5d38aff17c93d0e5838c8f09563a4c7cc8c011de230147f88e8f1c7638f44a38f25071a2f0c4ca8f431992395459d85f1192a34345d38de712e62cb4735901d1fdd34365838ac51d263e647e88fd51e4a0e346658ead1e3e3a7c79b8bab06121bf47eb4e6b960e3a4c7cc8fd11aea39ac184901e99932c1c7498f99191e12ac6008ef1180a3fc47478fd1128e28047ea8f25071a332c7a08cc91e4a0e347a08b071d263e647e88fd51a1a35d46438ba7203e0c245f24cc99d2232547648bf119922c1c7498f991fa23c941c68ccb174e379c73589731bca32fc596906a99933ab46438e9f197e242c6644d0d9996379465f8d2f121634327f8ca011fe12dbe69e8b69139612ac5838e931f323bc46028b7114022dbc6c99071128e264c4ca8cf31dae387250bc15518dd3bc65838e931e4a0e346658fd91de2285c69e8a65197e2c1c7488a171a7a29946f28d8f12862fc45638bb31faa)) (q (ReplayFast.packedGroup 6 0x321c6f28cd1198a414c5638a671e0e2d645b48b611d3e321480989ab152a1204429816d204635843cc8fd51a5e2dfc5fe501393e626ec1c68ccb19a23a8c66289f91af22b1c5338f071d5a325c5898b1b16b22df45b08c850c322da474f885302da414c8118d610f322ff2783c9f91af22b1c5338a0513e63c2c1998a031e0e2fc46888c770f2233fc5fd89bb071a332c7518ead192e2c4c4a38b45202627a458d8c8719f627e46bc8ac714ce28144f98f0b0666280c6888be91d4626ec1c68ccb1d5a251c6438de507be108c2f88d3699f730c465f4f0793e626ec1c68ccb1d463ab464b8b131e3e251c5a28f0b202627a458d8c8720a63c1c65f8cfb1d46321c4f989bb071a332c7838cbf13f235e47568c97128e2d14785901313d234546f28ac714ce0ccc2d68a05140e280c5f48d111ff634bc0f68161200a2ca420a802517cd33ee5e183df0be23a7c79b8bab154633ec5604f0793e626ec1c68ea3128e2d147859013190e37941348a0714063c1c5f4882f1a5e26546be4f0793d204e4751815313e626ec1c68ccb1d5a325c5898b1b16fa3c7c8298f0702a627e45d58c93212e31ec3cc909b14962c02783ce9f14aa37dc0098b2d1a6a3c1c78e509998f6324a69bce9f1a5e2eac69b4ea39d46251a839cac918dd3a8e5b689f91af22b1c5338b6713e63c2c5a289932025350e0388b1c9ee708ec1848f72a0a7414c4a389f91af22b1c5338b6716da27cc7858b451326404a829c9f313760e346658ead1e3e414c5458a54a0a72a1474f4fb793d22cf4809507f90a61e9c75249c5938a3aea7becbaf024a2c22563c94713262b1a4e2c9c51d6d34de4f989bb071a332c7568f1f192e3cdc80786af14ae22d47dd4e2f984a38bc8308d3708f636b27fdc9f31e1609a45038a031ff52b1e5638de513e626ec1c68ccb1e1609a45038a031efa2fa42fb8125197e34bc6be8329128d2b065be86af18a53df67be8bc316fa2ebc6298ac71efa2b044a38bc3175e37944f989bb071a332c785826902ca41fc7db8cbf0be2133c79b8a571f762fac6a19052a0ff0bcc74181650f322b1c7be894717862df45d78de513e626ec1c6905b200a41fc6978bbb116a3a8c83090731b5d2b064a38c151626325c7be8b7d175e334c4f98ac1182a2c4c7be8bcf21323ddc56389f313760e3466583df197e2b1c6f289f313760e34618900520fe34bc5dd8fb4958333ac5608bc318a605941798e83184e366480490049efb2ebc4f989bb071a332c668855d19a6329c7858f7d176a30547c08f3d162627a464b8ceb2132272c7bb901316be31ac3be857b1d5625cc5968bc31a0d2ed65da89f31efa29dc84c900f158e37944dd838d19523f544a34ca9995234ba84cccd313e626ec1c68ccb192e33ac84c8eac984f2ebc4fc8c2714f932a65da8ac7175e339c5e1885f02ca30947178cb514ee251c5a284811efa27cc4dd838d199633442ae89f919a63c2c5dd8b7f195232fc2f8899107be3cdc675901f1d3e10c48078cc513d2404c5ae8c6b1f2e396c7b98aaf1b5636b47ad89f31e162fac3f88e0b043a40127adcd371c0225147ad4e5b956e2ad472d4f9797760bcc741816513f22c246d78f97053238e4574906099532eec1798e8302ca27e47db8b091b5e3e5c71c8ae715d232a4830907388723dca7dbc64d0b0e3dca673c48119cd29de240894714ee25cc5968ce694ef3ddc2408baf158e37944f989bb071a27e46bc8a11141a3aac6ab879b14ee302c6028bc31a0e05947db90730b7e3c22673cbc31a0d3c26802907f1a5d2ed67be8baf13e626ec1c68ccb19a2157479c8d45192e42645da8f77146228cc718866f2036295284cc9cb13e63c2c5b68b6320253df67be8946933f267c38f90989efb2b1c6f28cd3194e27cc4dd838d17863df479e8fd51e1234ba7becac717862b045d789f313760e346658cd10aba334c6538f7d192e339c4f989bb071a2b1c6f2907f1a5e2f0c7844ce799fe339c6138c6d1fee2a8c79b8a811d5a366483689cf0be231ac6908cbe9fab27cc7858269140e280c00786ed1bbd309e5d789f91af228445068b99176e2ee46298c051ee60bcc6058e831bd7146c1438b029a432b0475284a9107a34847b94c6d93f219fc6b0867d14fb2c247cb82251c712b0643889591ee53c265bf8bbb175e27e4629879902ca0bcc6b08f091d063a946d78ea315823dca83fc9f31e1609a45038a03001e11546ef500993e626ec1c68ccb19a215744fc8f0b12221e640b28d611e122a3c7528a8102da3ab48058c6a9efb27cc785900f1e72339c8028f7d0d663cdc541900899cf214c2408ac713e626ec1c68ccb13f2341c3cc81651ac23c246738ff7197e17c479b4ac793f227cc7858d75128e2d14563907f190e2db48098b6316ba407c642885302da186453e8d75204a251c83f8c87168a27cc7858b6d20262d746428b63203e05b462c8c9713760e341348a0714062fa415c85f7024a40146368aa91afa403c6978fcb18c2354a53ecd070f3205946b08f091d4931862f88f36a0ff3ddc6ba8947168a2b1c62c8c9720fe2a5468a8c610d5e2a1c2188d57001630e46e28a7d14f237aa630cd8518c13dde4fc8d79142228342e385711eed3d2630c885302da3d24782507f9aea316464b89ab201e42246ba9025128e3cdc83f8a810562407a83fcd75204a) (q (ReplayFast.packedGroup 6 0x3a5652d8ec4988b2b4456982d90a5e3112528c9fd1db1280e5b98aa09e9335d45ac8b6716c22da46438c851e92407a503cadd15b2281a808cad915ba404460d8a031efe2ebc5288e77071a332c5688acf128e3a5464e8ad915ba280c7bf8e95128e294473b838d17e20f7c74f8c591aea36b46f24c9d87be327474f8bfb1ef231647568d751512355c6f289731a5e34740928a38993b2b6456e8a031efe3a544a38c9d07be3a7c62c8d751bca2f0c5f48ad915ba404460d8a031efe2ebc5288e77071a2b3c5698d2f20be2dfc6b78164993b2b6456e90111836280c7bf8e95128e133c5d78a5107862c3c45180d31cee0e3464e8bc307be2f6474f8c591aea37946978b7f024a3f345688ad3123a35348418b009f9b2ca455089ff1db22ddc6028c0b01ca2c345f58fcc9b5b34bc5bf8baf15a22b3c56981251b5e135c6b7cc251ade0b7c6d64a0395b22b74587900315413a560e38e949f9b2dfc7e68d6e9d2b404460d8a8510a62eac4a38a5107862b6456e8b0f114639dc1c68ad1159e2a3c6b0867d1b5e360c5f48055024a2fec74a8d2f1bca35d462c8c9705d2321c5548d15082a0a0467c4b4f969e341a528d01118362a8427e8ad915ba2c3c1348c21128d31864a38f0318c140468088946949f293c5288dc4a02339dc1c68ccb15b22b74668855d2022280c1ef8bc30be229e45c78b7d14e62b6456e8b0f20062a82539cf7f0f2635548078ceb194e3cf479b8a8315a22b3c51c867d187240ea53ccad915ba2c3c2f88bc307be280c8088e77071a332c668855d1aaa244453c8bc314062b445678baf18a60bcc7418daf011628e253cca79174e2e845d58e9f1d5a31ac81a8f5f1a3129e66aa8ca715aa2b3c629879902ca30e453c8e3514e629ec5d88f3d1e6e1bf45904a79970629c453c8ceb20b631e2501cad915ba2c3c15c8f7f20062a8278fce77071a332c78f8a031e6d40462f88bc307be40446a28ad915ba2c3c7bf9003154135165d789b71cee0e346658cd10aba35546538ad1159e1e4c51c8cff1a8a071c8034cff800e32d42408d06a0232b6456e8b0f05723dfc8018aa0a06b2b6456e8f7f202240d2501c4810862341c3cc8c39059229646e54a0790de25545034f9999a215746aa8c971fd633ac62c83491f31281e6058c04a11f0b7c8474f0b96de24446ca8cbd1696302a4f9ccd10ab9299e304908a958f2b5c56e8c0e9d472b243048c6e9f3332fc6ba4d039a063e62842d0851f313f6684a8fd8941742545055035a06a3e62797d0951e5d3f3e7e78f98a11b42347cc4f13a12a3c4a7bfcf7f1f313f467e88f989f5742547d54fc1a12a3f027d1d0951f45349e6938f989ef33de47cc4f9b9f363e627d3d0951f4d303e84a8c0e989b31347cc4c05980a3e624fad09513e9393e84a8e4e9ccf42547334d95a12a3652644cc891f31387e84a8e1e9e2b3c547cc4c0198023e6265ed09519793c5e78b8f989ba32edc56684171d9936c65ba8db09f0f2d9c4f28eba995716ec655878b19f12dc62ca8b711f0d3f867f0844f1ba13a4e52d8e329af313f47d24d0b9e06342a6c4cf991e2e36246258d329ea3159c543903295373d9c7a88a9a9ec742547b149f99f32268c5a2898b122212ac6028a0114393e6684a86611f31306660d8e38961f2c3c84acc1921293dce0a98ca0983330647b989470cde27e46bc8c9718b235d46f28e931d463f0c5448ac714ce27cc4dd838d1e1609a45038a0314b640fc6978f93001e2d046ef8cff1afa2fac3b68be918453dce64b89f313760e346658cd10aba27e46bc8ea31ee62e746358ac714ce339c5b48e931f862a246698f0b0c1628245028eb117a62c4443e8d989ee73a4c4fc8ea31f862a246ab4ce79d2627e47518fc31512334c84a8ceb174a339c7b98ea3174a2a246b08c6699cf002c6ab509598323a8c84a8b13182a3cdc74989f91f862e9c8444c1993f242546bc8ac714ce27cc4dd838d199633442ae8c191ee6339c79b8a1116d235143578f0e942330645f88947131a262c5198a311d2627e47518bf51f862a245ea8d79158e299c5088a0d13e63c2c1998a05142a280c7db8c771a221e446e082271c9a26e47de8df299cf30647b9894713f235e45638a6719a6329c60a8ce71e7930664a38e9313f23a8c7e18a89212a35e45638a6719a6329c60c8e9313f23a8c7e18a891ac63a4c4fc8ea31f862a242188a590c12372469d90729ac737bc639860920e5306679b8c151e7a2c4c7db8b5916d233ac6338c191f39339e6738b12a0b70b245904ce79f6e2da46754d6b895a2ca27dbcb4513e63edc7855095928e0ac42f890951d4627e46bc8ac714ce27cc4dd838d199633442ae8cd31e160ccc5028a03174e36148078c9719d631645408d75197e425c3cc800b1bde35ac2bd8ce71aae31ac5f48bfb16c2297a84ac9471d4627e46bc8ac714ce27cc785860b141228145d38b7d1786264c4ca85f1056242547518ba713f235e45638a6713e63c2c1348a07140635f43fd8be920b633fa84ad095128e17c44f989bb071a332c6978d631aea33d465f4d63928e0ac45be8ea3174e407c7a48d62a12b37946a98d75203e2a047a49095212e32145e9879916c2338c5e48bfc9ac72a0452d8b7d174e298445a903f1ac61d8c3378f2a9d47251c4c989f313760e3466589f91af23a8c7568c97128e) (ReplayFast.packedGroup 6 0x1e646848aa1148240c46978bd716ea2cfa7a6cc45140e411480f8d75140e2fc44a390111cee0e346658ad915ba2c3c1348de5197e04e467a8d2f1e9a3e4c60d4f4d82a6296c5be90791e9a1c6c7ef902e988b404473b838d1996311465f8d6f10a62a145d58a0717e22a3c6b087991ef231ec15683ed056e2fe456e8ad902723f9c6c08dd514962c62622cd6f10a62a145d58a0717e22a3c6b087991ef20cc46198bcf17f22b6456e8b0f122235d46228c87206a3d7c8404a079ade404473b838d15aa2b3c5038be919e22e0c5d58a8510a63d245468f790f3205941798d611c6a30b464c8b7f1aa2354c69789330ff6306a7a4cf4919e2214c5428a07202239dc1c68ccb1bca32fc2838c9918f60fb45504f49940e2fa47a48d6f1ad630146434d6b99e2214c5428a0717d2404473b838d199642046ba8de5197e141c64c813918f60fb46b54aa197d20e3409c8d6ba0623604697873f1ad533c65038be91e92404473b838d199633c465f8d75203e251c56c8add161e263c5504f4996b22d9c5b08b691e9133c66788d6f162630540a98a0717d23de43cc8c3917aa3d1c5978f3697ab35bc5038be902a63de45d38bd51e92407c5b08d751bca2b4c5b98aa099e335bc73b838d199633446788aa1128e2b6456e898f161d33c680f8cc5180a39dc1c68ccb19a215746aa8d18980b2fe481a8ad915ba2c3c4888b4b13ba302c4e28c0516e234527bccba71ef12b4e5448a0717d22b6456e8b0f066639dc5688ad305e6217c6168cf11aa22fec63b85db1652247439f8d4c940f404473b838d199633442ae8ad915ba2c3c1998a07202239dc1c68ccb15a22b4c7a08b8f123a347c5be8d1110be33c46a6873f197e280c7c14d11971e24747248d111541281e60d8a0714063ec46da8b5916c22da46dc8f4919023d244a390111cee0e346658ad915ba2c3c1348dbd1bca32fc4178f931a5d36f64298d75190e3214622816d1b7a08fa640d01f1d3e35d46358cbf0c321d346404f499b72404473b838d19963d246dc8d6f02a63de27a4ccbf1aea321480f861910a6341a7bccf1d1a0e120479c4db9a02239dc1c68ccb19a215743cc82f31ac2342473e8c2d188a35d46628cbf151230340a98c991d3e31ac30c8db90af63de2622cc85203e05b46dc4d1f9a3e35bc5898c15123a404473b838d19963ce48078c450d7a32d47248d5d197e3cdc7a48c869a3f35bc5d38a89126635444b98b2d1a3e3a846228f38a03b35848144b8f971e2a827a4cbf915b22b745878911206a0eac7c34b8f96e63ec46888f411ade39dc1c68153171e3d246f2901d15b22b747fa8b0ea03b34bc80e8d971e8e3c7c67a8f389b2f39dc1c68ccb1b2e054c5678bab0a0e2a145478e2f0cfd3d267a08d11171e2dcc6b78ad915ba2c3c1998f491f0636d42408bfb18623ce280ecba7151224cc6a88c1720393ec65fc8ad915ba2c3c1998b67206a36d25c7cd6f162630544a38b8f16fa3ce480784811f62361479b4d1196e6404473b838d19962b6456e8b0f0666354c65f8d111ade404473b838d199632fc5b98f41123a3e0c5c78b7d1e72311435e8cb51ad134465948d11128e2dcc56c8add161e17b46058c0513fa265476c4d119a223d245bf8ff51a5d3e0e5fc8ad915ba2c3c1998f491b6a2fec81a8c87174e2a247c18d509e83251c8088e77071a332c56c8add161e1d647a082eb1aa632fc5ba8b2917fe17b45508c0b035229446024bff9aea2fe456c8add161e0ccc5ff8d1117f640d45ac8b6116d23d246438c85203e109c5448d5102da002c6b08ea6a0372e9c80d4d699ade2c4c60a894714c235748078d851e6d35be73b838d199633442ae8d551ade3662822c2a3154135be64b8d6f1cee0e346658cd10aba4114635901118b235d465f8a851ad231247568a8d15ba24845d58b83154a04e42838ac9151e19fc1988c7b1dc238cc72c83ed055a24947548d129adf404473b838d1996325c62c8d75197e33442ae8d5515ba2b645688acf19d62f0c6b78c591aea32745e68dad07da327c6d683ed0af6186c5268b42993f2e8456a8ad1193e1df45e88c3310be320264fc6191ef12f3664e8bcd1742276c8088e77071a332c62c8d75197e2b6456e8b0f02762b445678ead16c634b45f88c9f1efe17dc6d78007196a18646834d6f9fd631ac5f88c9f1efe2ebc2fb8daf0cfa001c68e8c39196a35bc5278007196a19f461c8ad915ba2c3c488900b183603346098a8b1b8d293e7568f1d150e293c5198d5d1be135be0038cb51cee0e346658cd10aba33fc75089a69d53366c0858ea898932b6456e8b0f122240d47af5045a02239dc1c68ccb18b235d465f8a85175605b48228c491b71417e4908bab0efa2c643cc8d61208935a64908bab15a22b3c2fb87ff1b5e35a45474f79949a2d0e4a38a331462404473b838d199632fc6f28ad915ba2c3c1348c8102ca2cb4718903f16fa296c7628d2f17d615ac16f8b41001e42346af4c81928e2e848088e77071a332c65f8de5154a3a446408f731a0e39246978b4317d217dc60d800f08aa40526d6cba115aa2b4472f8cb5146228cc30c8bd10af629a45be8ca0993b2b6456e8c9d1742404473b838d199631646ba8cbf15a22b3c2fb8dad1742001c72f8db89b5b28e40458dae993b3dfc5508ad915ba2c3c4c789469b732b5456886191b71))))) (q (q (q (ReplayFast.packedGroup 6 0x3f947c3901f1d3e33147568b9b15f93db679b86af165d29c640c89ba973733d46874f5997862a847508be91e4238645728bfb16fa26dc68a8a19195a302c5d98b1317fa32845218f59173629c47b6885b164537de5508b7d136e34547908e190752296c5308a19195a302c5898c15174e37dc76f8f3702ca1d8c3378ea117d22f0c6508eaf17f61254591cf670e3e32aa757ceaf1d553eb65e18aa11f5a42046ba8de51bee2c4c60a8f37136e34545d38b7d14b63c745fe88dd164619bc81f8f3f1dbe357c5f5871b071a2ca460c8d2f0e3e219c61d4b2395422e9c7d68f1d16fa2ff446e8ca1210235d46f28df71626305479b89b71a2a296c5308d57181a2fec75787631e7e3b7c6af8beb0e362ca460c84151645386654b89ba9f5b3f446b790811aea37944a38ba716fa296c0b282f3207e3cfc76f8c2d1abe1c6c6ab838d183234bc7c98f2e9bef2e9c5be8a5b14c21abc7988a87210f421c6068e511bee37147a7c56b14863d3a728c677002639445968ca11d5d3a4e5d88ee115923a4a80acb412029315e5dc864d18ad362e6ca89e9958e302a813c9e9204d288669e8a20a04b2edc1128b0898870ccc7924aa191463c927e8c2691e4934f62008f249e0324447924b0782763c925b7c69d1e4b3c941c68ccb19a215746aa8b6f160e323c2558ac91e020ab469e8f4b1fa23a3c5508c43180240946c58fad1c32344c5768c889b17362c792838d199633442ae8d5516de36626c5c947204a2a846c58c43160e323c7e88e8f1e4a0e346658cd10aba35545b78d3d1e963c0447882ad15922c4c60a8d931aea331465f902b1a2634645768b831912328c5c48d051e6d364e5b7908097132e244f28d92a04b12ac5508c431802362c5fd8b07191e3f447478f25071a332c09c8609204a04e45508c43160e323c7e88e8f1e4a0e346658d75197e27642678946a04b409462c8f37192e2e244a38b4515222a846218b07191e3f4474784cf13b12a4665f8c8716da2d9c4f28a911d752a866b78b07191e3f447478f25071a332c668855d1aaa2dbc69e8f4b1e020ab45648aa11e762c1c6478fd11d1e34f4792838d199638f47d689c69e7731bc6eb856b075a320c68c8c59128e35d465f84cf13b23cec824867f1bf63ee447c8b0e9fa33c941c68ccb19a215746aa8b6f1a7a3d2c78082ad15923f443b68c6f1c7a346269ecd3d16de3c941c68ccb190631644a38d751b523c941c68ccb19a215746aa8b6f1b322c4c60a8a8b14a936a655083df197d3eb67d68b07191e27640c58da919292a8678082ad159240ac09c8c6e9a7b3c041f68f25071a332c668855d1aaa2dbc2558bfb1886362c6008d3d16d236646418b1318b23ab44a38c151aea27841ef8a551bca2f0c65f8f0f20562a545508ec113892a462348a911b263f22548c46902622dbc62d8a909e033c046148a691a4e3c941c68ccb19a215746aa8b6f1b31349e5898c15128e3c941c68ccb16de3cdc2f88cbf1aea420263ecc7d1aa129a63578b2e9e033c045b78c291e4a0e346658cd10aba35540a98b2f1e6e30546cc8b129e032dbc09c902b128e3c941c68ccb19a215746aa8b07191e12ac7808d9919063ab45b689e514d23a3c5c48d271b2632247ec8c6313f23e1c6004a69946628c465a8fd118623fcc5344f01a056251c63d8a8920ee2dbc792838d199633442ae8d55056234626c9c9a31b26316c7808d27143a22ec27c8ad1167a353c70780951cca2b52568cad11c9a16ec2178c5120de3ae250ecd2716da268c5a28b6f18b6287475c8ebb085e2d4470b88ef1c1a384477489d695a304c407b8ad598a228bc75c4e1793462d145b78d9318b63c047268e071dfa385a4ecc4ab13b230026afd0851375291e5238d5e9fb727947ed4d6f978635bc56a8b7d1e722b446b78b13182a267479b894715aa2df480789a116fe2b6456e8a071efe404473b838d161e17dc15c8d5318363ffc6974ad199fe2b424cecd6f15aa2df47878f3895ab2b6456e8a071efe35bc5898c15202239dc1c68b0f15aa17dc09282b91aa6306c697899d15b22b745038f7f208a31645d78d6f162630545d8902914c22b545458b2f0cee004c0d68e51165a30b46509045190a2b6456e8a071efe0ae460d90111cee0e3466585f7197e2ebc587891121023abc8058c0d190d40a652a8e9f17062a140e390291ac23cea4cecf39201e26747878f369f373e6c6a84ad5a08a2b6456e8a071efe2ebc6b78b13182a2b545678ad1000e32d458084811e722ec45608e631706295480f4ad195b22b745038f7f175e2b445678daf011628e2822cad915ba281c7bf8baf202239dc1c68ccb15a22b3c6ba8cbf0bee054c1ad8daf0cfa001c6848cb5208a39dc1c68ccb1ade2b6456e8a071efe40446ba8cbf0bee054c5688acf175e0d6c6d78b7d19fe3ce2822cb01149604e46c04a07940e41146228f4d16fa2ec45038bf117062eac5428853203a2a3a622d01f1aea31144a390111cee0e346658ad915ba2c3c1348de5197e1d644178c1b1f2634ba7a6cd6f201e3ce45039045162630544a38f4d188a251c8088e77071a332c56c8add161e09a46f28cbf0eb220bc60d8f931a5d3d366ba901f10a63c3c6488f36988b281c8228bf11ade404473b838d19962b6456e8b0f04d2311480f8d751bca32fc0a981391e9a3ce480784811a0e) (ReplayFast.packedGroup 6 0x331e5a08b75198d36762f8894693b73f9c2f88afc99d3251c7ac899b16de2e147458ce91d8617c457e4ce9928e361c09c85f115f93b0e36b8f949d173f0c0ae80831a062a9a52ec34320012b165448309158a41dc33f8d6118f62c1c00582ad1d66375c57b8a5d1c7138b64ef909313362dbc5e38ba71a2a33546538f031756295467550939336330435989e6970b251c5c28ba7198a2eac158901e970b15746aa89471b0a345464b8c59198a2a245c28aa31e8e33aa551c8531546421e11d8f94970b2a2433f8d6100163544583c15d010638e25b7c71f1edd409e5b68cc5204d310e6c48f0b00422b1a54dcf951ba2146c6af4cab84762f726b7c1c50f5e362a780ccd51ebe2c9a709c2a31c2628d27edcf011fb53c2e6b78f0a95432a846554ccf9542333a7c3cf011f0d3f466f28fd115352cd67e88b34938b3c044e24db1988636c26d9cb6f1b6535e67e88d789ebf3c047af4b299652379259fcfd1167d2b6e7808ada96973c045a54f7b9e023dea554caa91e49301e6038f24941735bc5054b7996f23c92610cfd118413e4e7e88f92a0034004792498f931e3c927facff51e49400e8018f2498832c1c6204fa59fa23e92797cd6f1e5d3a6e74d8f249f8735bc7e15071960e41c27c2cf011f0942367e8908ca0173c0480550979ade425a825cf01209542465b790909e2735bc7894fab9ade3eaa7e0cd6f1f813e8e6b78fa29ec33c047b04fc79e023f1a7b7cb6f1edd3ebe7d78f249ebb35bc7ae4fa79ade3e9a607cd6f181d28d676c8f249e6b3cd47924e0b9c163c925c9cd2f1bc931767808c5c9a373c0468d4ae39ade2b8a6ffcd6f1bfd38066b78e009c7335bc71c4dfb9ade37ea6accd6f1ab138de6b78e369cf735bc73d4aab9ade2aaa58fcb1f1e4935de6bb8de4997f32fc5c94d959ade365270dce1b1e49388e7118f249c2b38547924cbd9ade32f2696cb071a59352e7e88d4a944f2a845134ddf9fa2377a75dcf011d753ae67808eb89b6b310c6da4eb79e023ada69ecd3d091d31de6218c769a4b3f446924cf9954233e2680caa11a012c365508b0c998f3f446634b559fa22d5252fcc4314bd279e5b789e6a12b35bc84a8a350f393e567ca89ba939b1e6433e8c5317322aca572c99513462882574c44713752dc66b78f2517f23c2c563802116e139766b78f2517c231ec156867f06622b246378d1315da397457486b915ca216c5d983ed16da251c4c58b45134638544e681bb12de2e146ac80bf1576421c8498e2d04e635245a08e8b17862fa46c04e8b9fa23c045b68ecb18aa349462e8b7b1d1535266f28d2f1d863522849cc7b07da24945e18d9a970b2e148498ce89d870e3428c8f66990f3b84849508797263d4c28c83c315f632fa7a9cf2517263a3c7b390051fca0e348018f529bf330dc69a84891bf131567e88b5316a234926c6c64d1b1935d6662901ea0fb35bc2c3864d1555267e5b7899e9bcb37945c9cb9320fa35d462a8f3714b21abc8438c871d8641f462a8f371516276a761c9dd203e2a0c761867700263bb45968c371b3a1e9c0b68a49190a2e2c5ae905b1ade3c047488f2d1e26333475d49db9d86276c83e8c551e6e1abc78749db9e022c1c0098b2d1726276c8438c8716c641f462a8f370d5e35d4816902116fa3adc6508bfb190a41c45f88fd29d8741f462a8f370d5e29646618dc50ad621542188a43205a2ec45be8edf1d8605947fc8b8d17f9421e83e8c551e6e1abc52c8a87174e36fc8168b7d1e62421a6dfcd6f150e1abc52c84311b7e40dc6e2879b0cee39fc7ae4aff802630dc5c18ac915fe3bfc5294c559e0235d462a901f10a632445be89b719b22eac4298b7d17062a047498f9e99b3321c62c8c971a2a3f6c642816d19421e646b08a8519b1298e5d588531f3f059433f8bfd14923c1262acbc720fa29526c3ca89159231bc63e82ac9923251c6ba8c91201e316464b505b9ade1abc1648b8315062eac82d8d9f0cee25f43d38e33159635625c9cd752101306660c897c999b2774806821d19992e2e5c58b929b1735bc6c58c8e9c9f393c3258d86a01b3c0480650378d5e40da666c80719993ad67808eb51d722d9c7f28e8f060e140c78a4f2995fe31ba7f2cd6f197a323a765cfd11a9634945ba8f14995b26bc4d88f0295af35bc7d3890b1bb13a067e88d6f1b12334411d87a7153e2a144a3821b18e231ec7c98a6b1a1e2bf41508e809bf331c45268d9a95cf219c4a3899b15ce37e451089ff13752b9e792894717f63ebc7ac8f711a663d8c6b68ae915ce2b9456b8cad13c6302c0ae8cd51d963f4455089471f263dc4433871f195616ec7f28be90c8e3ca46688afd1996343c0a9813904e6315467088150e7e3e7a794ccc51e52298c80f4ecb9b32345256bc94717f62b5c7b8815d1a2a1ae46c48f5919aa36626fcc947068626ea762ccb71a1d2b5e5b78f0117f61c7c43389471336279c4e48eb902ba33547b88ad71b32403a7b8cf25133623bc59e8f7095af2b5c66a8d991d893d66780848b1f0d298e52d8bb114c62a147ac4a639756214c5c18b7d14c62ec43cc8df9160218647654f5997063fe2762cf211c320ea452d8b7d1d863b1476f81651eb22ebc6c48bab18722fec6fb8a19195a302c5898c1510b63d9c7b68fd115423c044a38f93136e34542dd8b13182a2f1c38f886714aa)) (q (ReplayFast.packedGroup 6 0x40ec6cf8677002629247768b2d1716416a5b7c94713463dc44338b6f1a2940567b790149e6b1c7c4f28f35133e362c4e483071d713dbe6748f1b1e722a544a389a319a215745898c151ede33a478d8fcb1e713dbe79b871f10ce3dbc6418ead1e6a2df45808d8b17d20c1c5504fcb9506086c52d8bab16fa3f2c5248a451e193c6e5c1894716263054530900f1ee23cdc4298a830862296478d8dc50cee39fc7ae501599d240544f18cbf1e722a145d58b831d2619fc60e8f2ca11b423450d8eca93c72c4c60a89e31e6e17c44a349e393c63ce280acb83202a086c54184311e36306280acb13182a3cdc4a38a61201e2eac6c24b3d928e29848078bab1b09306652c8dc51cfe3062580c85317563f6c635861902da2c043cc8d61150a3a9a4d0c3ab083634524f1cfcb0f4e3cb2674cce913c6268459e8ce91342278c4a3899507be32fc41785f717d2251c80a898f1b123f941c68e8f18422e4a80ac82f0bee2fa4530900f128e401447789bb1ed20e3480a4b3d9d3e3ab44a3899517d229848078b3d15523d9c1c68f5317261bb46928b7b20093d4e41781251ea526864a38b13182a268465f8b3119d22f0c7874b318be23cda4d0cce9134235762b384311aba2cc472349a199a22c4c60a8f371342331452a901ea02b40545c949e3928e33a466889e3198a407c1ef8cbf1d6a2c4c60a8ff30f3230e47308a5493c733a4530900f1d6a251c59e8b13182a3c844f18a61201e3ad45898c15128e372c5898c15128e17c45e18f37057210c452c903c9b9732fc6e584570862159c7238013165a35726e5cf37175e36124f1c9a11e6e10c452c89e3197e2f0c2408dcb12fa004c5968d0717d207b466085950dda2e4c1c68a6b15922ef47b14cc1899e33045c990151a4a2dec7b44cc1871a362480189ba93c710c42b38e4700262cb47f949a1928e33a4530900f167a26844f183ab1982382c0dd89e69d6b2c4c60a8947107a0b2465f85f11e6d33a65898c1519d2334475a8a95162630546748f3713c63374088899f128e17c465f8153132a422c4cd8bcb1e723344790904b1b662d4c5ac8b511aea2f840dd907917923f443cc8d0920613ad66628a55203d33766748cd10aba355466e8d18a1172c4c60a8ce91e6e251c8458b13182a2a546748f3713c6337474f8cd10aba3ab47ed8c6b17423ce40a9835b20f23ad47478b8d1fc9422e2f88cbe99bb2c4c60a8a5493c727944f18cdc971b35d45898c151e6e2e346bcc41b1f0e346c58fc0211b153ad65898c1519d23cdc54a8a550e3e3a7c75689e51d6a27244cf4bc9952a2c4c60a8ce91e6e044479c8b7d02a641e45fe8f1d21262f2448e85f716523f947478a550e3e105474f8b1f100e3ab25c6ccc514aa407a674cf3919d22e343578d7899d33ce46748f390d5e2df48458f3914ae1abc83d8b7d19a215744a38f21099e40cc6428aa6a0670e345c98b4120660f7c5a98e9f1d5a2d746358ca102ca3b7c5f58d2517d23f02819c94720661abc79c8a9516820f7c74f8ead13ba201c8068fc117d20ae47d28e8f1b16286c5338b2f07523062845ccbf08de17dc8458c5305be291a674cce9197e2cd41c68a6b13ee26ea59ac94714ce0ea459a4d79965e2a2c749897c966b2fac38d88b517262cd45a08fe5189a35e47474ce98d5e2df44a3846f19ea422c5f583a905be42245f48ce918722cba674c79917fa292c5218e47002634d46cd8ec3071a2e4c5a0800f1a9634945ba8c4ca11311bc3578c53148f1e6461c8d09148e391a642ccc714163f4a7e0cb7d18a61e6461c8b2ea06733442ae8d55128e40cc65f83df1a3133767568e9ea0673ce454a855d1aaa420468c8cc515162d8c4f089c517f630c4641846f0d5e295c5be90330cee25f40098eed1dbe2cb469a8cdd05be3dcc5c68c6b17fa0744525900d1b361b5c7964d7596d22d9c6ba4c038b9a2972778cef11752362480189ba9de326ec4fb8a6b198e3e547458a8915923bc44fb8a6b1d1630d2778cdd718de3ca447c84fb1de2357a6c1c7a509ae2c246c1872918052c768478b1c95672eec3468ab29d372ddc74d4fb99e422c4c5538c15174e3ee46c48fc1190a3cdc8448dbf1e7132162f889469f73400c4dd508595fa15726a5cb4107c6352a570c76d15921e4c6638ae11606421426b84171f71331e1e88f94a04b358433e8c7b204a38046f58f949c571ae43928d5e9b3b26c46ce49db9e4234546cecaa71e263dea849d0931ece251c4cd8f7110ce2dbc68a8c9718b226ec4ff83431f2a28841e88aa7141636745538a0b1f2a0f445648a891752276c5448aa7141630d479449db89f614d46378dd711f22e126cecbaf1b3a331466a89db055a31ec71582b1128d276e4ed82b119d5367643389df16da3c4c2458c071d72148c4f34b859de22a5a794c3d1159231bc6eb856b11f23ee471c4c3598e630d2849cf6710ce251c6c482b11ece266c4ef8b6f21263ca45fd84250f2221bc4aa8b851b16334469989ef13d6283c6ce8afd198e32146874f29928e266c7b38b6f1b123d645c28f29128e266c7b38b6f13be424c68a8d8905623d646748cd519d62e147168f95210e2a145518c7b055a0fb46b082b70cfe214c5c182a11592276c09c8cdb1b36328c6434f298be22bf2642cec3159204e41398c85150a3ca46fc8826990b34546758d8719a9) (ReplayFast.packedGroup 6 0x29841ef8ceb150a421c5d78bc3151d29866c49003137534965a081a916f634927f0ca8d1dee39e40aa837f1fc12ade5478ab71d4d37ce5188a331be53a7674e89f393e6329a6a0cd411ea9325e64b8e479c8e2a247238ba7128e29845898c151b7e3cdc6c2900f14b62df468a8f2117863de45fe8be91496290c48e8b6f10ce3eb467c8a6f17da09ec20a800b0cde338458a8edf1aee15ac37a8dcc93e727cc6aa4cf99c8e2e9c4a38a61162630546df8f371b0a403c52d8b7d1a2a1c7c67c8d0117f62fac7d94f219c8e2e9c4a38a61162630546df8f371b0a403c52d8b7d1e4205941798c2d1aae29bc7978f3f207e3b7c70c8beb071a2e4c5a08b750ff626546924dbf9c8e36fc60686af1c8e2a1c5d38b7d14ae37147a78cc29b7f36fc79c4c0d8d5e391c5438ba7035a30b45378c0d14c63ce45be8e5094c736fc7234a619c8e298453181ad14be30b480d4a6394c2391c543901494c3391c5d38b13182a251c7908f3714c23ce4531838d154e34cc7dc8f671f462a246a88c1712e632fc5968ea117d207b46878b971a9635b25cbce471e422a9c5448fa316fa2e5c70c4a6399962c4c60a8f37128e298c2f88cbe9a97003c6a54a6382a6332c668855d1626305479b8a611e722df47238ba7128e33d483c8b931ece003c52a8a8914c6251c5a081531c8e296c5be8f3f1dbe2fac5838c53211a3de2531c1650cde298c7bc8f731aae3e6c74f8be9126e31ac5fd8b7516c22ca2846cbe921192c1e7238a89174e0bcc6168b071aad29864a38e47174e29846c2900ea02b29643048cc294bf25f45838e4696c32d843728a5e982f054c7238fa30eb2354460b8f789c8f391c790901519960e346998aa7128e35d457e8ae91ece26ec7b886af1a323c6c665838d131e32147f24f1b9e36251c55489da9e37331478d901e9a333dc43578947202a332c1c689bb15d23d9c7908d33154e3c6c68c898f190a3f9268cce471aea2bf42ae8d551a313c6e78d8fcb1e713dc680a8ccb071a3c846998ae91ece391c6ba8afd1626305479b8f712126345479a8cc521012ba6790901519960e34699894715d240045d78fe519d226ea800cae9202a332c1c68f21154e34cc7d38947189626ec1a190011fea2dcc5bb8d0f1fca3d8c5598acd1e4d2ba6790901519960e346998ae91fca2c4c60a8f571e6e391c6ba8afd1e8e3d2c5ac8bab13c93d2e4a3901519960e345898c151eae3cdc7908f4717e22a9c7d38e471aea2bf42ae8d551b0a403c5be8f4b128e2c4c60a8f571e6e4054665838d1b0a3c846998c4b1e424054665838d1a662ba47f28b13182a3d5c79b8e471aea2bf468a900f13be296c38d8a850f4e3fa27a5cf4b14b61c6c81c8cb91d8d279680f8cc513ca26847c38d1b163d2ba65898c151eae295480a8ccb071a0ae45f88f211a662c4c60a8f571e6e2ba46258ae305e626ec4ff8baf204a41fc5fc8e471aea2bf42ae894713462d144c58cd71d0e407c74f8cc516da27944d08d851daa273c8078c6b16fa18646d14ae997e24054665838d1e4234cc5748a711fca312c5d782b9202a332c1c690251e422a9c6998fa71c8e35d457e8f1120fe407c6b78cc49e232ebc665838d1e423c4450c8b791c32343c28d8b7f09e62eec3468a3909ae3a0c6129061106e36ac0f08f649e233c847888f629eaf1abc790901519960e346998aa7128e3e9c7ab8d7f18063f4a7abd015199626ec1c64c0386862fc41e8900116e63f926bad01519960e345898c151aea3cdc4dd8ccb071a27dc5358baf1e422a9c5648947099e282c6018cc715162ebc5dd81250c123d5a601cd0f16822dec6018b3f1a4a403c5f58a669aeb17c44a349df93be3c8480a8ccb071a34cc7a38d751af2407a723d015162630547238fdb1e6d3a5638d8e949af335e46624fdb99960e347ca82a113763c8469981531fb63f942c385f7196a332c1c689bb1e4234cc7ca8fdb1fca2a9c7d59062996b3dc48078f5507da32d462950638bee2ebc2c3815305423d5468489cc95c73a0c6f5906315c53f6e7ed894702a60a847908ccb071a34cc69a8d811a3a34d40a982a11e4234cc4a3875920763f942c390631bd62a5a6c0cf67212604e46c08b3d1fc93f6e4138201128e054c1508f2119960e345538b7314ba2fc47ed899f017a320c7d3890b15ae23e457184171ae1320e665838d128e3c847b3909318ca3e4c5738c82933f251c5b98a5d17e23d527edcccb071a1d644178f671f26343a6c0c5870bee360281dcb7314ba2fc44858d809c8f4054665838d1c8e3e5283ac9ff16ee17cc7114e479c8e159c83a4e478ace3ce42188e471aba004c3ac8b2d20752cf65738c651f26320e7b18b391a1d314e5be8baf0bee314a81dcb13182a332c1c6900f1ee23cdc2b38f671e723c8469989470902341c41785f71a1e3e4c7f24f719ece3dc44a34a95a1263cda674cb7314b9405679090151a660e346748b8319a215745898c15128e214c54a8ce9162630544a3903b1e6e320c5898c1519d240ec79b8853175641e459e8f38990717c465f4a959d1e3c6c54a8f391f963cdc5b7871f19063ab44f28fdb133e17c48488c6b178a32fc6bb861902da042c6f68a851d2540566748b13182a251c80a8bab10a640ec79b8d9f20f236148074d9f928e2c4c60a903b1e6e17c465f503b90a62eac1648a8314b2))) (q (q (ReplayFast.packedGroup 6 0x31cc544837512e6356c337800b1b1a316473d4a89958a27dc5648a89027231bc36b8e7a98b31ccc0368db695fb3cf479b4ac5997a3da250bcde31e5e3e7450b89f717862e945408d61156e39ea7cec00b1f39285e5d28a81151a285c7f28ac51929285e5c18ac9038e319c33f8c7b1dc238cc1568a169bc7332c7238cd10aba35546754ef1974a2b12665cccb210f0e3472390871de2378c57e855d1aaa31646754de39c8e31648438de319d635542ae8cd11f2a3d9c761813915923a2c4a382a117863d5405e8cb918de376c54488f919aa357c5ba8b391a1d3b362df8ecc98b331645308d8896eb31646c48b7513d62a9c6998f0b18862de46b64f679ece26ec62c8d89210e3ebc658898f128d3ebe4178e47210e31646c48a6119d635542ae8cd119963ebc5f78be913e2343c699845512f2362c62a886f126e36c27b3c7591ecd36c66d885ed19c1316664b8c591de227bc6638cc515fa17dc55f4cc79376331c7ca8e8b1512410461a8f28a083391c5448ac91de2410457e855d1aaa36646538ba91d163f5c33784fb0a6a3acc6378ea31bae2a5457b8b84a08317dc55f4fd7992e0ae44f78c591de23f5c57e8cc517523e545648cc70eda41045448b331abd3f5e5e189bb1fae3a2c7ca82b915922b8460f8a9a93df27bc15c89ef198e2b247458f9513762b8454d8ab918e62a724f7cef113de329c6aa855d15fa17dc55f49ef93de2a2c7458cc71d460ab4614901493df3d9c4f78f13154e32b44a38f371336219c4ca8a2113fe26ea4f7cf67198e3a2c4f78f671362367466f8d331f8e362c83a89ba93df27bc75d848b043a3c0c6858d289d77391c8438ebb13c227746f149ef9c8e3bc48438b6319d635542ae8afd0bee2afa7e3ce47210e3f1c6f14d3f9a7e37ca843ca85210e3a2c4f79039055a31ec5e18c2b1f2927be64b8e471ece27bc62c8ef1210e2a145d98a85210e3a2c7788d550aba2bf47f382ad18f6324a5d9cd9917662d0464b8a851de2402c5478a851d163f9c84c82ac951f2bf42ae8c6b173e2f0c5474b41998a324c57e4bb3950a2b247458b830cfe31ec77082ad1bae31bc0aa8e331f2a2ecc47c8e38952b32b454a49ef93de3e545d28a811d16421c78c8c6693df357c7ca8ba515023a2c564908711f2375c1568c7b17862ada4f5c9eb13de2d040078dde957f3e547eb8e8b159204e48208d5f176e2afc09c867d09ae31cc684908f1bb22aec6524abf96062afc55c8dd90a6a209c8478f8c931b26344a34e8b97f63a2c7e78a0b1c5636248428a0b142626cc7e78f671d162fec77890931aaa33542ae8f5915fa3b0c7408f011ec22d1409c8b9f21112d166588b45128d42164dd8f671de227c465390851d8627fc7ca8b73194e33bc6aa8cd51e0227742ae8cd11c2632c409c89eb13da2a145cf84a917ba31ec72e83ed15be2c32842d0851aa927c672389ff1f2a283c4f889eb1ece251c6568f931346263c1a18d0f1a7a33444338d490aba3cdc5e180bf1aaa344c6755089924232da7b0cef11aaa157457e8273195a2dfc79b8f61105e4222740ccef1c8e424c6aa855d1f9e3d9c5fd8e8b19aa3d645fc8a0b128e32b479b89bb1f2a263c7408de2a127391c6cc8e471416329c6568947141e284c4d98fcf1ece2fec8498f37168a33ac5e18d03210e2e0c5458bb3159a182452c8cf71ff229142188c711bde3a4c33f4d039a062bb4689d08715162b243048a591a262bfc1568c3f18f629146384b45968a2da44dd8b73132a0a8c6208db518ee28d4323899313aa3afc70d8ef50a2d282e7238d33154e282c6c48fcf1ece31946c58ac71d162fec7788fa7182a2d9c7ac8f0b1b3235542ae8cd115fa3b0c09c8adb1c8e2a9c5058d891f9e3d9c6328ac7182a3c2c6cc8d550aba3d8c5668bb31f2a3bc457e8ec3150a2e0c09c8d9a95b72b6c4f08fc7201a271410e8515145a2c9c6d88d0b17423b1260acc971c8e3a2c5538a0b1b123f3c7b38c651ec62b345d98ef118b233546628afd1d8604e45308ceb17062a147ca8d9b9242326433f8c7b07da0ab46898abb190e366a530c9bb131e251a7d3cca719de2d2c66a4fcf9f9e3e9c5534ef19de20f0c7b38a611f9e3052530ca61198e36fa530ca611aaa15746688ef103a62bec5f08bc1159231cc2a58535162629846aa855d19a23bc40e98afb07863d9c7258dff104a3dac3468d4314d52f066ec80bf1f29350e5e08d4296273bc45308d550aba334468789bb051a3fd2778ca611de233546aa855d19a22c4c6998d1d1a8e362c7f18b55162636fc6a38f63176e331c60a8ac91efa135c2df8ee496ab343c44a84fd08aa31545aa8a27161a333c4d4821d145e039475b8be313a6274426a8d3d133226d26a3cd1d1a8e29846aa855d19a234745bc8d0f1626286470c8dbf198e3054564868d1f2a23e46f58c751539351e7b39075137534765898aa714c23bc466a8f131fc6286470c8aa714c23bc466a8f131ece36fc6638c15159234cc62588f9153a209c68e82b91bd53f8e7b38b131a663d8c4dd8c4b13ee36fc5db8cc7182a2b245ed876d1fc6105c6a38dd11ca629d47398c731cea33f454e8a9315721d3c8338ae09b7f362480189ba982b2a9c5058d89200626ea589c9471346133c51089ff137529864a38e4714c20f7c6758a851f2a38ac589867f18f60ab47944b139c8e) (ReplayFast.packedGroup 6 0x3adc5ed89e116c62fd470f4a5d87be32fa727ca171d592a26668855d1aaa3664544907f128e393c1ef8cbf0ace2974544907f128e393c1ef8cbf134631c44f08cd1142e409c603855d1fd62fc42fb8baf0ace28cc5188d5d1bde37cc7188d091d0605947aa8b0914962e646d14feb928e0f7c65f85f7175e2f3c7f58ff5184a18645c98b7f1b45297652e8bf115163a8c7878c731bdd29761ef8cbf1fea29745c98b7716723132727d07f128e0f7c544907f18e233444a38bcf0aba32fc5fa8a8b1ed227d47918e4f1fd6186485190051e263dec5548e069c3f272c4d18e4f1c3e34b450089151c292a26544907f18e2251c79e894720fe31c44f08cd1142e409c4d1855d16f20f7c6038cbf0bee054c4ff89a71a0d2de683f894707be33442ae8b7918e241fc4e58a17204e251c7b48f13200a0ae44fa8bf5175e2d8c5e78cbf1c9e054c8388feb1dae29544c986191c3632bc7248b5b19fe0bcc83e8b089e7b3f9465e83df1d2232fc0a986d7134e33442ae8d55194e251c5648a551e7a2aa47478759183e1e6472449a799a2157424089a693ff0f7c65f85f7175e1e640b282f31d0630945f88b02984b0bcc7418165184a0f7c65f85f713fe26544f08b63179e34b47f58915143e403479690871e4a379476c8f3316b630246974e1f93ea3c8c70f4b7998e22de4638907f13c22d8c75b8bd319a215747c289c51aaa329c4a38ccb142e409c4d18cb718e241fc4f08b631d6e2f4c668855d128e3d7c6358c5907be32fa65bccb707be27fc6038cbf1dfa17dc0a98c5918d614544d78b1b1c0e317c68b8a0f15ca3cdc24088671a0e3a441ad8bb715c60bca65bccd10aba27845b18eb7128e32dc5d78bd302a63e3c62c8c9518d6145409c835b1f16362a65bc3df197d2de65448cd10aba41fc4f08b631d6e251c4d189cb142e409c7af8c5d18d63c545008b791c2a2e4c48a8d2d17860d245f88ba1197e04e465b49af935e26fc70f8b771c453e2e65b8b791725316630c8ba30bee054c7c78d0702ca0bcc73e8c591c6d31c650b8eaca0ff41fc5fd8a1719a215745188a3318e235547568f8b1506086c6cc8f5f18d62e7c0b68ea70cfe30dc7188013086230fa7c5ca171f163ab4668855d1aaa30047f2894717f636644ee8f5f18d62eac0b68619175a0cc46198aef1efe302c42d80fb1d1e3ae4554848b13e63cda577caeb15de36da5d6ca85204538e645f885b1efd3e2e7568bfb19a215746aa8d991ebe31ac0b68f8b1c7219fa7c5ca85204538e635c87251c7131c6668855d1aaa33aa83fd07f19a215746388a59128e3e2c5d68a83043630f465f8f1913ee3e646e28c67156e2fc473d8ff514ba3a6c5c98b5b181e2b347664f99975a3e644388e909f332a0c6338c7b055a3a8a78cc21b15062eb478c8c67156e256484a4f8b99a215746aa8cea98e332f46aa8ceb1d221e9c11d821b150631c463d82ad1d4537165198a310cfe30dc71880130862371278cc21b150629645198a310cfe30dc71880130862371261eca83175a30f43ff84311a7e319a83fccd10aba41fc668855d1e323e2c4fb8a171f32251c75689b919a215747c58a171d5a27dc7cc8bad09121ffc76989cf1ebe31ac2fb816d1a8237ec7524ed39f322eb43ff85f71a823a424dcccbf13722fc44388ff514ba3a6c5c98b5b1d22303c56685bf1ab23b4a4dcc947068633442ae8d55194e2f0c5d6906d137212047be8b931fea2dec63085cd167d3c666aa8d98a0ff32f46aa8ceb1d2208ec65e8e91175641fc63d82ad150a2b2478c8dd711f23dfa7becf7d024a2dfc7a28006939f3c4c83487ff09122eb471b8f2d0cfe0afc22b8ea5149a3d52836ccd10aba35546538def164a41b46b089cf1c1231aa7c5ca171f323e2c62b8cbe9bf731ec6fd4f8b9f1621c44ac8bba9f17251c668855d1f163ab47b48a0f0902399c4298bad128e2a7c5dc8d8315962ee458e8d43181e2e4c6a58be9169e2c226c1c67f09ae3a945848f7d02da2fa45c98d831a962b1a733d09510a626e45d6894720fe399c6b0898d1552304415c89cc9f1732bc2f88f3698af2eb462b87ff175a3e3c2fb8d411f15315e6f78df31ac2315c60e8aaa9f1738dc0b284d71f153506244907f054235027c5c85309023e2a7ccccd10aba35546754f8b975e17dc3ff8f8a9f1f2b2c5dc8baf0bee19342da8f8e9d3b33442ae8d551b31332e6658e9c93e7332c4f98f3c9c8f391c6658f989fd73fac7234ead99963ab464b4f859f0a391a77ecc5b1df92e4e8438b9299a3332c668498d931a316c7024ceb99d6391a65fcccb197d31ae6358c969daf263476b4d999b32391a703cc5b131a381a543cccb1c8e33442ae8d5519d52ede6478e8e9777312c64a4de39cf6002a50bcccb128e285c6f18f2f17e20f7c5dd4a899996391c668855d15112eee65f81391b0d3df65dd8f7c96072c245818bb7177238e428d8e7a9bc7285c5f88de315022e946338d611e5e3e72643c621190d285e6658e4719a2157450b8a871ea235546cc4a879996391c668855d1512332c50b8cd10aba2a1c50b8f2f1d552a1e6578a549ea3332c4a38cd10aba0f7c65f8f511996251c1ef8cbf0ace2a1c67281ad185a3cbc7238bcf160a15ec7f54f519bde30e47a84a899aaa3662755cccb1c8e251c5e78cd10aba0f7c5d38cbf1fd615ec755857b0016)) (q (ReplayFast.packedGroup 5 0x17dc6298fbb0f320bcc2b582df1a1241f45124ac5958a263c7fa8bf11e5e409a562d0051f262b12540c3df197d307660e8ead15022e9456587a71d3a2e0c749867f19552b2e74e8acb197e2a045c190031d26071c83b4c1d99a215746aa8cea95973a745d88ba515022e0c52d8acb183a19fc7708c871c6621548214acb95962e945408c4b1bc632547488a8d1b2a355a748ca811d2238dc3ff90778cfe41da801cc4b1d22400c7788c949d2332f47484acb9d3a2ec452d8b8315022b2c01390770cfe3b8471949b7936e3a725d8cbb11d3b251c74e8afd1f86278450b8b69131e3da479189e913893f0e4a38afd142e263c1ef8ead197e04e47b48fc31b0e1b5c3da909495fb2bf44ee8a17191e2fe45fd89e920d23a425fccafd17f2323c668855d14b22a0c6aa8d9897f32bf44ee8a17191e2fe45fd89e91d2241a68349003197d2fe657e89dd191e285c5fc8cd10aba400c65f8f591aaa36647858bab19b53d667ac89dd142e251c6748bf115fa400c5e18cbf150a323c668855d1ebe31ac6aa8b9f194e41b4554905f176d2bf6668855d1aaa33aa4eec9dd191d27a6010817313d127764ee8e9c9eb333442ae8d551b312aa650b8aa91eb22bf2541c21b150633442ae8f5f18d62e7c0b68c9b1d4e10c469f49dd942e27745b389f5142e2d2c01089e91ed127d64e28f23942e3c8c4fa8f6916e2381a647cc8f150e3ab464c8a171b2a2a368018cbf15022a345c1894719d23e4c5f88b9320ee09cc33f8ee113ee39bc82149f793ee38da64cca81142e400c65f8c9918f60ab47f34d9592663f0c5db49e993d23652647cead19a215746aa8ceb191e2e945408cd10aba35546538f9d1ac241dc55b8a81212d2ade65f8ab70be2251a55bc853156e3c140b68a49148a3bdc5468a1717f239ec5658aad1cf229641bf8b2518fa35443348ecf1c0219bc4b983230f363f847718b2d1b76413c5954c8f9de2323a813c1391b0d323e64a8fc3191d425e5d290971f39285e668855d142e409c83f8a8917f6393c5b189e11f0a271452e894713963f9478b89a3180e3bf483f8a5d19a2285c8138a8917f6393c2ae8b6313c23adc4a383df197e272c65e8e910542268c6038c011ebe317448a8c6b181634b45d0861900da2bb45758aef17e2397c6fe4efd9dfa381c71c821d1d1d272e668855d1aaa36646688a17204e41fc7278a8917f62d8c4f08eb714ba251c4d18c0707be32fc2ae8bd313963d7c48a8c6b1a5a2e8c5e1899317e227ec70d85f716921864683879905e6342473e8f55149a322a52eccd10aba35546cc907f128e297483f8e4f13c2334450b9027128e2d8c5448bfb18ba) (q (ReplayFast.packedGroup 3 0x30745d58cd10aba355465389c51e0629525dbcbfb176e27845b18c1d1756251c668855d17f6402c183900d084a140c6358bd31e2a31641ef8cbe976f2edc5e18e9d179e30c480b8e469e3b3a744a38b7d175e0ae47418a3d1e393a0e5d5879902ca0bcc7418b0320fa33aa629ce9d179e2df46508c531c8d33ae1ef8cbe9e3b3a745e78b7d19423c743ac8e4693c32eac4f08c1c96c72eac5b18c1c979f2f3c5d5ccd10aba2eac6aa8ceaa02f3a745be90171d292eae74e885317562df45c18a851d26059433f902314922ff274ace9d16fa3a5260ecc1d1d5a251c5408e9d19ea2e4c5d3815320f2251c5628e9d14b6) (ReplayFast.packedGroup 2 0xcd10aba35546cc8c1d13c22fec5db8f1313d232f45e18e9d1e3a2ebc5be8a5b128e314c83d81651d062e4c76f8be917d6349480249e193c22d8c60e8bb11d3a26dc5648a5b19a215746aa8ca71ebe27146358bab178e2a2c80a801314a62cb45ca8d0b19412eae4db8b6313c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040000002000040040050200008000000440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040000002000040040050200008000000440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [9,34,58,66,77,102,106,135,153,160,162,174,186,205,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b67,b76,b80,b81,b87,b93,b102,b117,b120]) rfl
