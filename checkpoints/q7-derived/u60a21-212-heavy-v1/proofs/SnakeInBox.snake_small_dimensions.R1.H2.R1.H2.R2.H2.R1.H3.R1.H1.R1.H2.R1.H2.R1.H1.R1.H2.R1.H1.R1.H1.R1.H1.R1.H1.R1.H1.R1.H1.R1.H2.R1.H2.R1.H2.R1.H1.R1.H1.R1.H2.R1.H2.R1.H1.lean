import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 447939044063)) (leaf 132505178546321)) (.fork (leaf 703197093815532109814848192524) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 475054334761) (leaf 70926889590881)) (leaf 671)) (.fork (leaf 57727649128457) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 57219891)) (leaf 53330676293649)) (.fork (leaf 4522451) (leaf 4260217))) (.fork (.fork (leaf 53926305) (leaf 68725718491165)) (.fork (leaf 437603017411) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 136904835915945)) (leaf 69827243532351)) (.fork (leaf 70927023349823) (leaf 112711552966797))) (.fork (.fork (leaf 97318390046765) (leaf 4301323)) (.fork (leaf 4424105) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 125909316690019)) (leaf 56892171)) (.fork (leaf 22541129293829) (leaf 440556167885))) (.fork (.fork (leaf 138003407790235) (leaf 57730333745161)) (.fork (leaf 5014110) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 469148033815)) (leaf 52822711)) (.fork (leaf 51407077454) (leaf 4571545))) (.fork (.fork (.fork (leaf 470893077275) (leaf 55531042086981)) (leaf 106113677910169)) (.fork (leaf 4211023) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 138005287166179)) (leaf 140204578889919)) (.fork (leaf 443643552467) (leaf 4587991))) (.fork (.fork (leaf 4571561) (leaf 117110136316053)) (.fork (leaf 55401045) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 55040553)) (leaf 4260161)) (.fork (leaf 4440475) (leaf 451160662759))) (.fork (.fork (leaf 141304224686273) (leaf 119311441764553)) (.fork (leaf 85214231748619) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 112713163448397)) (leaf 452368769771)) (.fork (leaf 1158785629363652716749034520660) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4440533) (leaf 40133315338245)) (.fork (leaf 4506061) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4555237)) (leaf 4440531)) (.fork (leaf 792339658304644129070137147440) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 455724622579) (leaf 103916265447477)) (leaf 4473301)) (.fork (leaf 70927023611969) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 58039191)) (leaf 461765157637)) (.fork (leaf 53008689) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 55530505183301) (leaf 55024167)) (.fork (leaf 4309265) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 577)) (leaf 53332555767885)) (.fork (leaf 457201197817) (leaf 91818415939715))) (.fork (.fork (leaf 42334217805837) (leaf 41877512257)) (.fork (leaf 55530505150469) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 34637770743847)) (leaf 250)) (.fork (leaf 464449839883) (leaf 99513654517813))) (.fork (.fork (leaf 136905372803241) (leaf 57731139051561)) (.fork (leaf 141304358985975) (leaf 727958917284696616160911966214))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 985462537371051437238592258062)) (leaf 69823350956063)) (.fork (leaf 53205321) (leaf 37933755179011))) (.fork (.fork (leaf 28039358603267) (leaf 139104127393965)) (.fork (leaf 88521223397517) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 140203907735783)) (leaf 134705544077493)) (.fork (leaf 66527500738601) (leaf 476665144109))) (.fork (.fork (leaf 49796268086) (leaf 88521357615255)) (.fork (leaf 35736342732817) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 125908377215173)) (leaf 4358525)) (.fork (leaf 4243795) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 100616656707719) (leaf 136904835915977)) (.fork (leaf 4424149) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 87421711769627)) (leaf 4210991)) (.fork (leaf 68727597867061) (leaf 116008879808643))) (.fork (.fork (leaf 53565813) (leaf 47245819920)) (.fork (leaf 4497955) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 58384671)) (leaf 58384717)) (.fork (leaf 56548065) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4538837) (leaf 871577492225609516479219892256)) (leaf 473980461859)) (.fork (leaf 11545476112387) (leaf 48933703852041)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4366867)) (leaf 752720740753933180650568089616)) (.fork (leaf 99516339658901) (leaf 4440549))) (.fork (.fork (leaf 4571523) (leaf 4489627)) (.fork (leaf 1129071441495703231432567619656) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 85221748859011)) (leaf 639)) (.fork (leaf 58203051) (leaf 134702322573365))) (.fork (.fork (leaf 119311307448517) (leaf 4268551)) (.fork (leaf 841863304062539150880236142612) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 836910939368709853920291733522)) (leaf 95111044505643)) (.fork (leaf 4432411) (leaf 139104933028021))) (.fork (.fork (leaf 57056031) (leaf 4210983)) (.fork (leaf 135805189939383) (leaf 44531361898505))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4424089)) (leaf 70926620958785)) (.fork (leaf 4571573) (leaf 54483429))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 140204577906811)) (leaf 67626341195803)) (.fork (leaf 583) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4588033)) (leaf 101717107974313)) (.fork (leaf 4235779) (leaf 113810124955783))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 5021748)) (.fork (leaf 767577834835439090877182820374) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 58384737)) (leaf 58384685)) (.fork (leaf 48051224604) (leaf 4456873))) (.fork (.fork (leaf 16079800114231795843) (leaf 54335955)) (.fork (leaf 665) (leaf 4260145)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 119311441666201)) (leaf 112713566560333)) (.fork (leaf 631) (leaf 95115071168557))) (.fork (.fork (leaf 55614063) (leaf 4440451)) (.fork (leaf 4407731) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 92919001325703)) (leaf 4342025)) (.fork (leaf 1044890912811712427400822308902) (leaf 470356140827))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 112705378295877)) (leaf 25839664226311)) (.fork (leaf 136901614297269) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 643)) (leaf 931005867666333555936184696888)) (.fork (leaf 4407767) (leaf 4334095))) (.fork (.fork (leaf 4424185) (leaf 172)) (.fork (leaf 54532587) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4522395)) (leaf 45631544647683)) (.fork (leaf 106113677861009) (leaf 4243813))) (.fork (.fork (leaf 435992208065) (leaf 57269049)) (.fork (leaf 138003407855771) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 118207768879239)) (leaf 4325755)) (.fork (leaf 4358441) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 44964896879) (leaf 53746059)) (.fork (leaf 457066963705) (leaf 846815668756377456688769843222))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 53332287348821)) (leaf 136905775440087)) (.fork (leaf 62125695672361) (leaf 55990941))) (.fork (.fork (leaf 54696447) (leaf 125909315919971)) (.fork (leaf 46734143692805) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4571583)) (leaf 99513654485013)) (.fork (leaf 128106594902153) (leaf 4456855))) (.fork (.fork (leaf 55220799) (leaf 141304358969537)) (.fork (leaf 35737416605737) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4505991)) (leaf 629)) (.fork (leaf 44) (leaf 463107498759))) (.fork (.fork (leaf 70925010280529) (leaf 440690401997)) (.fork (leaf 131407143526567) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4407695)) (leaf 56138415)) (.fork (leaf 76425118900227) (leaf 4407687))) (.fork (.fork (leaf 67626206978075) (leaf 132505178579089)) (.fork (leaf 464718308107) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4325753)) (leaf 48934106603603)) (.fork (leaf 130307497500845) (leaf 4440517))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 136904835899561)) (leaf 53331750412365)) (.fork (leaf 931005867408065628105368862776) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 86322064891931)) (leaf 822024830477183337389646970892)) (.fork (leaf 117111747322053) (leaf 4243757))) (.fork (.fork (leaf 139104664330421) (leaf 1168690358751333830316596461656)) (.fork (leaf 1228113899115955198964373258352) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4571575)) (leaf 43432789811215)) (.fork (leaf 4489679) (leaf 4260175))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 72018749874179)) (.fork (leaf 130) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 737863646672391243276268879882)) (leaf 42336097181701)) (.fork (leaf 53332555767837) (leaf 66528440148023))) (.fork (.fork (leaf 112706183635021) (leaf 4342113)) (.fork (leaf 4407759) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 16084304263614980227)) (leaf 121509793849421)) (.fork (leaf 453979579121) (leaf 4227345))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4456849)) (leaf 40133315338247)) (.fork (leaf 473577759523) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 22541666164741)) (leaf 136905372803301)) (.fork (leaf 136905775308983) (leaf 56335047))) (.fork (.fork (leaf 139105067229307) (leaf 14844413698051)) (.fork (leaf 4522421) (leaf 4407723))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1247920940039705221737177874552)) (leaf 4276521)) (.fork (leaf 99515801968661) (leaf 139105066262651))) (.fork (.fork (leaf 119311441764505) (leaf 812149115899509319876720771140)) (.fork (leaf 101716973658265) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4276569)) (leaf 599)) (.fork (leaf 4424133) (leaf 4506027))) (.fork (.fork (leaf 53017886822) (leaf 99513654485043)) (.fork (leaf 57645927) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 42334217674757)) (leaf 98416693764227)) (.fork (leaf 732911281978543932467369525284) (leaf 4243789))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 138003542139035)) (leaf 135805190037671)) (.fork (leaf 16079734143533146123) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4260167)) (leaf 445254361817)) (.fork (leaf 57105189) (leaf 53188935))) (.fork (.fork (leaf 450892194535) (leaf 1247920940039705221737177612408)) (.fork (leaf 80814775779332) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 34636696870927)) (leaf 4325661)) (.fork (leaf 55528894341157) (leaf 466194883345))) (.fork (.fork (leaf 42145980485) (leaf 435857973953)) (.fork (leaf 593) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 70927023824991)) (leaf 841863303177095435342177665044)) (.fork (leaf 4325697) (leaf 140203907735759))) (.fork (.fork (leaf 136901614280873) (leaf 43085619283)) (.fork (leaf 54494462076) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 53331750395921)) (leaf 443509318355)) (.fork (leaf 469013799703) (leaf 4227433))) (.fork (.fork (leaf 4563499) (leaf 463241732871)) (.fork (leaf 4227429) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 464584073995)) (leaf 653673446877058986333161201670)) (.fork (leaf 25840603750407) (leaf 54628696190))) (.fork (.fork (leaf 4506083) (leaf 8246941245443)) (.fork (leaf 122606352326811) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 5021876)) (leaf 87421443301511)) (.fork (leaf 1049843277800734667185862017064) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 70927023808577) (leaf 43488321625)) (.fork (leaf 52883652708) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260113)) (leaf 85218258313243)) (.fork (leaf 4227417) (leaf 134702322327605))) (.fork (.fork (leaf 88521357598865) (leaf 133606032564323)) (.fork (leaf 4587977) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4440571)) (leaf 4489643)) (.fork (leaf 876496006111077417330701516834) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 53975463)) (leaf 4440493)) (.fork (leaf 140204578824383) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 69823216607263)) (leaf 66527500640329)) (.fork (leaf 53332689936415) (leaf 24740957921293))) (.fork (.fork (leaf 4538779) (leaf 57731139264581)) (.fork (leaf 86322065793051) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 139104664461493)) (leaf 4530727)) (.fork (leaf 4391295) (leaf 134702322065461))) (.fork (.fork (leaf 4588005) (leaf 55433817)) (.fork (leaf 4243835) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 58384705)) (leaf 4456953)) (.fork (leaf 4456905) (leaf 51132995575837))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4522493)) (.fork (leaf 58186665) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 673482905652448238364382052364)) (leaf 4260193)) (.fork (leaf 767577834835412069279418597398) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4555257)) (leaf 4227357)) (.fork (leaf 4210975) (leaf 70925010329689)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4465183)) (leaf 53942691)) (.fork (leaf 4489725) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4571585) (leaf 4473223)) (.fork (leaf 4571527) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 138005018534011)) (leaf 4522491)) (.fork (leaf 4292907) (leaf 70925010083873))) (.fork (.fork (leaf 56367819) (leaf 141304358985919)) (.fork (leaf 473846227747) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1129071441495734758279226654792)) (leaf 4456943)) (.fork (leaf 437334549187) (leaf 124808731320451))) (.fork (.fork (leaf 53332690051161) (leaf 56711925)) (.fork (leaf 569) (leaf 22541666164743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 130306155323469)) (leaf 53332690001951)) (.fork (leaf 4292909) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 53598585) (leaf 4276581)) (leaf 53582199)) (.fork (leaf 112711552868493) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4440525)) (leaf 58383297)) (.fork (leaf 45636067449) (leaf 141304224751857))) (.fork (.fork (leaf 58384741) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4325653)) (leaf 133605897429091)) (.fork (leaf 575) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 67627952005219) (leaf 141304224751809)) (.fork (leaf 57039645) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 110512261243017)) (leaf 4555235)) (.fork (leaf 58384693) (leaf 54893079))) (.fork (.fork (leaf 4424097) (leaf 138005152948451)) (.fork (leaf 53778831) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 70927023808609)) (leaf 4440573)) (.fork (leaf 461496689413) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 132505178579145) (leaf 792339655980340863884071403552)) (.fork (leaf 935920755438411884356153589818) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 47380054034)) (leaf 52231030431771)) (.fork (leaf 88521223381137) (leaf 43354087511))) (.fork (.fork (leaf 40132468775) (leaf 698225385127853240133640929290)) (.fork (leaf 44533509398537) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 112707257475149)) (leaf 110512261111943)) (.fork (leaf 140204578660475) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 4407775) (leaf 40134926016521)) (.fork (leaf 635) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 931005867666333557036501762104)) (leaf 136901614280857)) (.fork (leaf 4260169) (leaf 53328528793617))) (.fork (.fork (leaf 4325683) (leaf 58384695)) (.fork (leaf 54876693) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4227369)) (leaf 137997233119347)) (.fork (leaf 1129066605497276867736515969096) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4506029) (leaf 85218258296859)) (leaf 4391287)) (.fork (leaf 132505178595533) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 12644987756547)) (leaf 67627683438675)) (.fork (leaf 70926889607261) (leaf 58384657))) (.fork (.fork (leaf 25841275035655) (leaf 38655893521)) (.fork (leaf 68727329169461) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 457335431929)) (leaf 127008023060679)) (.fork (leaf 444985893593) (leaf 442032743119))) (.fork (.fork (leaf 4489723) (leaf 58384669)) (.fork (leaf 58384761) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54843921)) (leaf 1109271653573455062324326301760)) (.fork (leaf 132503030833297) (leaf 29140078338053))) (.fork (.fork (leaf 109411004637315) (leaf 460288582399)) (.fork (leaf 54303183) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(endC h 59 true (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 62126769446957)) (leaf 35736342749201)) (.fork (leaf 4473317) (leaf 56498907))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4407779)) (leaf 470758843163)) (.fork (leaf 1030033819615609698666218127392) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 57629541)) (leaf 85214231765019)) (.fork (leaf 1143928535577249675705230868558) (leaf 120406925860891))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 452771472107)) (.fork (leaf 24740152582149) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 137996964618331)) (leaf 448073278175)) (.fork (leaf 464852542219) (leaf 95110776053773))) (.fork (.fork (leaf 62125695672337) (leaf 4243739)) (.fork (leaf 136905372803273) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 66528305913909)) (leaf 103915996749877)) (.fork (leaf 70927023825015) (leaf 226))) (.fork (.fork (leaf 69827243728991) (leaf 68725987057741)) (.fork (leaf 138005018599603) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 454113813233)) (leaf 124808194449539)) (.fork (leaf 54663675) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 585)) (leaf 69827243728959)) (.fork (leaf 85214097530891) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4268551)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 53330676293663) (leaf 84122371432583))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4309291)) (.fork (leaf 1104319288879598739917588643902) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4563499)) (leaf 955748349207967563039883952259)) (.fork (leaf 647) (leaf 121506840682651))) (.fork (.fork (leaf 105015642841239) (leaf 110510650499207)) (.fork (leaf 4473315) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1158785629363652716749034913876)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4522431) (leaf 4505987))) (.fork (.fork (leaf 18143082831881) (leaf 55777923)) (.fork (leaf 127008023044231) (leaf 4489633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 445120127705)) (leaf 87420906365063)) (.fork (leaf 53330676293661) (leaf 66526963769431))) (.fork (.fork (leaf 4227393) (leaf 87421577486363)) (.fork (leaf 56908557) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 120406926254107)) (leaf 473443525411)) (.fork (leaf 53823291506) (leaf 141304358985967))) (.fork (.fork (leaf 55531042021381) (leaf 467805692693)) (.fork (leaf 114912724033613) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440501)) (leaf 51944013910)) (.fork (leaf 1247920940039705221736103870584) (leaf 470624609051))) (.fork (.fork (leaf 476933612333) (leaf 55827081)) (.fork (leaf 69827243729007) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 56515293)) (leaf 70926889394241)) (.fork (leaf 1228113899115946189564484649072) (leaf 452637237995))) (.fork (.fork (leaf 4424177) (leaf 4358465)) (.fork (leaf 52229017165851) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 72019286745091)) (leaf 98)) (.fork (leaf 4374801) (leaf 42414448713))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 33538661785629)) (leaf 74225826193411)) (.fork (leaf 53332287348809) (leaf 119307817394313)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 46173003905)) (leaf 4342043)) (.fork (leaf 1079557465668652625655670014100) (leaf 55417431))) (.fork (.fork (leaf 52228882915343) (leaf 56859399)) (.fork (leaf 132507057627309) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 30239724216359)) (leaf 35737953542169)) (.fork (leaf 4334095) (leaf 39192829977))) (.fork (.fork (leaf 51809779796) (leaf 4506085)) (.fork (leaf 140204713140347) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4571559)) (leaf 4391251)) (.fork (leaf 4374813) (leaf 4440499))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 475322802985)) (.fork (leaf 99517413531813) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 461630923525)) (leaf 56171187)) (.fork (leaf 623) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 4292893) (leaf 841863304062557166928214392852)) (leaf 136903762026697)) (.fork (leaf 101716972740661) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 99509896421429)) (leaf 653)) (.fork (leaf 53332690018391) (leaf 54319569))) (.fork (.fork (leaf 47832447049751) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 72018481422339)) (leaf 130304007577645)) (.fork (leaf 127008828317795) (leaf 58384765))) (.fork (.fork (leaf 4456857) (leaf 476799378221)) (.fork (leaf 35738356211759) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 51129505521691)) (leaf 112707257376845)) (.fork (leaf 110511187435657) (leaf 70926889607277))) (.fork (.fork (leaf 17043571204103) (leaf 4473289)) (.fork (leaf 68725718556749) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53221707)) (leaf 134702322458677)) (.fork (leaf 1252872095844639916863203786938) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 56924943)) (leaf 1084509830362490931463398277174)) (.fork (leaf 655) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53762445)) (leaf 127005875314855)) (.fork (leaf 56187573) (leaf 57252663))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4571563)) (.fork (leaf 72019286728707) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 56875785)) (leaf 4407743)) (.fork (leaf 57662313) (leaf 55530236715013))) (.fork (.fork (leaf 114912723574861) (leaf 851768033450220264447797690392)) (.fork (leaf 91818818592899) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 633)) (leaf 4596271)) (.fork (leaf 137997098901619) (leaf 133606166782051))) (.fork (.fork (leaf 35738356211743) (leaf 69827109511255)) (.fork (leaf 645) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 140204578889967)) (leaf 58006419)) (.fork (leaf 4210971) (leaf 106115288703145))) (.fork (.fork (leaf 4260137) (leaf 46440415236)) (.fork (leaf 55073325) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4309347)) (leaf 4596271)) (.fork (leaf 4588017) (leaf 55810695))) (.fork (.fork (leaf 134702591025205) (leaf 26941189365777)) (.fork (leaf 68726792233005) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53025075)) (leaf 4210999)) (.fork (leaf 4276565) (leaf 4342033))) (.fork (.fork (leaf 43756789853) (leaf 136905641074869)) (.fork (leaf 455456154355) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 54499815)) (leaf 26939175854089)) (.fork (leaf 18143888236565) (leaf 432904823479))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4506023)) (.fork (leaf 46732801122309) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1044876405701877051850725834790)) (leaf 1247920940039705215139034103928)) (.fork (leaf 120407060602907) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4424189) (leaf 106115288703129)) (leaf 140204444672231)) (.fork (leaf 58399683) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 106115557138605)) (leaf 469282267927)) (.fork (leaf 50601672770) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 653673446877058986333161201668) (leaf 4538755)) (.fork (leaf 80823433846787) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 649)) (leaf 1084509830362490931464203714614)) (.fork (leaf 44535388905489) (leaf 57826173))) (.fork (.fork (leaf 4325757) (leaf 4309293)) (.fork (leaf 4555177) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 137997098901595)) (leaf 55056939)) (.fork (leaf 4522497) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4407791) (leaf 681)) (.fork (leaf 53331750395977) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 67, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53332287299657)) (leaf 57088803)) (.fork (leaf 42334217707533) (leaf 133))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 95115071037483)) (leaf 106114751766697)) (.fork (leaf 99517816021045) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 53332555702301)) (leaf 55958169)) (.fork (leaf 58022805) (leaf 5014111))) (.fork (.fork (leaf 95111044505613) (leaf 69825498701855)) (.fork (leaf 615) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1049843277800703140339202981928)) (leaf 114912724066449)) (.fork (leaf 64328477483107) (leaf 4522489))) (.fork (.fork (leaf 4325659) (leaf 56351433)) (.fork (leaf 871577492225609516479488393248) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 99517815234611)) (leaf 91819355463811)) (.fork (leaf 52212482138) (leaf 4243797))) (.fork (.fork (leaf 135805190037703) (leaf 136903761928345)) (.fork (leaf 40134925950981) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 625)) (leaf 55253571)) (.fork (leaf 4276601) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 42817151055) (leaf 109410601984131)) (leaf 455590388467)) (.fork (leaf 132506789388457) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4555239)) (leaf 114912858317001)) (.fork (leaf 35737416622125) (leaf 53328528777233))) (.fork (.fork (leaf 4374827) (leaf 58384727)) (.fork (leaf 792339658304644129070137081888) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 112706183602251)) (leaf 120407194820635)) (.fork (leaf 136905641205941) (leaf 4456897))) (.fork (.fork (leaf 110511187370119) (leaf 121510062301261)) (.fork (leaf 4276533) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 135805726941411)) (leaf 95115071070253)) (.fork (leaf 448207512287) (leaf 4407707))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 66524279119913)) (.fork (leaf 136905372803303) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 58219437)) (leaf 53331750412361)) (.fork (leaf 851768033450251791294590943256) (leaf 136904835899593))) (.fork (.fork (leaf 88520417992845) (leaf 14844816416771)) (.fork (leaf 48856629288) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 29139004465157)) (leaf 103915996995637)) (.fork (leaf 641) (leaf 132506789404873))) (.fork (.fork (leaf 4538769) (leaf 66526963769417)) (.fork (leaf 39033266823171) (leaf 4374837))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 121510330736797)) (leaf 454248047345)) (.fork (leaf 58384725) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 128108608430249) (leaf 85221614641283)) (.fork (leaf 807196751205662006868798095366) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 1105924)) (leaf 132506789159081)) (.fork (leaf 141303956250817) (leaf 69825498701903))) (.fork (.fork (leaf 22541129293831) (leaf 4374825)) (.fork (leaf 1015176725534081272640691126410) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 114912724066501)) (leaf 140204578857083)) (.fork (leaf 7194383321030331514884) (leaf 53401953))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 473711993635)) (leaf 34637770743823)) (.fork (leaf 747768376060085868192602570766) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 443777786579)) (leaf 4473241)) (.fork (leaf 4456839) (leaf 41743278143))) (.fork (.fork (leaf 48453926946) (leaf 48185458718)) (.fork (leaf 56531679) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4571571)) (leaf 40134925950983)) (.fork (leaf 132506789404841) (leaf 4587993))) (.fork (.fork (leaf 55450203) (leaf 24740957888517)) (.fork (leaf 47830836371463) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 141304224768237)) (leaf 1049843277800734667185996464168)) (.fork (leaf 120406926319643) (leaf 38521659407))) (.fork (.fork (leaf 70926889525313) (leaf 4235779)) (.fork (leaf 4301323) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 2163392811492445440261135065858036871672676356)) (leaf 45501833335)) (.fork (leaf 92918464454791) (leaf 478410187567))) (.fork (.fork (.fork (leaf 56679153) (leaf 4473257)) (leaf 1129071441495734758279361364040)) (.fork (leaf 1223161534422098876556561989742) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4506057)) (leaf 926053502972486242928262037558)) (.fork (leaf 127007083520135) (leaf 125906229502117))) (.fork (.fork (leaf 4391269) (leaf 53002939)) (.fork (leaf 434515632827) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 97318389293101)) (leaf 1158785629363639204299945443412)) (.fork (leaf 137997233119323) (leaf 64328208916533))) (.fork (.fork (leaf 54352341) (leaf 15976151900248694787)) (.fork (leaf 1059748007188411278803332268172) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 132507057823917)) (leaf 53332287332425)) (.fork (leaf 121509793800269) (leaf 50467438656))) (.fork (.fork (leaf 31339772813353) (leaf 4276579)) (.fork (leaf 99509627953173) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 67627817787491)) (leaf 965653078595662189055595044870)) (.fork (leaf 4243837) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4506097) (leaf 49259331630)) (leaf 4456945)) (.fork (leaf 53959077) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 69827109511223)) (leaf 66526426882133)) (.fork (leaf 113809185431687) (leaf 26941055115281))) (.fork (.fork (leaf 122) (leaf 125907840344261)) (.fork (leaf 940910596906454227163330347068) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 46734412161093)) (leaf 46843117578)) (.fork (leaf 4530727) (leaf 4424081))) (.fork (.fork (leaf 57285435) (leaf 35737416605713)) (.fork (leaf 4432411) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 437468783299)) (leaf 4571537)) (.fork (leaf 4588027) (leaf 4211027))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 106113677893785)) (.fork (leaf 29140078370853) (leaf 69827243663455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 15971647750865510403)) (leaf 4587989)) (.fork (leaf 124802288099427) (leaf 35738221977645))) (.fork (.fork (leaf 58384681) (leaf 54680061)) (.fork (leaf 4497955) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4374849)) (leaf 4571547)) (.fork (leaf 57613155) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 4325685) (leaf 62129722466349)) (.fork (leaf 139100905971885) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 88521357615247)) (leaf 436126442177)) (.fork (leaf 95115071037453) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 94018647187587) (leaf 4522419)) (.fork (leaf 35737953558581) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 7129)) (leaf 871577492225609516479488393296)) (.fork (leaf 4538777) (leaf 467671458581))) (.fork (.fork (leaf 107211712913411) (leaf 141304224768245)) (.fork (leaf 4210987) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xacc09089c115cb0dd457281e49623121c0f24b098f7e29e45844b0f84a61af45318a670f852c3611a81e496171efc584c82103c92c1656088ff13c6277c12481730c5e2b1a583caef12e625c44b58b0712e225ac57c8269145e28cc582858e960f22f45188a3704d2163c32180a4960b2bd432182311607226c580c51d11bd2bfe55f87bb11ee25d44b98059072a1ffc22f88bd0df60e0457ec81b075d2bee4a5821495f32bbc18f80a50d82190c28e858f11be28e41188af495ef156429183e5138200cc1b6825b0566048453b848703c92bd643d8af5126224cc3ff845f00e6108257acabf0f76039c37d80730ffe24dc22f4ad5958223fc12481730c5e2b32579caeb15de2bcc256889b0a3a1e340528acf11be08c40398ad508be2594519826895ab1764256889b0a3a02943c68ad495e72bbc575878d095a02944b4896f15e309a4517858e95d71764577c1f10ec208c443d8aed15de24cc49b8aea95df2bbc14886950ec20bb411888bd00e6281c22f4aef81ce10843dd8abf12621ffc5008a0308be22f42d782ed0d292bb649a893915d723dc55f87ff15d31bec3dd4ae7854e0db41f24ae5890e1bfa571c3dd063e03ec35588fb0a7e031443080db0f592b7e1ee8a3b146a2b7a570c7bf0ab2208437f8ad695bf2434018857915bb163c4b2826895b70ebc22f4ad982be109c2d9848715af0dd453881e495ab163c5678a3911be117c118807295a321d45684ad38b522b4635383c0959f2b3c4b2896d04d228c445e4acf8b1e28bc51b826912ce22f2566caa1154a2b2e1ea89db0d692b264ee89e1158f0f5454f86b4958b2244561c837158323fc1834abf8c4e14ea55ec30d09a12aee25084d0957320ec2684ab78ada134255ac6b309a12ace1e884d0956300d42684aaf919e1342556c5ff09a12aae10d84d095531344436819e954f134413e819e954b1344207819e954713443d4819e954313440d2819e953f13441a5819e953b13441f186e29537134405486e29533134445086e2952f13442ee86e2952b14c42cc4a93840a1662548c38b0b312a3e0298598951b23bc2cc4a8b8a2a1b8a544c1e70dc52a1e1bc86e2950b00e43714a8391ae1b8a540c6070dc529fe3ac86e294fb19743714a7b8dc61e6c2054a798dc609ac2054a778dc61b6c2054a758dc623042054a738dc617d42054a718dc61d2c2054a6f89a207040664a6d89a20d640664a6b89a2006c0664a6989a224540664a678dc61bb41a24a658dc6104c1a24a638dc6035c1a24a618dc61eac1a24a5f910e166252ec2c30b31296e39d859894b3048c2cc4a578fde166252ac5270b31294e1b7859894a316642358278949f16640a08278949b0ed40664a4b80f20332524c87f0199291e2d880cc948b194c0664a4386620332520c3f7019928fe06688b30f4528f606682cf0f4528ee06684570f4528e606687fd0f4528de06685330f4528d606682070f4528ce066838d0f4528c606680550f4528be06688f10f4528b606686f1068928ae0668415068928a606680d90689289e06687b106892896320859894470c742cc4a21868a05fc0664a1f868a21240664a1d868a15dc0664a1b81ca0d1250cc7b90689285e2738344942b070c1a24a1386b60d12508c01d0689283e48b8344941b19441a24a0b868a1fdc0004a09868a07fc0004a07868a0e1c0004a05868a013c0004a03868a187c0004a01868a0be400049ff8882067a4fec7df033d27ee289819e93f3078c0cf49f786e6067a4fac8d5033d27ce301819e93e30b8c0cf49ef8506067a4f6c6eb033d27ae0cf892909a127a60cf866509a1279e19e819e93cb067c43184d093c7067c13784d093c3067c20184d093bf067c46384d093bb067c16d84d093b7067c3a884d093b3067c3b1840a93af067c241840a93ab067c0ae840a93a7067c40f840a93a30eec13c49cf810a09e24e6c5bf04f1272e2c6840a9393099c20549c78816117437149c5881614e437149c3841a102a4e0c40b047e1b8a4dfc19f024a1e8a4dec19f0fe21e8a4ddc19f0a521e8a4dcc19f03f21e8a4dbc90b04f126d60b182789367208c13c49b18abe09e24d7c23904f126b634f827893570ee413c49a98b7609e24d3c29704f126963818278934709e40338598934309e44378598933f167413c499d84f209fc2cc499b84f21ba42cc499984f2135c2cc499784f2069c2cc499584f2249c2cc499384f2198c2cc499184f213242cc498f84f2031c2cc498d87be09e24c5c4bd0f4526260c587a2930f21543d1498587e61e8a4c1c0b70f45260647587a292ff0bec3d1497d8f461a8c066497b8f46020c06649798f46221406649778b7a1e8a4bac7a30e0e03324b9c7a301de03324b8c7a309ea03324b7c7a306c203324b6c7a3004603324b5c7a3120603324b4c7a3062603324b3c7a30efe03324b2c7a3094603324b1c7a308b200024b0c7a3026200024afc7a30a6e00024aec15104f1256e40a827892b3153c13c4957844e09e24aac68d04f1254e1d1827892a3000403787a2929f00042d287a2929b0edc000494b80fa00024a4c8830001251e2da8000928b18c40004943861200024a0c77b000124fe00087d7068924f6000850b068924ee0008753068924e6000880b068924de0008545068924d6000839b068924ce0008065068924c6000886b0689) (q (ReplayFast.packedGroup 6 0x2eb45694c999786041264bc8b511e52b465058a090ba6129c27c808b0c4625ac63d8c4f05ce0b443cb803698f7026c3c387c70d4a23cc63d874295a70ea43488ad3024e2b4264acbc303bd324e48d8c91852a2b160af8c5198a2096c0198ac515aa0a9a647cb3b0a7932362b3842b0c72026c63982510f0e078403587c7115a04f441582cd02960a141014c7381361e1c63987c69917159c088842b191318e435d4c6998d215a2643caf7084d321604d87870f8e1a9447988b50caa00da641c639071e32062b3842a98ff1e1c3e386a511e61d0c3cb803698fb2c2c63dc797006d31e6128806a98ef0db4561809898eb214c39a4c738ace20ac215814b0c7231bc128828500d531c625d862098df234c5ba860098db1b743a64c6b913612b421a883318d301743d6813918cf1bcc632c4c707f9318e4b28a3b0b1e1eb45ec86f3086a131c4198c6187fa04e402e4c5f95460f54573c7e315822b9c2914c199832090a62ecb8d14be07ea516ca2d14ce29b454d81a898b703ac42d4c5992ca28ec2c787ad17b2036c21a8c5790c2315635580c50a7e23ea629c6ff0981314609087e2989f259451d858f187a1eb2626c06d11da30dc3444c4b988a13843d64c49936e25e43fc8685188f080443e899e988b1644621c8c30426310631483c315d530fe47b87fe987b2f6421a86ab11f614fc062886101b61a2c0f485170a9a105c379833b098e1b741fe874d02720e6402e816f0ad2223c15080310c860f7444d811d0a3a2b3c40d8adb117a237c1188c09050d30ee3e38786987312ec0d04c378e3e0b3261ac3970ddd30ce19f87ea9863113408f4c0b9446302a617cb5f033530b653c81e498571eb40d886f30f39309661289310ffe108457984350d5623ec29f80c510c2036c3d64c2993d20e7a506c4cf141a09d2613c9b71636229c1004c25957e1eec0738af3086a1aac47d853f018a218406d87ac98472fb445e4c218d561eb447d80db0a7e21840624c1f9402117a60ec51d0d8209a260dc243183323ec29f80c510c2305e06d87ac97eb2fd44974c1597820a143fa8b5d0289301e1a38c070325304e60187ea982309d403686690e3e1a22607c09f181b0d7c1a04aed970a1e8256dc93b15b62bb2567c31f0c1e0e0428e889b0d82190c5674c0b8bf2064a604ca0514122bd2603c853036d30163ed84bb0129300e19f892e98031c7c44e4bff86be0f125fec4bb09bd2fee2fc873297f30b345fbc71f03c12fd619f801295f3282c50488bd127625b4576845f15f20ebc567881b0c862fc43074bf3807a1a2c1bd8287140a282457a818f04622c4421a86ab11f614fc062886101b61eb2581c96512ce163c45e864316052fc644d851c97df2bbc2568435031d2fb646f823095d7063c3e7818115d52fae53a8a7906ea079441080ea97d30f541598ac117cf0a9c1b64be597b61ad25f1c28715cb29d453c8ae497c30924153836d07ca148c3f14bdf887615ac1ea4bdd83d2026c3c387c70d4a23cc45a84c10ab22c24213833307f20e3c2b3842b0c721aec088828697b723fc3174ac1958205ca561cac301252f663c68aea95df02945774bd78c4e20ba5eac09111152f4e2e3829c97a31c442174bcf81ee1f2a5e6c50103b12f2e1b4802c97930c6c3c54bc7895605ea5e2c8470ae92f0e12986bc97830f6c0514bbf913217525dec2b70e5d2eee224811697730df401f4bb791b6182a5dac2e90eb92ece23c81549763205c2a84baf84561a3a5d6c3a700e12eae07187b4975313940de4ba786aa005a5d2c9130c952e8e1948790974321442c14b9f84ba1b3a5cec3ed01612e6e2588ad0973306145684b97909a2b425cac57b15a12e4e12b8ad097231b245684b8f8c4e1a1a5c6cad1077e16625c5cad1011a166252fca5f15a12e2627e8ad0970f07545684b8586ca2b425c1c02915a12e064838ad096ff18ec5684b7d86322b425bdc78915a12de62548ad096ef0a2c5684b7595a21bd45694b7395a2106c5694b7195a2037c5694b6f95a2138c5694b6d95a206ec5694b6b95a200545694b6995a224445694b6795a219245694b6595a20c9c5694b6395a212dc5694b6195a21abc2cc4b5f95a20f2c2cc4b5d8b422b425adc28915a12d66313845306892d5e3378ad296ab0e0c5694b5380862b4a5a8c8e315a52d3e3098ad2969b0bc45694b4b95a600bc13c49b7936e2b4a5a4cad30c7e09e25a3c5d715a52d163988ad29687112c5694b4182322b4a59fc7e915a52cf60f78ad296770dfc5694b3995a219345694b3795a20cac5694b358f262b4a599cad309722b42598cad30da22b42597cad107de2b4a596cad301662b42595cad311562b42594cad30bca2b42593cad311ce2b42592cad304aa09e2591cad30d8609e24c6c98d15a52c86569826515a12c7e1fd8ad2963b02fc5694b1b916e2b4a58cc74515a52c5e2e984a709f21a9411e87c702961e1c3fa83d900d52b8e571811c962b1c9c1434afd867e123a562cac5158223fc0198509054e0acc12481730c5e2b2257cc31f141628245028af90d8222f428e893b15da183c57e845e96232bac57784ad0f1a226c052851d11be2b3a589c7e30bda13045848a7b14f229d429183e516262b0447f8ac514f629e41248173160a18bc1738ac907f20acc1998509084e096c0908b1096270a9c019836d04b6) (ReplayFast.packedGroup 6 0x319c3554caf971a2a545cc87db182a0ab4642c33f0a2133063b68ced889a000a568cb0915a131fe6208801018a218406d87ac998b26dc4bc81d3128625144a08cc5178a31fc5e086cd040214b409582a9079e1d1c13d84d51256275c5ab89c298ff33145e2809b0f0e1f1c35288f312d6074c3e484fb0bc2250c4a08b2318fe26544e8887d189232c462388930552127456b842d0012279c4fa8ced19820b9c2ac8427190931fe628896b177216044538c7f195e270466d4caf998a2ee44538581192217844b58ced05ce026c3c387c7006e007c1fc838f0ace20ac215814b0c7209443fa806a93eb18f44fa81d699db026c3c387c718be156421380370caa17b41c78567105610ac0a5863904a21fd40354cc38dde05d41cb4cc59286074c4bc8941136e331436682010a86026c3c387c70d4a23cc4b58bb9139e274456b894312f225044db82010a5a0aa43a389c29773250c0e98979128226dc1008455049601142a3852d05521fec1ff896b0f9213ec4a28b231266267c242898f118a2ee43948676998b3144662872901361e1c3e386a511e625e44b581d30f9225046618ced1382278456b8ad90a86309c6578ae119660b9c45a8655006d33b60e984fb128625045918ced132a273c65882a90e8e270a676cc9118a23314394809b0f0e1f1c35288f3136e25e44b581d30f9217844a18941173a32a46768c5f05ce22d4660849d0a8608045e38cb7006e007c32a83f9084e0e3c243856710560794215870d029618e411087e304a22bdc03582a7050a125c3f08ac104060f541668b99115a078460a4cb792d6317c173803719222b1404d87870f8e1a9447988b5003e19541fc85b3071e0dd42b38a930e1a32dc1104ced998a1ca42f08b9d12d6026c3c387c70ab2109c35288f319da2f8c63d4ced85ce22d432a8036998726dc4bc896b128625144a0893313a21604661820099c70acc3f1836d195532a64bc896b128a25044998c27114e330e29684550552092c3fd8045198612125f1ca6d12d6026c3c387c70ab2109c5f18b0b006e19542f6838f0ace20ac639842b0e1a052c0f08639044222b412882cd00d60a1424b87e1040532361fa8c3910cd2f8e35288f314d20b9c45a8655006d31ee04d87870f8e1a9447987430f2e00da662c09b0f0e1f1c35288f312d6074c27d894312822c8c662899513a2273c6588c4705522b5c3a389c2998b247c04d87870f8e1a94479896b03a613ec4a1894116463314628891f01361e1c3e386a511e626dc4bc81d3058217844a18941173a24cc4c788c507fe09b415483cf0a5a17bc1008c27178e160463d89c113c232bc0c78be318a2270456c8ce50caa00da63dcc7b18be32344b58c5f05ce270c65480371922314404d87870f8e1a9447988b5003e19541fc8427071e121c2b3882b03ca10ac0a586390fc61aec1288af7022201ac153854d1582338c1ea4c8d850e298c5338b13071e323263dcc7b031e026c3c387c70d4a23cc6728559084e195401b4cc5998a311c24e8ad717c2074c4bc8941136e2c8c27d899f0a8e092c22a8c2718f61564213894303a625e44a089b7164613ec4cf854704961154613896b198a026c3c387c70d4a23cc6238ad7093a33b467582e7116a195401b4ced8d361efc0c784c119c933ae5518aa907aa0acc3f1856b0ce633a621d8ce7921e228a633cc6711f532be04d87870f8e1a94479896b098222d465782e699170e3c6454c7b850e2c2463d4ce592d625942f688b5071e0b9c2b38a3b0856163c3d6863917b21aec21a81110d56153447d86f318cb31942314ce395d60a145cc87ad0de6131c1fe846311f6090c19b817711da0b3445681e1182933864338cd100a1319e2318c670f59337e3c383d8988f26dc4bc8c4699bb337458b837a99bb0a1c5028c250d162c5c01e4cdb95b22b846428cb305cd3366248870c98ff31fc04d4c478a8611a46234cd78d6a33563bc86b099a7274c4eb800499a302e4667c135068d33361fc838e945b2efc5164c1998322baa665c33f0bd532ce4f08aa3154e0f5435a8cb30fc52b5e3a1885b13822b5c4f08cc7098222d41738aa3154e0f5435a87e30ef219cc664c6b111461f543c74ad783921a6c11a80eb15ad331e564843b0c8e0f944e08ae10a461f8a564c49d079a15ac3bc8ac8998b26dc4bc89d10b02267c10085470d321152563c43b079a15ac3bc8ac6989b2d846264cc3977219da65bcc91158a026c3c387c70d4a23cc45a801f0caa0fe42d9838f06ea159c415842b029618e4128806b00be21c465b4cb1936e25e4296839d188d2f865f082b3154232c43f14cc197c20acc3f18aa11963148c65883d4997f0a843214cbd829601ac2488251085618e262fcaa918be0aca65dc6550bd932e6248842a996f2d845cd8785189931e631c8c789837306c5754cb584be22ba657caa3154e32bc1ea86b50fc62b84659cbdb0a4632c62b583e50876191a657c09b0f0e1f1c35288f30e861e5c01b4cad8ce61a6a655c3e50a45313e51e8a3f189e063a60bcc1710c132a6648813d006e01ac00f825107f2320a653cb8d0fb5306e5768c1b066d2bb65af8aec994b026c3c387c71056052c2b3842b0c720944035828511da1d0416682c9115a248c0f08c73153629f2651c35f053132861508139193f01742b44c9d8272326e02e883295a7))) (q (q (ReplayFast.packedGroup 6 0x130265bc559084e19543cb85ed1612322e6458286988f2f443564cb18ace1c341104cab99561f8a624c7ad0de6131a4cac09907aa2b042e54c4d972618dc6264c1187f20ccc5628ce306ea0a9c2cf8ac107aa2e5c3c28c4c95870abc0284cdd8a220cfc0534ce9954e2aa435a82b30fc61de433983cd19d1331621d86b515b31de41e64acd893a0924153864706da10ec15983cd0ad61de45664ce3884e2b142ac837514e6338a5dccbe10ab2109c19985ed07f2130417387bf19d61a6a646cb1b03a625e44ac89b7191a1b34100852d05521d1c5dc89cf128a04ac1e7827b1386334e5e08cd2988b13846224c43832a310a620c80118813246648801e95d7090c5754c5198a22b62649cc9304c52b1656285b299b731442434c8d991a336c66281d30bc2250466e8ac3031d33760c78cdb178a25ac6628c4f05ce074c3e484fb0bc2250c4a08b2318960e8466e88f3116a30444ca887d189232c4623889305521274216800917c2279c2ac89f5084e32da608cc51192225ac6628c4f05ce178466d8c4b0742337447988b517e6174c25382c118d60cdc5c28b5f18ce247c3948c11029625940e987c9173e2e744988ca9196e109c24381e514f20a1c28b868b184a280450187770f5a30f42c78475006e007c1fc838f105603cc1108097049e107c4338c0d0df12b0e62889c115b225ac62782e712f2312c1d08cdd11e622d456b8cb70a86309a65bc655006d30460c78cdb178a25ac6628c4f05ce074c3e484fb0bc2250c4a08b2318960e8466e88f3116a30444ca887d189232c4623889305521274216800917c2279c4fa8cb698232b1462882c1198a31ac19b8b8502522d7c633891f0e52312c4db81d30f9213ec4a1894512822e745918bb919522f1c65b8be1093a2f6c466819d188e143c01b8655084e16cc2438c11138a079453c87e3050e2bdc28b82a715861a2c1128ac1013230941ea8b4f0eee2a7c5c68a9517321e6435a8bcb1986219c0b08c05034130465af8375152601a45cd8a59062e304265bc559084e195401b4cdb991a25ac66289b712f2074c27d8739058217844a18941173a2c8c66d89d313b232dc4ca887d188e080456b8ac9025623cc21d83cf0d4a191c1ab87c707ca2cd43c38b3715a2063c6258c670742247c5f987290ba60f64253806b09f203cc110823d029625ac62782e718960e845f985d3094e13e4045862305a2216c24b828518d60cdc5af897917422fac14385170d16309408582030bd622bc05c8b5d07e2097c42987d30eda0d1c0448a17148e1e8452a8322996f336c5dc88a7196e2ee40c78c51173a178439c8cc519b62f1c45389c115b227644eb89d3138e25ac62782e7136e250c5918c4b18ce0e8448f8bf30e52174c25384f90116188c16880370caa1e5c45a8cc711e60b743528b350f8e03cc59b878704420f640358285092e2b9414385170d163094501810b04061d0416688af16ba0b24456825f01a607843b68ce0996f052c628896b198a313c17389c115b2312c1d08bf30ba6129c27c823d11e622d432a8036991b27442c08bb895a3148c3f14cd799ae1f525f5c9c117d52b9662889c115c9336e0e984fb128625045918cdb132a273c65882a90e8e270a66dc18f1922314466d89c51772229c5e3896b198a313c1738739058217845cf8b9d1896319c1d0891f17e61ca42e984a709f22b4401b801f07f20e3c6468c4f03d215344b28935126232dc14385170d16309460c8a0114060cdc5c28b5d19ea31ec3d681e1187a22b42c7816b08ea022267acb5d170a280c5008965056633d41538ac107aa2e643d68c3d0b1e11d4044882902d60b2445686f901a6248c0f08a7d05c21ddc5df8be3035133d61b683e50a461f8a646c14b047a20ac47987c701e622d43c382210caa0f64213806b090e125c0f28a790fc20a1c28b868b184a306419b8b5f170a323257cc8a3121e0aca635c1e90a9a105c19d86dd0e9a0e6424a8c1918d60a84345851d0a2e0a1c6048bed15f13386637808911b206a2568c96b198a313c1738c4b07422fcc2e984a709f2022c31182d118ce247c3948bb9114e0b042f08b9d0ab22b4421382870a2e1a2c6128c19066e2d7c5c280370f2e195458588b50eee23cc35287c701e61e1c11083d9012e01ac24b817719c132360bb80510eee3232679c003089a199a66dcbb9114e2f1c6628739058217845ce8037031e31444b58c4f05ce2e7c6258c670742247c5f987290ba6129c27c8cdb029608f447988b515b21952678c28719df145c3454cdb98960e845f9896b189e0b9c0f4854d12ca24d44988cdb196e0a1c28b868b184a30645008a03066e2d7c5c28b5d19de0a9c5608ad507aa2e345cc87ad187a163c23a8089105205ac16488ad0df20fa4069892310e607845bb814505c22c9c0348bbf015a29f40d4849b17c533be5ae8a03140225943d68c3d0b1e11d4044816b115a078463d82b306da0f9429187e297c70f4c20f4c7b952e2a6c1704cb792f228245058a6114ce302445e8c6f04620dc40f088df059222b428e86d702d631ac19b8b5d170a02245238a4099b7174c25384f90116188c16887970ab22c2421386ff050e19541ba8517116a2a4c0348b9b0d1623cc60c86a5066e1f1c079878704420f640358497004a3132633c1e90a9a31fc3458517050e30241188b11086a) (ReplayFast.packedGroup 6 0xb52619cc330f3d31fe4d489b10dde204c63f891e97bb25ac1738c4f01361e1c3e386a511e625644bc8bdd19ea150c6134bdd99ca32345ee8d15135226c4377881318fe247a672cbeb0f7e1a6c0c78c4f01361e1c3e386a511e61d0c160896b19ca0cdc6328cb315ae318c2a1854d196e33a401b4c6598ca313c04d87870f8e1a94479896b05ce0b04672833719ce33d43d68c4f01361e1c3e38b1b12b21a9447988b515d623ec6468cfb135200dc616854d0de6131c1fe8463123d339e6328c4f01361e1c3e386a511e625ac17388b50ab2109c32a803699d325e44ac8c26999b1fd40a58037105632446664c2d992219541fc8c8b084e336c6164c6592d60b9c1608ce5066e2bac47d8c4f01361e1c3e386a511e63234632895912f2150c6134c6599ea2f742a68d1513521eb43798c65123d2c2e1fe8462961b10d45ec858e99cb2fac3df869b031e313c04d87870f8e1a944798c8d058217845ce8959163626dc4bc896b12ca339451d8a6914da32cc2c787ad0ab22c245ec8427050e10d419986ab017a23ec104816d0536009c56b8543161a0804585809b196615642138ce900d6094431c842b0ace0e3c2f68655006d2c2e585806b108604442a686f3098e0ff42318cfb1352247a672cc4f01361e1c3e386a511e617844b582e719ca339c67a8cbb16362564627896b05ce339404d89b712f2150c1008ceb0f0e1f1c4b582e70fea00dc64883f9071e20ac366814a99d72c6c4ac896b05ce313c64682c10bc22e744bc89b70a8608045e38a5516be33ec36689b5027a13dc5488275125e0d1c1f888530fd602e40238af717c6014401b8a85192233346524cbb80d6094431c842b0ace0e3c1fc8c91006d2c2e2ac842714aa2d7c58582750cd222b40f086cd18e600dc65d838e99d31e1c3e38cb30ab2109c3fa80370caa17b41c7882b0d9a052a56bc49d15ae33a44ed8cea961b25644bc8543184d33d656b8cf495ef00942cf88ec98a327046284ce395ee338a673c09b0f0e1f1c35288f312d60b9c45a8559084e195401b4b0b82ee2c2a672cc4f01361e1c3e386a511e625ac6728ad719ea2fac52a8ce512d6313c04d87870f8e1a944798ad716be0b042f08b9d12b225e42ac8ce7084e10ec19983cd07f21de41c78567085618e4128806b161a26644da83bd184e229c654852d0ff20aa44498009085a312c4ed86b509ee2a4403f8275125e0cfc09e87eb05e52c366468d1498972d7c62587eb09ee0fc449782749a23150413d4ce592b225e42a18c2697d7313c04d87870f8e1a94479896b098222d41738cb317d52b0e0bb8ac299671f8c554852319660f925f5c4c112d6313c04d87870f8e1a9447988b505ce1d0c3cb885b12b22c6c4db8979006e2fac627809b0f0e1f1c35288f30982063c6728d111352247a5f5c28714f22fac5868c6713b602bc67b8ce898cf25ac627809b0f0e1f1c35288f3116a0b9c6758c670939312e4b58ad713ce1bdc015813d09ee2a445ea82f295af277456b4d11989e026c3c387c70d4a23cc3a18797006e323468a4c9d87fa327419b4d0986be027a659caa71965319e2a1895912f2309a659ccb313b6277435a82b317b6317e1b68249054d32ce6598c5e99f31fd46394c4f974e313a673c7bf10421a6c0f28a770fc60acc6738672989f25ac62782e7191a256458d8cf9007a145c2e98287094e13e40c7808b18ce188c48f82d11352216c67d8d151a121f8c21d8ac9159a0f942918b091a2133e664682c10bc22e745d08959163626dc4bc89650d1631fc48f89a919f633e40c78c4b18d6343c6868c251a020cdc5af8b851a262ec46478d151a2e27742c08cf504021eb43fc8c3d01b6224c2c78c4311ea06c4416817101fa331c23a8559084e312c1d08bf312d6313c173893106820b2437c8d050d4a23cc45a8655006d34162e984a701e6341411086a9083d331e52c87a09a2f345c4db868b18fe247c4d48b1b12b2323467c818f189634046898bb1191e0b046358337184a33ec4bc896b1262331c3d680db188606c40b88d1b038a080429682a90b9213c400489e701f230d44f987d1061d346e345818f184a0b046358337136e31fc48f89a9163625646468cf9189634046898bb1191e33ec68b8cc70f5a036c62181b102e225ac5d08931105a189415485c909e200244f380f9186a27cc3e8830e9a332d544954d1798960e845f9896b189e0b9c2e984a709f2022c31182d10f2e32343458c7f123e26a401b8d15974225644bc8835184e20b43fc854911e9344e0c78c4b1a021bbc6868d0f12ca1eb461e85210b1d33e65d089b712f2118416a889304961fe41c88cf89a23174c25384f90116188c1688797006d2c3658681c89a1b28045048d0c9a1f280c5058d0d99e2309261bcc371139342e21d83cd0ad61de45654d098fc629ec53c81c90c8e0f942918beb0566243c0f288a31a0f19cc11a4d058ba6129c3e380f30f0e08841ec810b00d5340e35280f29a0307a44098225184a145c5028286991f323c3774ae195c2130267fc2a90012279a67ec7bf0981323e1b58c8e99f72e844db89790d06150c67cc82d038a080267bc54304012f8e5308a630ce933d656683e50a461f8a670cbc1069131362cf8c4c95cb270462883330bda0fe426082e719662b82568cbc11255301625d81ac998711dc3774c0d9612)) (q (ReplayFast.packedGroup 6 0x2f4c2ca4d3f97a6032269ecba7064534ee5e285849a732f040d14d3797a60c1269acbd30c5934ce5db85649a6327143cc4d2f974220b2696c97b0f2934ae4f587209a532eec3634d2796c201b2692cbb70ce9348e5e780469a432e7425a4d1f9742064a567cb49159d2f265358bc90d7d306e5d88c1a99d726dc67549b5975626d25f1cbb717c533965db8ce498bb2f5462e4aed97562bb263dcbc118f531be5e08c6e96db2f4c5b64c29969630a2565cbd3159534765e087a71666135256bca5715ad2ee65728bb89a27344c1ca4bdb979e0bca650c14b10561f1a567cbb100b6090429e4ce396ba338a578cadb0a3a2bc4150818e95bf2eb43954d01975a111a61acc3506761b743a6839902de063c4478adb0a3a28ec51a896912de09a4680858e99df315c34587ad03d2145c2a68cef15be1bcc118811d098e2b3c1fe8ca1031d2b7e3d68adf0de62f6c38a4b438f9a269c5a149f388e61f1c33c86a4983f2d641af873c987f197c492835f0e3e1e942868a531442263c26949379442134a608c5af052210846088937126630fa608cc1f1821345636e874d07323452663c02705362b060b68c518412324e64980bd066631441538ac1084e331c2ac4c359612168c3d64c45988a1eb268dc33307f1315e3d68c5717dd2c4658886190fc52c464408b109a0b188c0458bf389f22c5625385d315d12c260a78c3d987a2c245f08b14998f2f841734c3d99662c22588c35d0b1604bc311808b09f2129c2e98ae9831e2ba41d081b910c2031429f88fb0d5610d4588823119de1eb4622837b07412ba601e868b06f62ba2612cc250d16145c505828695e7063c5018af2984b063c5018c2495d32c0c1434ac98c8e2b2421d4cef98120a1a49fc93f19de2ba249fca09050d2fb60c78a0115e7304421a8af295d3063c5008c24957f2ba455f4ae593ba27945724c879a2e321c28e4d179a2e2fb449f8933191d345e49d8d131179323e47b8af49a27344c64780cd104a0d12647cc8f0f461e0c0664c8f800220fc1a24d139a26323c000856f0689323e3d183150199344e06681690689340601886c09a1b2f4c1394adb981208c45058a090c1e237c40d8adb1179343e5028c1115e610d40c74cf7852626c41cb898b18cd2fee5328a6117f5319e37e88350055338e5e08a6714c204a45ca875498a3109c6288ce30fc52b762d1833a97c327944f189df17c12f6649a89330c4a0aa411d897695df2bbc1344c1b969203e44d3821098d7281414385170d16063c6358c1b10320cda56acad5031e10d45ec858f12ca177c1344bef831e28ec51a843517de2f6456e4c4381b6310a625cbd316662cbc47e4ca994462a4452e85f903260bcc63a81b699d725e41004cbb94d229bc3994ce791be1552674c8930d0a267a65bc059072a23dc5eb4c638a821192632c74311e5320e35287c6936b263410a4c7798ee0aca61dc09b0d4a30ea583c5ed071e159c21586390d762a9c49e82870222063c2a68c250d16145c04d87870f8e1a9447988b505ce2c1c4da87ac95af2eac56b4bfb95222fea643c96912de2bc407d86ab11f614fc062886101b61eb2584c559084e0ccc05e820902da0a6c01385730fca1c9c35d82870c722c2421584c10ace17b41c74c1181ce10843dd87ff12622afa616c9c117c32f84566cae717c92b265648acc98331a641c84ca58a2e0892666c8fb0d5526d637982a117b7131c630cc610ad1283e5db88ed141e14ba664c3d50d6a1de46644af1863e226c360864315e12f9e5328a61152a16ac3994b0593ca2c145f382b2960307a42a64b03940a30940c74acf947e28f451d8a35063e2b3c581881b04d22b6c3608b0111792b2e0308b310ee52b065538aa304922b045ed8aca98af036c62b4ad595de12b421a818e95af1d7c5764b6d880e2db44324b4397622d243de8b430a7933d65d38cf498b3204c3774cfb8492172a63fc1770eee219a672ca6114c6080a5f5c2c9124629f268ac16f111d33d667a8c4f0bc2345403582510c7210ac2b3838f17d632cc589828712d60b9c649820902da0a6c01388430222339463f4cf597d6313c4b58b1b12b2026c3c387c70d4a23cc67a8c8d19f52fae62785e11a2a01ac12886390856159c1c78ce517d61efc34d818f01361e1c3e386a511e632344ac8b1b12d615645848427050e0ccc05e83f904120b9c0b68c5915ae0a6c01388430222204c37789b119f534565f58d1519662c241438559084e0ccc05e820902da0a6c01385730e4e063c4b28a3b0b1e2f6421a86ab11f61eb46728ad5135226c437784770de6131c1fe8463123d2b564b58c4f01361e1c3e386a511e62fac68a87bf0d362c6c4ac8ad7191a33ea5eec33f0f3d345658d897912b226dc4b58c4f01361e1c3e386a511e6345467a854304022f1c5ee82e7116a339416085e1173a2b544d089b513621bbc2c086cd199a329419b8c19102630b401b4ad5963625644b58c4f01361e1c3e386a511e6345467a8c8d19f53296548813d16be13dc13a8341125e0d1c16483f110a6248c3f580b9008e2bdc0288be3150a29f43f18ca5138e2b541c782a707f230446438332962b0b9c649820902da0a6c01385730fca2c5435d8b1319052b9e54f8aa507aa2b9c1594d1597ba313c04d87870f8e1a94479896b05ce22d42ac84270caa00da613c3910d32) (ReplayFast.packedGroup 6 0x83c5eb4e9f93c6277c24e8ac697632ec44b9897112d6390465f8a39146e28bc6478c1d18452ec64b9896b17e22bbc5198a311846323a67bcbb119ed2f5e47b805917ad360e02c845f0ffe22f41c08d829783016422f87ff0be201045e04e9d96922ec41b5853c958711f45db8ac29a632c9434c800d1a613a6e4c786990b26231274ccb250a8224746984e97889a1b9449b4e95964e030c3f9861a9d27263c061819711893a4654e84db109e02b2747c35f0f4a24da746cb270b9e012c30d4e8b931e173c1ff88c49d132c942a486591a61329e4f4871f087a329a743ca9d0e3e1b2c0564e858e3e033c49b4e83964a06bc6984e81964a0cd46984e7f964a06746984e7d964e07f430d4e7b931e09b44624d7392be21746b94e7993d2041c6534e7793d20ab46534e7593d202546534e7393d217346534e71953a15fc0564e6f881a24da603ca5717562e1c5118b5f1742183423387c5180e09d263fcb5f175611f463f4caf93d216ac6574e6d94522e8c0874c479532311a57dc98d17562bea735c9d517a212ba734cbb506ed399e5a48bb10cfd39965a48bb100b5398e5a48bb1072d39865a48bb10421397e5a48bb10a7939765d482189cb72ea44034e599762297c2614baf975e0e4a72bcbaf0cf939565e6832e9ca72e7c50f88309ca32d7c5d587a0985f2eac6174e4f96be2eac4334a0d97562d7c5064e4d97562d7c13a4e4b97562d7c2674c0b94ba2e846054bbf977e258c4644e4980b2117c3ff860f1b052e3e5d98a61171d2afe47b87ff10f62afa693c9c5026a20446934e47938a11342a58d269c8b271419f82231a4d2c2e4e2871f0d12349a64dc9c5029a349a584c7ad03622c242d1866098871eb462181b095bb1eb45848adc9b0b247c19b8d8519352bae48f833716162baa64fc91f1b0a327a666c91f16163332620c91f018a3102636c33718da0e6424a4e43866e2bac062853e997f063c65f858e961b2c340c74d159a2a063a720c18f05420c7a71fc18f086a12b2588c2690af2047266ac2b307aa026435a8cd5162204042594b118e6e2c4262fcc5f056538f61598325057d346e1ba80370dfe1e5a562c37505ce2b1468d4ca586ea00dc562865498a7314c1ba4c5b98b60dd2648c2e7006e32441fc4d0385ce109c68d4c97992e0b9a682cd0505a20b9a66cc14b0442314466c4bf397e608f40a54cb98296314465c4ac19582170c1104b158442340c58a4cc7850e01ac66388430221311614386ef194a3112644c2871912044271dc0310b1d38e61ea80990ad61c6a66bccd707a92b6604c86b515b21c6a67dccfb0131324e649853508e538de33c847299bf01ac66f8ae89a0f1f8c68381e4995b32b43f14e358fc6012403d4e339042079266dccdb03c938c601b84270ca9330e01b87bf0f2d30f661e8cc293871a6445d89c2933f1a642a3899e9c5f1a6406e4e2d8d321d3a715c541042d38a62a088e49c4f04d444b810c94fb04d426e8a7c9c4b04d44964e23889a06d453e4a53889a040c529493d889a21e449e4b59889a1b4c5ac4e21889a03a270fc44d0bf5387622683e09c370cfc1a98a7c9c330cfc2d6893c9c2f0cfc05a8b58966b030c3db8b3492ef030c3b5897699d7030c1658cea9c2b030c45f4e13818617da708c0c30415383e44480c1138530a644484711851383644485f29c17222416c4b7789b608a45bb4e0989b61c745294a4189b612fc5204e0789b60eb449e4e0589b606245ac4e0389b622e2700c4db119537fe26d88449bfb0d7c36b8a409bf70d7c37c893c9bf30d7c0e34df786be05f26fac35f08b537ce1af88f89be3173c3a389c29a5b173c1968d2c9bdf173c11d89769bdb173c1904deb8b9e1b7a6f4c5cf08f5379e2e784f093cf15241a689e69bcb152400c8b349bc715242b189769bc3152410f8c289bbf15243fc8cea9bbb15243734ddb8a9209c26ecc5490c29304645e85f107020562673c8bd0be2339c6084aab8e3e20345554dd78e3e004453e4dd58e3e21cc5bb4dd38e3e14345294dd18e3e09845204dcf8e3e17a45ac4dcd8e3e10426e5c71f0c0934ae1268d2a9b931d5c6144dc7828e30a26e2c66b1851370e06a89e69b8313644f34dbf837e2cd26dec2dd166935c63b48d709b7708744cf4db9873a267a6dbc469133d36d64048d2c9b6704ac6754db188aa33aa6d7c73f19d536b62968cea9b57150c6754da982ce25da6d3c48b12ed36960a18aaa9b470b7c5554da188da2aaa6cfc7af14f936761d28b769b3706345204d998b1229026cbc85914813656147893c9b27161c5ac4d918f1e228a6c7c1c910b536363c3809a9b17105c19d4d898f66131a6c3c3dd0239361636e82d695d723ec5754bc188fe2f026c1c81b17830ebc55f4af7976e2bda626cbb7138a2a4c6264d19978234626c0cbc30fb135fe5e080049afb2f3c3384d7b979e185a6bccbcf070935de5ea81fa97772eec1514d7597761c5a6b9cb210db135c64d084889adf2f142ad4d6d978a08da6b5cbad022935a65d687e69acf2eb428d4d6597a612626b1cbc108dd35865e986e09abf2f043aa4d5d978205126adcbc105c135665d280889aaf2f0c3e14d55978603b26a9cbc3039935465db83889a9f2edc4764d4d976e080a6a5cbb700a135265db852e927b24f420f4d4797a623f26a2cbad0459350e5e587809a83)))) (q (q (ReplayFast.packedGroup 6 0x32047568c9715ba345456d8db5183a38ec53d8ecb154e2a8c75b8c61126e3c1457c8bc514ce298412c8eef131603446508a2318de33745fd4db59d8207a46c68c83181a3cd42f6838f19023ab464b8f3d14f624dc7828ecb15f236d412c8c3c9b6b23345538aa31e4a36d279fcf3718bd3b066068f350a9a3cf46418d8d03ea33bc6068b031d723cd45e28a631416299c5048a611b2e37f465a837118de046c76084ef1dd6119c6a64f379e6e2fa275bcadb1e762fc279ecf3d14763adc64b4f3d95b62fc46248c611e7732fc4b28edc9e73265467d8f3793b62f92794c95d114e36aa6dacdb51cc6399c4cb8b2f114e36aa6dacf2510d223344ae88a71b5600ac5998b2f13fe39945f289991df62f7a4a3c9a70f9a398a4c5cf2510d2233401585a713162f947318e6717be26645988dc49e4b13cc1888f2197ca2f7a61dcb0f19460dc279ac2bd0bbe28d4589838f148629144bc8bc516063cd456e8d15145e28d453d8a7914ea39046308eef1c7625c46248c3b0a9a233443481e91b1a320c64b8c0d1e2232ac7918c2d133226ac6368a91170a3c847338b31168a3bec78a8f249e6b361c78d8f35174a28d45e289371e0a343c53d894712f228d45f08db517c225e451a8a7914ea270466d8c53192e320c6c681e90a9a31246308af112ae3c9a6dacdb514f632ac62f8ac9119a1a0c4d88bc512ae34bc7948af1130e398c2798311159936d67888c97190636340f4854d1892318457889571e55251e6068ecb1e0e2be44ab89471d4a36d464b8c831b1a07a42a68c4919993cd662c8eef03d231845788bc51e5927f66c68c81178a29ec5338a61199632146378ca109de1f0463c89fd18ed3cce53c8a751e293cc65328a611e5f2a4439949fd94c6298430687c51aa12bfe09f8c63158e1d247324bf997f23532796c96f12da32045058a05173a3cb45488a6314ca298409e8d4d186e1cca796cc790bc214946c14cf792de255c4d88b4919ee25bc4b6895713622d244c3898903d6398c107813305aa38345918e8b133e17147964cf79a5e189433d88f51c2238340478e6519ee2cb476fc87d1dbd3cb643e802a928f26c451a8c611bce1a0c4348d2f128e3cb4624854d03d236346418c97137626e40154f2d98c210a427983111d622e247968b9d15ba28d4589838f190229846c68c83192e2bfc2f082c118f231b43e2813d13fa353a796c1e90a9a31224feca59132733447264de7926e3c1474f8c3a9b6b29ec49b8f0515f226c44bc8ea515e225b44b78db502261f345638e6302660b5423087491bce30647148f0b133a264c4a9820f129614944a481cb1a5a27f40f682ab19fe37845aa8b4d1add2b1e24e84f306222b1a795ccab15921a0c6878f0b19993ca653d8cab159223345f089b115ba3184624854d03d236346418c971e4639947678b37168a2d045f48c6d152a3c926dac8cd0d0626c45058a0512da25bc78587cd0226254c7318d830e5a25246da4f2799562b243418d0f1e163332792cbe918ee1a745c881d1194e133469f4f219e46303453c8a750862262c01585e31e4130b67918c0d10d2233453c8a751cc610c44c5802b0bc630b466d8c529e47303453c8a7509e60c44790cc2d19b6314a61dca35159232ac6248c0d0a9a325c61d81e89e3f31847204f1d928e360a78dca0b181228145e0cc11126a24e449d8bc09e3339046248c609e2f270466d8d1a9e2b2704789ccdb18a53c4653c8ec69e1f32d45ce8ce49e1b3184580cd8d16023122760cb13071e2c0c5f98ca11d82325a785c9a91e13044c6974ecb926e29e453a8eca9e0f24dc53c8e33198524de5818c651a0a320c7604e099c12263c26d859b126d3c166c78a791a0d391e54980691c8d3c0e51c8a371b9d3c065388c5295cb2b9457385589dff2f842ac4efd91ee01646898e049df7178c2798dc49df32e1c7254ef7946628c45ac4ef594ee336a779c96b12e232fc5774ef186d63982777cc3d18912bce5518d9697db343c5f68af31b9d3bb669f8c3317b53bae66f8c830bda325c1c78cef190231e2774cad11afe35b420282f51bd62efa6b6cad11afe10146b64ae9997e2bba65ece3f161a28bc5774c5198a206cc32d8cbc962f2c5c5744ee795f232b2772cbc51ab13b8e5aa8ec49dc3169c1b34edf9d1601dc6744d8997e236246308edd145e32fa76ece4118393b6e71d8c1c9db32e1c5064ed7961a38fc4b28aee9dab361c4868e3b12ca2c42769c93512723b4647b8e489a0b31946828c831b1a33ba767c8cd13a2178c2408dc516623992614c58118513b365ab8e7e9a1712746854ecb938238cc62d4ec997be27845f24ec799b638c2762cd7f1a3210145df4ec3982e3152760cd8d1d713afe466849d1c2a2f7c67d8021169a37226abc7231aad36466568e9f9d3e27944f189df1b222be45508aa519ad3af64dc89bb03ae19b427f4ebb92e22c344b58a2f1c7e2bba75cc1e919e2153475bcc691d493ad656d8dd69d5f3abc5f44ead92d62bbc75689711c76307456d8c89197e15346344eab98c232247554eb393c6277c758ccfb132a3abe54f8be4940f30f46248c6112e225ac5f88ea39d4632fa673cce7140e17c43078158940f280c5038af49d5b2b7468a4eab8a9a3122754ca93187d3a9e5bf8e509d4b25c44b58af09d4739045178c1c9d4325d44b98d1317af) (q (ReplayFast.packedGroup 6 0x339460685ed071e320456d8f4f1dba307478d8c351e6a2f144fe8ce5178a3cd47608f1a93fb38ec5ce8709140a31e456e8c6d170a29644fe4f4983d215346248c609d8329245268d8d181a17b41c78c81177a298c5328a61048e03f47608c7899cb2b6c7a78edd18c23c6c79a8bbd178a282c5048cb318922c4c2a6838f03d232046728cb315b63b746308c490a9a07a4589838f1e6a2f147a44ce59b2e32d45ce870919ca31e27a4ca49149a36346408bbd14c62994530824701fa31e4760ccb11e6335d41228ccb173a35327a7cf1b1e6a2f145818f4f146a2c4c1c78c811486291479a8bbd178a2e743848c7919ca0b346008f309e9f07a475c854d1e9e3cd441a8f109e9f343c6248c6115e2091c7758b9d140a32745c28a591e9d3cd679a8ec11e923d646168add1eb2259461a8d871c8238ec6308a3b18922c4c2a6838f03d232046c68c83161e3cd47608be7186a3d644b28d871c7628ec4b58d8d1906325c6068cab16260e3c5268a47178a29ec78884ef061616dc6508e3718ee30ec6714b0f98f23cd47608be7186a3d644b28d871c7628ec4b58c971c823d245e28f111e463d52616ca7b126e3c145f38af91e3626c44aa8f1d0d0619ec47a8ac91c1a32ac7838ac71cca2cbc4538dde9eab29ec49b8f0515f231844ed88cd1eaa39944d089ab18da2e1446e8f4e9eab29ec49b8f0515f231844ed8b2f1e513d6679a8adb1dba31847ac8f351e923b045f38c3514f624dc7828af915b63b7463089db121a2c4478d8d8d19062e744348bc514c6298456e8f5515ba3cd47a48ec117ce30d453d89371e0a2be456d8edd18c2276c466890d16223c6c6c68c83173a26c460e8bc514c629846068cb319562c4c1c78c811e223c8c7328b45168231dc6368c2d1c76291c5268b0f16ba328c6714b0f994213bc41c8c791c6e1f145878c851aa13d562f6838f19023d4c7aa8a3b148e325c4dd897312ea26e47a68c791e0e00ac5ea84291d662e241b18d5107ea02e46388e251ead3d660f4854d18913d5e6ac8b751a7d3d5661a8a7b126e3c1457c8adb1dba31844ed8683183a3d4471d4a0592de25b45058a0503ee0b046c149fd89ee27f27a9cbe11966325a642ccb5010130b64d88c2c986b2b7468a4f499e92318461a8c849ea3327c4ab8f0a9e9b14942f0820e990b07a42a68c48986b3cd46c68c83186a3d246308eef173a3b0479a8be7181a32cc589838f190232ac6c68bc51e22321463c85211b3130d62f68f3d186a0e3c61e8c810a423ab261acd8d190629ec49b8f051e6a3b045f38af91e9231844ed8683178a2b6c79e8c97187a28ec61a8add1a2a24347a68add1a2a29ec49b8f051e6a3b045f38af918c2276c34189651c76361c78d8f1d1352327a7a6cc1d162238ec78d896d17023d3410789531e16327a7a7c4f713f936666598a63141628245308d97196a04f46a6494f929e282c502896d03d6360a642cb13071e29ec5058a0909de16dc6508c770a42338c6428d989e9b2b745ce852503ee3bac6368a5509ee27f65318a61132635424edc9371e0a2b2474f8cab189230342a681e91b1a320c64b8aa3154e342a7a4cf3516063a9475b8a3b1e923cd475b8a3b16260e3c7608e411b0e3c6c5268a4715b63b747528be7178a2c0c6878a7b14ce29843418f1d133226b44ed8f29114e2ccc5908b1d0a423bbc61e8c59193a07a46c68c8319423cf46068cab1946338c6378c770b561d9c6e28be89e932b246558c0d192e320c6c681e90a423162651cd8d19062e141c78c81178a10fc1b88c711946356458788dd1e91276e7888a3b1606325c6418d8d03d2148462c4be796062b6c4f28ecb1e6632cc6558c971592320c3418d8d03d215346248c611c823b7475b8d871e363c744d8852118b13c764aa896912ce282c5028d2f191a3c72760cf351d822f846598be71e66325c6418d8d03d215346248c6103ea3ada5f3cf351e8e31845f38ec117c232cc79a8f4718c231242a681e91b1a320c64b8f111d822f846598cab1e6a29ec4ed8be918be2b9c5f28f4718c231242a681e91b1a320c64b8f2316260e3c6408ac910d223345e28a951c3a328427780d10f8231e40158c7708ce27fc5c88e631cce0d8c59b89a10d3a3bb25f3c2591ddd38765118d8d19062c4c1c78c81178a282c5338a0914c216ac63787dd087e0dc470e8a4119462f9c5238a4d08ce2c3c7a4cc79061638da4edcec11e6a3d2c4ed8c611e8d276e12c8eee9e9732ac6598be1178a3d2c4cc89a1135617e45488add159229ec7a38c6118da31242a681e91b1a320c64b89db1df63c427a5ccab159223347a58bc71e92399459889d11b893d2e6558cb31e963c4456e8b13071e2b244668a0b141213cc7328b411e8e31846368c490a9a07a44fe81f51b313d2e6598be1192e320c6c681e90a9a312463081f51d6d276e62f89db17ca2ce45a68c770e022e1c0e88eec9e9332cc5f084f31e8e3184624854d03d236346418f11192d3d1e0fa8eb69d833c1c60685ed071e320479a8ec114d207d47568eb7192e31846418d8d03d215346244f4587d62d546e24f4394463cc27a0c43f1abd2fee4e88dc493172cbc6d54db59cca26ac6248c9c9d8307d476081e91b1a320c60685ed071e320453d89371e0a3b2c57c8f351d5a325c5518aa71a163b040f48d8d1906303479a85ed071e) (ReplayFast.packedGroup 6 0x36340f4854d18923c1c7958f1a931329ec49b8f0515f2255c5788989158e33dc7858c27128d26264b789b11692255c34188691a5e3c2c4c4894f19ee075c591831109e621f46e18e931b6d281e56d8ea51dba28d464b4c3d96062b6c61e8c59140e07a46c68c83192e28d479e4f0f9ea63c3c6244f0d986a24346c38b111c8228d45178c611c7625c47864f4b9aea32c275bccb1086e31e2589cb131d6e3d2c5218f1b106a3c42521c965186a361c78f8e3b0a4230f2589ceb71e962c4c6068cab15921a0c52185211a1e30f47778f1f1e3a26a46664b139d6e25947a58c351e36361c78f8e3b0a4230f2521c965181a32ac564868315ba30d456d8bf11c7632fc6c38f1d1352327a75bcf4b15b63adc5178edd18c214847774eb79e223cd461a890d15b63adc7888a43106a3d2c78d8d871c8231842ef8eee94873d2c5218d871c8231842ef8eee94873c6c7888f4b181a290c63085df1ddd290e5788cab1592290c5228cb316260e3c64088691e6a2c0c2ef8c5903d236346418f2d1e9a31e447487f51c6e328420e845103ad3cb66598b13071e3cb275bcc1d16223c6c41a8c351c763adc6068c61189215340f48d8d19662c4c1c78c811e9a31e47aa8b9d1b312f8e27b899317c52b9e6688d249eab320c6068cab159221a453d8f3318be32cc5898f550b4e10745f28e3715ce18742f18c77120218f27aacc0d19562b244348cb316260e3c53d8f3318be075c48485e308a22b9c6508be50a5620f463b4f4b981a32ac56488691e6a3c447918f4b114e18f44c58f1b1b0e3c7c720854d1eaa07a27a5cf111e9628bc61a890d16223c6c41a8c0d1e6632ac56488cd1e4626c453d8c5f1cc621a479a890913fe2f947678ae69eab36347918c0d19662c4c1c78c811e662b746558ac91e520f1c58e8c7919421fd47aa4f4b9e223c8c6068cab1592233456e8f35186a3d2c41a8f1b1b0e390471d8947193d3d2e7888f23181a32ac564886914f63ccc62f8c350c7a24247a58f1b1b0e38ec2d38be50bc62b9a7a5cf23181a32ac56488cd1e6629ec62f89b11cc627fc5f28ecf15cd3d364b6896f1e993cd679a8f4b19ca318412c8eee99cb33944bc8f471e6b33944b58f351e62299c6308f4918c225944b38c351416302471d8d871822362c0f4854d1891299e7988f4b19ca25e44b58b031d6e28ec64b8c831b1a07a42908c589e9328ec786cc9718923c3e6418f0f0a99362e6c68c831ea620d47834f0f9b1a07a2798cf4b19ca25e479a8bc5181a32cc589838f19023c444138f3118c23124777854d03d231e42908cb3177a282c5048f0f1b2d3cc679a8ce512ce282c6048e411b0e20d46084f4b99ca25e47a58b0118c23d1c7a58b0118c239046c38ce512f23adc7658f331ea6259c4b58f351416302460887091dd62ef45e28f3101fa2c527a5cf4b03d215346c58ce51e6a3c3478381791e9229ec49b8f0515f225e47a38c6113b623347948b2f1cca269c64f4f4b99ca25ac7a58f351e1a3c1c2f6838f1e9229ec49b8f0515f22ef45e28d8d1906325c5348aa3154e342c7948a6714c22c747a18ca09e1b3d2c7a48ce512f23d4c6418f0d1e8d3d2e7a48ce512f229ec6068cb319563d2c5648be91e8e3184624854d03d23c447948d8d16260e3c4bc8b1d1c3a32827a4cce512d63d244fe8f351d8233bc64b897903d2153478f8f591dd6259c6048a0b18222ef45e280fd162a3cc475b8c4918c13cc65318a6514c229345248f309eb31c2479a4f1f9b0e312478f4ec194f624dc7828af912ca259c4b58c35141630246c68c83192e28ec5518aa71c76342c6c38c111e0e05e4050898a93fb3d24672897912ce25ac79a8bbd178a298c5058a6518123d4c6418d8d03d215346248c611c823adc6c38a4d149230443848eeb1e9e1d045ff8d7501fa2c527a7ca6314c22e746a64f4999ca3cd46068cb319562c4c564838f19023c4441381790142262c78d8d871c823184624854d1e9233946068cab15923cd478881790142262c78d8d871c822b745e28f549e9331e40f4498b919a26c44aa898b1cc933966728c35121a2c447a48adb1dba31845808f4f15b63b7463082591ddd3d3e61a890d19ca2c447a48f4f181a17b41c78c8113fa07d475649fd93fa3d3c6068adb19ca3b746308c97190636340f4854d189127f67a78adb19ca3b746308a7b126e3c1457c89db119a30d460e8f35147638ec56e8f0702f2251c64f4f4f986a24346728b111e922b6c76e8c611e6a2ef45e28a63141628245308be119663124589854d071e07a46408d8d023607d46418d97192e32d47888d4d104e31e27a1cf4319ba31ba672cce5057a3d3a672cce5057a3d22672cd871c8231842ef8eee9e933cd47a78f1b1e923c6c79a88351e0d2c067658f331ea6320c5804f4995b63d2476e8c6117c232cc624854d03d236346418c97106a3c427a4cf49160633945f08a351b1a320c64b88351e2133960f485df18b13d2641a8f069bcf332c6a44f4f9e6a24dc53c8a751e9e27047658f3319b63d4c6418d8d03d215346248c611c82361c78d88351a353d3e61a890d1e9e2c446c38e4115ba379c4d38c9e9bcf29ec51a8c351b0e28bc71d89711c823184624854d03d236346418c97181a32ac62f8de7119a3cd478881790142398c73284eb08622cc46e28acc9e9f2b6c7a78edd1e92))) (q (q (ReplayFast.packedGroup 6 0x3d545778a2517162c34647895b164623343418ba715aa3c2c62284eb048e2d243e68e631b6e3bac5ea898f1522290c5054f6d982e31545f08cb3192e320c6c6893f184a38fc5f88ed30582323a7b5c4231e153da65bf8a0c9ecb2cf47b24f67857a07d47564f65909626d27b1ce15011d3d86119829315d13d7e21183b115d13d7637e86971bc528165ae81130e2628146ac81651c6e06ac20e8d2c940b2e8c46c8d2d083a38da75acaa7154633264ee89e11992363c4e08d07195a3ad27a9caa71546342c6328cc315523d4c6568af91a37270468d4e9d86d6281474e4f5b96ba0a146ac8a4711b23ab45168a4518dd32166bf8b3916ae316c549859f004a326a651c2bd03ea3bca56cc9e51d3e2b644c98e3c987728b46ad4be7978a320c1c7830b09de38dc6508b0f91b22d746ac4cd596a233527acc5df0a423bca760c5ed071e32044fe8c97147a28fc6478ed31c7232242a64ed39da624ec61149fd976231846248c890a9938e65f88e1d12d625946248c9718c228ec65f4ad9893a278c4ef8ad9153e38e270ece1d192e25c46248c611d45387651a8c691db929867a18ef3147228dc5304f43946628c4530ced315e93ad65388c5a95ef11f457b8ac31d69362e708808e9d473a8c5f84c099e2e325c6108bee97eb288c233860d17ea347a672cb7f19c93d265648caa94cf24145068c39193533966728ea69e633944672c2b91c95264e53b8d071b1d36665ef802119f5283e3fa8285141d349e549859f1a4d3d564b28cf1129d3a1e5938e869e9b2a5c54e8d9c94172a445054ec39d862c0a796cc211605290e6e9851e9e7b2fc47618e3e9d272064576494f98422c32613cc171c853c9e47b8d8299ef05d46624f5196763a7268dccc30ab238cc5388d1a9d97274c4ec8dbc940f05d45f24b039c7e2bba5f1ce5f140b19b47304ed39da6308a53accf1190e339c5f88c1718aa38fa673ced319cd3c5e6108eba94f333c460b4937926e29e453a8f169a1f2e9c7864af18e4a26264e78e7e9e570b146d54f4f94a63a5e4c78e96985b1d7c7264a65939e3b32579c5e3169a24046f04a09911a34b2531cca11b19282e09e84f717b530d62db883d12112b6e15d8bda959b304c5ed4f2392ba269c7328e6316622cbc07c8ceb1b5a33fc79ac9d11b9130a62c0895d16622cbc6148dae9e671b3458e8dde97eb2fd47284efb93a23bea75fc9d11d7d3abe62f831109e63aba606c9ab16822b3a4edcc5f02c201fc79b4f1b8dee2f92783c28d00553ade6408eb71b193c3e5478b91194d2c063948d2e987b178c4e88901187929ee41a8f0a987b2d346e24ce392ba338a7a3c85f1a313c7665a8d4c998333047264f1188ce347a786cf0d1e2225e478e8f4718c2096461e8a7b126e3c145808af91e1e3c1c78d89db119a2b747948b2f1cca269c64f4f1b92d631242a681e91b1a320c64b8aa31e353c467888c0d19562b244348a7b1e66317c78689791e3a3cd47a38c6104b23bbc79188a706ce23347948b33165e3994733899913fe3bec5664f0d9e1a3c7456d825918793c7e03f816105ee3ce256dcadb1e3e30d478e8c1d141607d471d4a0b9416269c5314a0b9e3a046c52e8f0d15b63c7c76e8c611e1e3c1c531897b18c229ec49b8f0516022be44ed88cd141628243e689471cbe0c4421484f3166e2d047588add18da0744726866919da37445798f1a94c72b6c78f8edd15ba327a78dcaa71e493c7e15e8f1c962704cc70685c5121218f42d385e319fd3c366068cab1592233456e8f1d186a2b6c15e825903ea3d1c7888c1d18c238ec7778f23128e327a78ecf1d0a423c74786896b162628ec64b8c831b1a07a42a689791e3e3c6c5248a4d14c6299461e8c2d177a20d407e8247162a3bac6ba8245199625747838cab15923d3c58b8ce3963a1b346d54f1d9e1a25945898c3515b62fc471d8cbf1b0e318478d8f0f1e3a3c344b28adb17e232fc61a8e3b1b0e3c6c4bc8b13185a318478788351e0d3c7661e8f1d106a3c1a78ec96515b62fc465f8c6114f624dc7828b0115f2276c3418c351c76361c78e89ad18c229ec49b8f0516022be44ed88691e1e25ac79a8b811e0e3ca44538b1d0c7a27d46718d8d03d215346244ce397aa29ec49b8f0518c22c0457c85ed071e320c6508c9715462a9c5f28add17be31b44808cfb03a2338c0948b950212389469f4f0d96263cd449b8f0515b629ec7868f1b1e5628ec5178edd18c22c0457c8f0f13b621a478388351312325c6418d8d03d215346244ea588a22b42795cb131e1a3c6c7958247106a2ef47528f0f1e0d3a967868c611d4a3bac6308af11a1e2e745028c9d170a29645f14f2b9e5636340f4854d18922c0c56d8c610bbe3b72795cb131e1a3c6c5818f2b1e6a30d449b8f0515b629ec6418f53140e3b2c6308af913b61a0c4348989192e28d460e8add1ea238ea4c4c9bb1372075a795cf2b1ea63c1a795cc831b1a07a42a68adb189231842ef8edc96072c4c7868f1b12ae3cd45818c3d1e56262461a89371e0a2b6c53d8f531d962be45038c6113b623344348ebd192e28d45518aa7183a3c9471d894719ed26266418d8d03d23ae42a68989190636340f4854d189231847938af093133b2c4c48c4918c13cae5898f0d1e36255c5898f2b18c23c3c7834f2b96263c3456d8ea51dba2bc451a8c971906) (ReplayFast.packedGroup 6 0x3c1c499873919ce23346108f5519e202ac7614c2198423112783cf071bf63dfc75a8c831b1a3d527bfcf7f1bf6259458685ed071e3204644854d18923332783cec11906363449f8c251eee2dc67698c8e9ea72eac5a08db49eff37ec4b28b0d18aa2c6c2f6838f190232244ad8f7f1eaa305c6c68c8312d6325c7a988a712d62e9c12c8ddf1b5a31642308d571e453ad663289e51d6a325a6fdc9331bf6363464185ed071e3204644854d1c7237b45b88f070a9a3aec6248ccc9e0f325c5f7854d189233326f6c5ed071e32047a18ead192e28f451f8ee59da62bd26e1cdc30bc63cd27c4c01317fa300c61781771f112dc62f6838f19023dfc7b38f7f14462e9c6fd8d8d190630246328d8f0bda0e3c6408c890a9a325c51a8a6b14de2a8c5548bef1d6a2bbc6248c611c6a32fc71e8b71193a2d7c52b822f04b22e1462c8f530f9a3b944a381331c1a37b42e28f070bf2347c32f801317fe2bf46018ad714361ddc6ba8e1b19623aa45b78d2c96e336346418c971552319475a8d8f1c6a38f45518a6f14d6288c5d38c090bda0e3c6408c89134a1a4c12c8c591ea62d043e683e71dca397c63c81331c1a119c6f685c514ba2a447838d1f16e2197c0098b6916de2ffc57e8d2d1a212dc623386931906325c5548a6f14d6288c2f6838f1a3e197c0098c3f17fe2bf45b08b6b16e22fac69682af1e9534466888cb09e0f2e7c14f8cb10a0a0a3478388570bc634a40968cd69a77349469d4f71998638a47734dfb92fa3dfa772c31109e6335a696c1330a0a34b45898ba31dc93c1e2828f0692fb33c415e8ec29a5b02741468d2c9cdf19a46018e6f1ba538a653b8c7c9e6305c45bc8f3098432d0c6108b0c9eff3dfc7148f7f12d225942f6838f19022c34644854d12fa36346418e39189237ec673497d9eaa3dfa714cf551b1a3b046414dfb858233d45c28c9c9a23042c6ba4f7f9efe36346418ec11efe363464185ed071e32044998c890a9a38e46738d111bf617846c685ed071e3204644854d18923ab439c8ebb18f238a41608c9d0bda0e3c6418c651b2224cc6408c890a9a38e47a189a9128625145c2815716b628c45c5897d12b630245f08a251ee2330c7ad85ed071e3204644854d189231847ac4f5b98b212046978b9f0e5232c40858497190a32843fa82851a9a0fd41668c711b9a2fdc7ad4dfb8a9a31246668eba9a2324cc7bf8d8d190617b41c78c811912153471c8ce7192e28d45f78aef1892318465f82c10bc225144a18c9d18f233346418c971a22320c64b8c651d6a17b41c78c81191215346248c611c7228d44998ce71812189433d8e0d1bf618944998c830bda0e3c6408c890a9a38e46738b85147e28f47698af5155229545028bd91f0a32840408ba71906319475a8aa9154629b453585ed19aa3d4a6fdcc591ebe251c6ab8f529a2317b41c78c811912153471c893319ce256c5ec8f0b0dfa3d4a642cebb18aa26fc4dc89bd190a2f146888ebc990b2e140ab8c8508c23d44615860902e235646fd88289a233474688870e990b37646ee84851afe32144e78b2916723a440128c5a9c5324cc6c68c830bda0e3c6408c890a9a38e47a18c7902ae2d6c5188b8b18ca31246c88ebb137226f4604867b11ea015c7088e0d1bba38a404782c1193a3dd462c8d6f001e2c7c6bf8d1d16522ce45ab8bc518b600947488c849adf2e146408c7902ae26a45ad8ebb18aa26e44dd8d8d1906319465087f5174e29147a88cc3185620d475e802b0c1210a46ac8d6f02d62f0c6e68bf7145a31ca748cb8516be30e46388b771c9e35643ad8e909eeb17b41c78c81191215346248c611eb1355e18884f319fd3356708808f08a233546f58e3711b2355a6f5c41d1072075a5ecc8351ea533e66c68ca1190233e463c4a0594aa20645c28b5d17de315455485ed0fea3e143b68d59174e18247a98a0518553dfe6788f81127e30947bb8ed3191e24cc673893f184a3ddc7698c8f19e23b0c5ad8b8b19de3c5c64b8d0515ea2f8451285df188a0b046138b850bc2250c7758f7f1d86251478b86250cf623d402b8e0d1c522f646ee8deb13522d6c5c58ba508463df47a8894716622d146218f75178e21dc5f98d6d19a63b1418889e69eeb05c43048bd5170a29647ba4f7f9ee23dfc4ad8f0b161a305c62a4f8b98722b0e1fa8d4b15863e260128d9e9f0f20d46974f8599da31fc50680251c453356708808f11ea37745e285e715a227d468c8cd49f0704cc16a8e8b133d3e0660b8c409eff108c5868c1718a93dc641a8a5916be3dc47bccc7f18f93dd65af8f31068230e47ba8d091bea2a547bc8e749efb26a43e68f7b8846397a7bcce5716ce2b7a7bbccf11e793dd66018ced1e9a36926aecd5d1ac615845164f7399e23cf27b8c669180633b47a68aab152a374c7b7c98f1cdd3db607e84451a5d2f865f08cb3192e320c6c68cf1182e3db46204a43978a179c5688b511e713db67b68be11966325c6418d8d19e2305c62a8e3f17e2321c6128ed3145e2c0c52181f519cd290e5f08cb3192e320c6c6893f189e323a7b6cbe11966325c6418d8d19e2305c62a8e3f17e2321c7aa8aef1eda0af46734ec993ba3b227a4c0211e413db65f08cb3192e320c6c68cf11eda309c52c8be11966325c6418d8d127e30946788c1718aa38fc5f88ed31e923db46138b5f1352)) (q (ReplayFast.packedGroup 6 0x37b46568cfc9a0b28ec68a8a351da9320e4868d1595ba3452632cc65190636346828eb91e2d24e649c893511ee24ec7244b15927e30945b84ae3961613326c1ce45014d2b9e71280b899cb0abc23e8ce502ee2b9a773c9c11dcd294e5b08a9314a53aae4b4896f1d563a8a6c4cc1719123162643cd51101e352a53ccca51c623dde5388cda9db70a4c1198eda9e8b27447a24cf7893a366467d8a9f19ed302667d8b5117be36641f58f3496ab2d5479a4f1b8a0a21a45ea8f1f187a242478d8bde9de32cec7784ca392ae20d434b8d2e9c3b23846e94ee999a63ba264bc7011a152c1e5a28acf1cca008467f4a098b4e28226f6cded154e2c1c64b89750bda0e3c640896b1912153470e8ca3160e17b41c78c811bda2a9c64b89fd191215344b589751c3a31246308a61181233c475d82c10bc2327463c8b85184d328e6738aa7192e15346248c6119453a7659d8e9c960f37b45838c831b1a24fc6128f7712f629e46478ed319e223dc6438d8912ce2b8c6c14a79990636347b989331eee29e40fa8ce694f3320c6c68f77145e313c5818a7918a938e65bf8eea984f2a4409e84f714b2283461c82bb14162ad46914eeb982e390a7bbcf77190636347aa8cf11d863dcc4998eeb057a339a771c3eb1dc53bae6f68c831b1a3ddc6788f170bc23bac6418d8d19e20b046138b9d190636347aa8cf11d86177c6228e391f02320c6c68cf11eaa3b0c2ef8c45144a26c45c5895b162a320c6c68cf1129e24fc6128f731da62bd433d8e0d1ea2398c621817114b22f545768c390576282a58acb011d822c5271cc423161a305c62a4ec1892e2d7c54884f714b21b5470482bb1a453c1e70482ba9bdb37b47838d8d1d82320a783cf07146e28e46f68c8f1da633c479e4ded9e0e17b41c78c81126632242a68ded1b1a320c71c8d8f03ea339a714ca95171a288c5af8a57187e347a6c7cf070bda0e3c6408c890a9a28ec6f68d8d1906325c6248ebb199a315451c8a371c723b4c57a8c0912b62e7416085e1128a327463c8d8f0d06233413b8e291499363e7838a39146e17b41c78c81191215346f68d8d190638e47698af51476325c62485e118f23aec1608c9d128625145ce8ccd13ca278c4ef8c651b1e256c74f89931c6a38f466b8b8d1b21293623a89a90a9a2e9c2908a4d14922c0462c8cb11ea2042c24b8c2b02e23864703824507ea35d42748d4c9b2328ec6418c9718ca363c71a8e9f1326364423a8b85135230242a68a370bda0e3c5d3852114923164661883513762c04658810b092e32144c98b851b1e03c45618c3918fe341a642cc8519421fd449e8ac29377320c6328d91137e26e44dd88f51c2237646ee808f090a38a475e802b139e1d9c09e8c5b189a2b626f6cded03ea3c1a6fac6371a7d29d603a88a71b65330e6568cc296d32da45064ded9bda313c53a4ded9e0e33c45178b03182e3152783cf071eef3b046418d8d127e30946478f771da53d9e4e78db697c3207463ec15b1ba525f64d38f509e0f3c1c4be85ed071e3204644854d18fa2fbc6248ccc98fb325c75d8c4919993c1e2f6838f190225f46048f0718fa2f845d38f671912096462c89330a9a38e46f68b5f14ae2e1464b8a6914da2aa446689a71ea22fbc62a8c2b02e22b5c3348c03068234246fa8c3907ea193c676876d16cd3d2679c8b451cca2b3c7a44b63920a21046eb4b6780262fdc304869314463dbc72b8adf1ace2d9c5b18b651ba6356440e8a930c22347c6eb8d63142a29fc38c83c91a752f865f08f070bda0e3c6408c8912fa31f46048c650a9a256c59188cd0bda0e3c6408ba704b20af47b38c59192e2d245518bef189232746068b411efe2f947c58b1b1e5236ac7658f710b022f7a756cc710d413dfe4d28b410f9a397a63ec97d181233c449985ed071e3204644854d1c72339c63e897d0bda0e3c6408f07126632242a68e391bda339c7bf8ead192e2fbc6248c0919e229a453682c1193a2e146308aa91546055c5db8d8d18ca256c3418be1174e2c04658810b092e25144a18cf515de32fc7858835038a33e413b8f7899f3328467c87f5050a2fe263ec5e118f13e2e5778c69197d290e5418d229ef3334c5c281571ee23de45218f8a927b31c46ac4f7f8bda0e3c6408c890a9a28d464b8c491d762d6c0ab89a9181233c46c68c6512b609dc466868317c22e9c7bf8b0116f61824658810b058232740b889451c5235643b68ced127a31fc5cf8c7c9c5326e44de8bc50fea34746504eb59e1634bc65f8c8d15dd3dfe5d38c090a9a28d42ef8c9718b23aec7a88c2b18a9346e0bb8d249bf70fd42a9840109ee2b0c0a48d24984314ac5ca8d5a92fb320c6c68cf11f02320c6c68f5512fa320c6c68cf11842305c62a8b0d1eaa3c5c6828f7312b624cc783868317c2339c6fd8c4508463c2c41a8d1a984330846418d8d1eaa25f24a7c7cd129d30866418d8d19e23e046418d8d1eaa3dcc4998ce719e23b0c6108f17127e30947698af51e0e2f846fd8c451efe256c5d388cd13523d44621860916f62d6c0ab894512863ad45db8d05190636346778277119a1a0c7be8f0b128e2cc45a28835038a2f547148ee917e62c5c6578d5915fa369275acb0d182e31527bfc5e11dd531f6697883518f92c064d480fd160137ee2ef8ec29843320c6c68cf11f02320c6c68f7319e2) (ReplayFast.packedGroup 6 0x335c6f68c6504ee32cc2ac89ed189215346448cdd168e31b46648ce71c623a9465c87f50bc2331a66eccb3178a27b4624854d1bda33745a78ae099bb3c146598c8919022f145548ded129e2be4632834304ee15645538aa31c623a9461e8cdd19722f7c69a8be50bb605946494cef91ee323c7698bc1199231846368c49168e1534644857d198e1fd47188cb916a233bc6e58d6499df2a9c551883d12023c826e5c2b115c13ad64d4895318ca1a0c51d8a351d6930de34b8f2a93db3c145548cb31bda253c57c8bef193a27b45704cd79e0a2aa46598ded129e2be45f78aa7154628fc51e8cd7178a30dc6308cc91272308c6478dcb1e7233bc6598ded1b9628fc61b8c61199224e451e8c2315ea315c6008a9117f133be64e8ae113db2d1c6328343154e2a8c5a782b11aca34dc4f88be517be27b44a28e7e97f310041178a5d154e2a8c7b78ced18720b1c15d8bdb04b235da600ccb31bda300462bccfd049e38ca600ca91196637b461b8c61147e332449c8a3d18462bd41178a5d19fa15646008cb31bda33f45388e329803314c7198777185e19a46008dcb147e30dc6308cc9127228f46118af50bf2315c5d98bf89b9732cc6f68ae11bda30dc66b8dcb196637b467e8e33138a28fc61b8c61199224e451e8c2315ea335c5f785f919de174470c8c9c99df37b461b8c6119de335a70cca9107ae297411787770bce30bc33481291c3133be6778ecd147e332449c8a3d1846323c5e28c6504ee32cc2ac81291c623d2465c4ecd8bce31e26e5ccb319fa38cc52e8a3f18c2332449c8a3d18462bd45f78dcb147e332449c8a3d1846323c6328cef139e0d441f381290bce31e47668cb89b9732741178b870eee39443348c031b96300400985e7025227145c785f914de29a460581371e5d30de6598ded0ab238c47828a3d196628fc61b8e17014e17e45488bf915ea3b4c6e7851f14ba31242a68c8919ae2f145548ded129e2be45538aa31c6a3c1468a8a91196631242a68c89178a2aa46f6894f15f233f451d8a3517a6381c5ed8bd51e3e3bbc76d8d83025232e271acf3919ba38d465c8ba71b0538d65d98cd7196637b42ac80690292314c71a8cc69b0734546328869154e2a8c51d8a3508a23d146718bdf183a2f947708e3a986f17e46f68cb30ab238c447b8c490a9a322466b8bc518ca09dc61b8d8318a63d240948cb89e930d4458f845116ae2b426c1cf051bda33f46598c490a9a32242ac8e31186e381c54888f719ae2f14554894f15f231944348277154e2a8c5c98d830b3e01a46638cb9078e2c7c2288f4717be2f945d389f49b07360c5fc4c379e0a23dc5548cb31bda253c57c8cfd18ca09dc5538aa31e723a9465c8c3714e238ca61bcf05154e2a8c5548cb31bda253c57c8f39152223dc67e8c650ab2314c5a78351131238cc62b8bcb050a154c1578bf9186e3492703ccb307ae38ca66bc5f91e0a335c5548cb31bda253c57c8cfd18ca33bc5538aa315c238cc4e78e0717961adc1eb8f491e71381e7828ded196615647188cfd1c662b8452e8cd71552253c57c8aa7154629b45358e07150a2a0c05d8a23152236447a88ec10eda020433382c717b6355462888f70aa6352c1fa8bfd1a3e2e9c5088a4318ca09dc6778d8d154e2a8c78f8ea51942336464986331e35290e6bb8b891ab22dd45214c51947e28f46e782cd173a352a6c8ca91138a335c51f8a3d1b22335c4e28a911c32147c67788f718a2288c52e8925099a05ac5c48a4316ea1a4c6ac8a111a3d364670b8c1f014e0b946c84e07996637b45708e071bda32cc67e8e3314ba3b045488d229c0f2a444e28a5d19ae348c28f8dcb18022e3c5fc4f49969e39fc4c989211e9131466288c569c33372c6008d91971e2fe2760ca3f147a0aec3f58e0519963b027a4ccb918f13dbe5c28e4c9d4b2c7c0078ea499bb31945538aa3107a30f47904ea596a21f047524f51947e28f465a8b591d83154c71ec2af1a95335e66b8e3d14463b047a88a6f14da29a42fc8a9118ae2ecc6378cdd0e65315e7828aa715462aa46598ded129e2be479c8b4f18ca315c5e5898898af3c1454885f914ba2a9c5518aa9196637b44a78af91e722d3c5118cfd1c66319462b8bef1ede29745a78cb31bda33f47198c6517de0aec61c8e351312331c158854d189232743bb822f185d3dbe6918a8713121c941588cc70a9a312464e8ccd16be08bc617866918063dbc6e98ba714be3d2462c4cd7996637b467e8e3314da29a45ca8cd70fba04246188e251712290a66bcb5d1ab538f67828cb31bda3b047a88aa9129e2be45538aa314da29a451f8a3d15ea2d6476987dd199231bc6308bb3189215346638e351e722e545ae8d5a94870f5c52e85f91522290c6b04e3598ca2d3c3928988932706444c44d8f969e2bc2760ccb315c237b2576c4a5171234fa7a4cc65119a2a9c55189a71e912fe65378a6914461cca7a8c46714da29a451f8a3d1ea2154c1428bf89ea32d643ee828518dd253e4e08ae099932fc451d8a351e7531966328f0515522a9c5518d0b19922be25fccded19fa32cc5fc82af1c652fe65368a6917f231ba49dc9a505623d92673cd1719cd39265f88d8918aa38fa78bcd031956156275cce3114ee336a7aacf5519e23b0a656c93f184a2bd47698cf11e7924de4e0893714f237b2782cc651e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c426e8ccb31ba128f66598d029b0b2b746c24c9f95ba327a57ccaf91e093326659849294db08cc1498ea2947f08cc7514ec982c2342a78fcf051e3e2be24edc9db02c201fc7644f0d93ba27847584a6592422992659ccb3174e3c32659ccb3174e28fc536854d189231846648939147a308c6478cd719ce2fbc75a8ccc9967335c536854d189231846648ce71bda32cc2ac88351c612b862cf8b0a94db29b46598ae1198e3cbc6f68cfd02ee38ca536cf2f173a29b47828cb315c2331c5538aa3155237b44a78af918ca3ce42f38b8f19ae372c61c83f5147e341451e893518222bd467e8a6919660abc7194a6d94b23dba632cb8f19ae372c6598ded18ca09dc6448a6d197215647528e3094d32b846638b9d1aa20ecc6a54a6d8cd22fdc5708cc714da29a43fa828518dd2b866598ded15c23c145538aa3155232cc6f6894f15f2363c79c8f2f19ae2e3c6e58b85173a28fc6828a3d126a304457a8c8919fa38cc42087771c9e19a45fb8af719722d5c7828cb31912335c5c78c651b962a9c5518aa91bda253c57c8d8f1e723cbc67e8e3310822e745c28a3f1a0a28f449a8c1115ea1ddc727866917ee2bdc65c82770ab2264c2e08f491c612bde5368a6916ba2e540948d5a9b1f335c5c78dcb128a31946c78cb315c237b2723cb9b1c8d299e5c38b9314cd2e3e5d38cb31bda3cbc5c78c610ab238c457b8bf917aa38f470b82451476315c52c8c8918ca1a0c5378a6b147e28f44ab8835160233bc6978ac1198e2e7c5ce805f1aea39340858dcf0cd138f663288cd166e2dfc77784811cc928ee56e8c9f171d2fe67828f2f14b22bdc6f68cb30ab238c45c78c611552253c57c8c65119a2a9c5518bf91dde3c942408e65166e385c3f58a3a97f33cbc52c8b7f1c2e1fac6778a0b198d28d65488d78947733bc5058cc695ef2b745c789a9193d33be6598ded1e5e315c52c8a3f147a178447b8b9d1b9e33ba70bccb31bda3cbc62b8a59147e28f46018a0d1c2d33be3348e4c971f3c1451f8cc9127228f46118c8f196632245548ded129e2be42ac8aa715462e3c71885e1198e179c3fa8f3919de32e25c7ccb31bda3cbc62b8a59147e332449c8a3d18462bd45c78a3f199224e451e8c23191e2bdc09e85e1198d2bde61c83f50cd22aa47978a3f199224e451e8c23191e2bd457b85e1198d2e3e5c28a0c9e5f2b747828aa715462aa46598ded129e2be47978f39171e28fc6368cc9127228f46118c8f19ae339c51d8a35171233d45778cbf17f232cc2ac86fd1c612fe65fc8add1bda32cc5c78cd718da332467385591c792fe656e8a3f18da332449c8a3d1846323c4a98c650d062fbc7858d849c7b20d47184cef947e332449c8a3d1846323c63282771d493cbe56e8a3f171e31b46648939147a308c6478cd719ce2fbc64e8c490a9a3cbc09e8add196637b467e8e33171e31b46778e3d014e332c5fc4e3d95ba32cc6f68cfd1c6628fc5c78c6d199224e451e8c23191e335c6738bef193a31242a68c8919de319413b85590d6e38f465d828519723a947184cbb95ba28fc6368cc9127228f46118a91191e254c632868317de32ec5278d23017636145608ba716013cbe2f08cc697f328fc6648939147a308c57a82af0d6e055c6a54b8f9e0a33bc5548cb31bda253c57c8aa7154628fc51e8b8f19de2fe44a28f2e97f333bc51e8a3f191e3b4c6648c611892153466b8dcb17f228f451f8c8f1da623dc5c48ded19ae372c59e8e191bea373c266816b0d72364c67e8aa91476381c69f8b6d16ea2e4c53e84391cda2e746ac4bf98afa331a5c7cf39171e23dc6478b591da61f746648c61189215346448ae1169e0ac46328a6d14d226245d9892117f12e3e4a28cb31bda2e3c5704c01969e0ac41a88e7e971f2d3c1588b8e97f331bc65c4f2f99ae32cc6f68cfd1e5e2fe46648c61189215341f38e330ae2331a797ccb31bda2b846598ded19fa38cc66b8a6d14d23cbc68a8c0117aa335c6598ded18ca23342ac8a3b146a0bdc7188301058218ac6738cc918c23b6c7774f2f87ce2fe46648c61189215346448cc7171e2d5c65c8b5d18421f7465a89351a0a28fc51e8b9d0582304457a82af050a35427b2c9a51ec92e3e4c48c649803335c60082c119cd2b8e5718d3e980333246308c490a9a30041f38cc6980337b467e8cb31c0e30047194ecd97262a347764c01827a2a4451f8a3d1c7a35f45418a8516da199c65a8b5902ae352a71eca3f147a0aec3f58e051996055c71e4e199a2a332463089ad196631944668559147628d45ea82f71dde38c476dcedb1cc92cf651e8a3f191e3b4c6648c61167a2d045848eef147a28fc47b8dcf099a364c6f68cfd1552381c70c4df5947e28f46e784cd1b262aa44f68a7d172637d24f6c7190ae22db270cc2f71a7e2db45c9871914f933be7828aa715462aa46598ded129e2be46778f3919ae38645fc8cc918c231242a689ed1b960f9c6004e199e0a2b745538aa3155232cc6f6894f15f233bc79c8cd717de28fc51e8c9d18da3124664854d1272308c6738c8f0bc2179c66349ed99ae2fe46648c61189227b42a64bf9947e28f449c8c2319ce0b046474c018bce331a6e5cd05147e28f447b8cdd9782323a4f6c57d0bce331a677cf0515ba2f1466b8aa9196637b44a78af918ca0d0c2ac8d05147e28f46778add178a) (q (ReplayFast.packedGroup 6 0x3a8c7a18aef197e36ee51c8a371dc92ba647b8ea316e23d0c5744e7b9cf636ea67fcded027e2b245538e9f17e6200c67f8d571c6133fe6f68ba7027e2b245538bef19fe3a7c7978bf31c1610646318749093a200c5838ded1b922e9c67f813f15922fcc63187491c1638c46258b37165e27bc687813f15922a9c5f789eb1a161a745c88a95154226846d983b30aae3c3c73b851f099a39146bc8d411506386a6d9c9a1132e04fc5648aa717de27ac685869d1722318c3878bdb1a06147c5e28ca7178e3b846d98a6c93df398c2188a6d12ba27ba625cded027e2b245f98e31154e2fbc67f89eb1a161a745c88dc9174e2a54631870f0e92399473389a1086227fc53688a717120d9c0158bc5177a3bb2583ccfb168a2c1c6258e67132e26c421889ff14da38c43878b19114e36cc1b38b1b091a2e740c34c4b9bda2e9c09f8ac9154e33fc5f98e2d100a318c3a48e9f1c16200c5a28b071cce265c21889fb14da312c6d788a71c6127be4538dae9b93343c6f68ba71b9204fc5648aa717de33fc74f8d15071e3204644854d18923cbc5f98e2d100a318c3a4849d17962d5467b8cfb168a399c4fd8d47169e314c18b8aea95ff29645754dc99bda04fc5648aa71d3e37245f988031aae38c2566cacd1419372667f8c630e9203e44d38ba71cc533fe09f8ac9154e3a7c6318749100633fc6e48aff13de33a46f6813f15922fcc0578e3099d329b45d3894695ff37b457f8a6d027e2b245f98ce9052638c2674caff14da37b409f8ac917e6200c5538e9f18c61d246e489471aae38c257fcded1b92269c09f8ac9154e3a7c4018cff17de2fcc6318e2d15fe37b409f8ac917e608cc7184aff9c622b1c57f8b31165e371c4ce8db296ab2b241eb8e329c273274632ca59141929b6687813f15923a7c68a838f190232242a68c4918c22aa44018aa31bdd37266f6813f15922a9c74f880319fe2fbc5f9849d1b9229b46c6813f15922a9c74f880319fe384c6324dc999f62d346e48e309c2737b409f8ac917e63a7c68a838f154e2fbc70981291c6232845638b5498cb343c09f8ac91d3e34541c78c81191215346248c6517e2333471f4c659a1e04fc5648e9f1a2a0e3c6408c890a9a3124632895b199a3d82632c13f15922a9c74f880319fe27446318aa91cf604ec5a48c65134233a45918ccd1ec131966878c65027e2b245c481d1154e2fbc662870115223a7c4018cff13a2318c5548e7b154a2d246668f61164636ec4d88ce70bf230b47668c331bae19a2632cf2f15d53d8647b8b711e863b5a536cd0f19e23e02551c96d154537264e8813f15922a9c5f78e13158e178c6e44c3387ae30ca797cded027e2b245f98e311a1e3cbc5368b7111ee3d0c09f8ac9154e3a7c68a838f190232242a68c4918c22d044d58bef1ec22bfa536cd0f1bda04fc5648aa71d3e34541c78c81191215346248c61168226ac5f98bef1c6229b457f494f959229c47194aa99a1e2b2474f8d15071e32047558d1696e328e451b8b7095473a8c49c4f2f827e2b245538ded027e2b245f78bf31e5e38c2553cded13823c065f98f011c653cbe49a8933168226ac09f8e9f1c5a2bfc14982331b512fbe5f78af89d6b2a7c5508cc515f12fbe53b8e3299af0af476b4c138d6e11f43bb8a591416304c6174c2393be30f45648d1495db26e44df8484995732cc746c9df13c63c82742cd17127226b41588b4715f60b047934b27951e058452d8bda9dcf199c00582d31706296c72c8d4114961c645d74d5d8fba0a046ae4cfd99fa29dc5b08ee7138231dc7598d1494eb1b3458e8ad0986f361464e8c1b1ddd2d866f68a7714e2314c5628b0517e52afe6738ed3058207dc55f4cb79a1e31246308f3b1272345c67382c103ee32da589c97116253b8e4ee89df1dc533963bb8a5519c93aa65b08ea899532e845e78ca89d9f26c42798ece95e32d3c0c88af092ab255461b4e9d934e3a7258cc95d163229d2616cb8514ae30b2793cd131e4d29864ba8a609d2b276474a4e71964e39c24c7c98f1d0939f64ec8e7c92c325847464e8794563a1a5dfc9bd13ae2efa719ccfd195638ca5f9ccab0ab138de71b8bf29a071a746814ecd894a3b325faca5717e93db64ab8f6c986f2c7461b4f2b963a3caa580c9571601282e52c8a0a98532744614498b8762262a778c9a71de12d561f58b5493b7276c3234f3392ba3cca787c69d1e1d3a9e52a8ea69da3345c7684f439a2e3d0a55cca911a1e179c3808aa518662ae45f58b9315da13342cf8b0a95731c040f981991afa2ae45b64c338e0222c42838d7d18662db271dcd871c762c42789c6971b553cee79d8bf095bf28a45158ade9eef28f47bb8ac494e737b45398a771e253bd651e85591dea2fa46554c8395ba2c0c6248c9c95bb25946248c9d16193c161c78ca099fb33f46f6cd0f1bd93c5e27b8f6698372d140ba8c1a9c7728bc71d4f4787d63d1a747c98f1d1d3cfe5a28e609ecf23747b74b25964a3d9a79bcc5f0e021a7479b4c01939e3002681cb91151e3bb2659ccb31382340c77a8f3f1e2d34566598f169dab345476a4c91996625c41498c909dff32cc2f68c911dfe38c2562ccb315893a7e74f8f04948332cc5204d979966365a6feccb31bf938ee68a8e3a98db2b746364da1996636826d1ccb31b452aae6598aaa9b3732cc6cd4b119906) (ReplayFast.packedGroup 6 0x33ec67b813305aa1d2460c8e2f1c5628ac6f18c091262256c5d28ebf0bc61d944f38acb1ed633fc6904ebf94a22b245538bef158e127467d8aa319ee2e944988e15011e1d2471582d51c5e04cc5958cc118fa33fc2d38c671a4130265648e0b1b1a36cc1c78a51154e2fbc5638aa319ee38545548b2b1d3e28ac6f18c0919423204644854d189231847208d871e4e0ad447b82930e9238ac099849d19f62d7475f85e30eca279c5898c7d14113afe5648aa717de29445638aa319ee2cac74f8ebf1592382c6c68db3071e29445538bef158e2a8c67b8e1515522cac74f8a2b1bc630246508b5d190232242a68c4918c239046c38f27056a23dc149808f0e9238ac099849d19f631f45048ee099832b245538bef1d3e3afe75a8ebf13cd282667f8a0918f22f1456e8ba314de237452c8b8519823562604c293011e12745648aa717de33ec563845118121f047708eb494572b245538bef14a22b1c5518cf70e9238ac70a8133093a33ec5958db3071e3204644854d18923a7c4bc895d114e08cc7998ddf16662c8458d8f3511ee382c5ef89e71b1a2e345478c7d19fe328463c8add17321fd453788dd16be29645c28e4d0cd233b47818dd50eda28ac7388d591ba21d6c0a98a1d15bd3b8e0078b1f1dc52a8e6d9838f190232242a68c4918c2259c5514a5195922fcc7184d7b9af629446be4cff968a2cac4d38cff16922b245538db3071e3204644854d189231847208d871552263464582b1169e2bec70b89431e4d33de24e8ac9154e2fbc67d8b451656269c5548e9f19ee306c73287cd13ce378c4e88b4d13023782595cac917e62e9c7188ac9154e36cc1c78c81191215346248c6116562a8c23089a717de2aa474f8ac71dca39947318977166203e46e14cf795922a9c5f7849d19f633dc79f4b2b96562b245538bef17e62b1c7184b2b88c22e9c4d38ac9154e2fbc24e8e651cc630a407c8eb517bd2cb65648aa71d3e229c1198f22987737345fb8c3a95972b24262849d154e2fbc4fd8eb517be2d344e88e3d1a62322a5e7c49d15922a9c5f789fb1d6a2f7c5a689d11c7a24042f18dc71a62322a4fdce3d13f61a045278c8a967b23dc56e49fb95922fcc71889fb167a2f3c63e8e3d155216dc1e3883d13e22b2c5968b2b168e27e44fb85db1916273c0c88e891d320bf421688950c8a34cc27f894d1cd201dc42b8e7b1a5213ec6b849fb967a2b2471e8bd3154e2fbc67b8b451a8e27ec64589cf03223a242308ba71ccd2cf65a78c8a98fb3cbc5478c8b1e5e31f459e8df498fb06445a78e3d139e3a242308c1b0d022b247198f2f171a31bc63e8b3d13e131f67648a5b1b660e3c6408c890a9a312459b8b47167e2b741278ded18aa30ac24d8e079c963a3e334834118720aec7474df595922a9c75a8e3d1bea381c63e8e3d0d02293c6454c7d98fa27c45a78c8a98fb296447b84c5151e38f45648aa71d6a2e346d9838f19022fcc5988b371916273c7448e33085a093c5068669068230e415d8e8f17aa3b246c48e3118aa0f1c5d38d749d1f093c52c8b5f17b63a3c63e4a4f939e293a703cac9154e36cc1c78c81191215346248eb51c7a23dc1f38c9d1c8637d46f68d889beb2f4c5648aa717de306c67b8a3a972f2dfc52c8a8f062e2e5c5068669194e0bbc5854c6f9b660e3c6408d891c9231ba4f8cd6513e234da70ccafb1e4d2cf65648bf30b6e38c2527cb4f03223a2265dcb4f06a23a226bac63d1212229c2d38cbc9b7736cc1c78c8117062e1c6c48e429bdb148456a4eb99d7237b27c4cd0f1f113aae6878eaa9eab343c7aa4cad9a1e32b253cca791bd939266878e489b13343c6c44b639a1e2d8a6fdcd0f1bf53e166878f8493fb343c4fe4ac39a1e2b0a781cd0f1e053bf66878efc9def343c77b4ca5994a37b260fcd0f183d38c67188dec9913343c6444d9f9a1e367a5f5cd0f17d5375e6878dd69c47343c7114a7d9a1e29f26c9cd0f1b25314e6298dec96b3343c5ac4cc79a1e331a6e7cd0f1b9d33c66878cf0988b343c6224e9196be2ddc5158e9098df31546dd8c6e99df2a546534a6b982e315465e4e879d0e3752537cac90d6e38ca62bc7c11a6928ee3a48e2b168a35945a78c8a9c2f37946a3889f12c1325e5648aa7192e2fba71ec72519152fe662a8af79b763b5a6c7c2b119152b865498b9315c138166878e0498df38fc76b8a6997e23d0a682c3b1197d372e1278e32971f38cc2838d0a9d9b343c6d9838f190232242a68c4918c239046c38aa90a4a17847934ce994722f0457a4ee58526251a7b9cd0f127e30947b98ee49c0b28cc5188e049633343c51c8a371c09325e34e8c969d932b245538bef00fe3b22536c6970dfa32f270dc2b114e5391658d82331e513dde73b8f769e033c046f64e779bda277c7804c8b9bda2b244a78bf318a5279668789e5138231247bb8c8a9b672b2474f8d1495bb327471f8bf115ba3d0c58149ef92ce25b465f4c8b9916153257cc647154e2be2625cd0f1b113b1e7638dec958b277c5838ac49e2b3c546f64dc99a1e3222582cf3b19cd277e32389df13c62c145508aa51e412c1e3238cdb147a2c145508aa51955318e51b8a3118d331a479d4e0b9a1e33c479e8b149e5f27844f58d579592342c5f74add993a2b7471f8a39146e2fc47724adf9a1e19a41a08dd31a12288456f8dce997f))) (q (q (ReplayFast.packedGroup 6 0x388652d8f73151e325c5aa8c311c4235e46e3cb91153e155c1818f0f1caa13345418d4098fb2af451a4c659ee62cb46dd8b551b660e3c6408c6f1b1231947214b279ee62e0c64b8b5517222c9c5648e331ee62e445478a9f14b6325c5aa8a831af230c47734b279a82199c2668c311e1e155c5934b8f95923dcc64b8b55154e2fbc69f8b6d17222e3a7b9cb2d1ee633c470a8c449ee73dcc47b849d15922a9c5f78cfb18fa2f7c5a689d11b660e3c6408bf31c62178c4808dc71a622b2c09e8c789a6334c47b98ac9154e2fbc24e8cfb18fa342c5968db3071e3204644854d18923cd471f8c55193a362452c8ee3170a3b245068ced1872002c15d8e59157a35ea79acbf1093a2b245538bef19f63dcc63e8bdf0bc62d344808f3515e623d45968db3071e32046ee88f712b62e9c2ef8aef163633aa6eecd891e12315467381f5057a3b5a698caf3027612745648aa717de33ec6988c8a9dc72b246e54ddb9bb637747714af395922fcc24e8aa717de33ec63e8bdf1c6227445794f73893a2b245538bef19f631f45968c6f1ee62b245538bef1a162dfc7648a5b159238cc458824f152235e415d8c39173a39327b9cf731b1a36cc1c78ac917e63204644854d154e312456e894f18a612745f78c7d17be2d346c789d11a6204ec744892119422aa45518c611c82361c65d8f2703062ecc4018de91c5a26945278c7914de342c71988b1168e26345a58e9f173a1fb44a487f51bc2378c6b98de51cfa2eb43898ad317a21b144f984431aa20fd405c8e011cb6389a6f0c9d115922fcc2c08de1120238c2698cd8f168e26944c6849d15922a9c5f78c7d17be2d344e88b4b154636cc1c78c81191215346248c611c82361c5548f6515f63c9c4a189451a6239f46df4a4f9b1e2d1c5518db3071e3204644854d189231847208d871552293c1f3813b1c313a060ad8bda98fb2b245538db3071e320475a8c7d1d02363c71c8c79159238cc7408d8f1aea23d45e58a8f15422e345968db3071e32045f98f891b660e3c7408d8f159238cc6408c890a9a31247038ec914b63a045e58b7f1d1e2e747264e07993a37b27c4cc6f1b1239247218b5f14b211f43bb8c2f1f1219a47188f0919ce302c09b898f1ba53a3e5478b8d1d1d38e65968cf1188a38e47034d759d02363c5e58ac9154e3ad463e8aa1165a36cc1c78c8117e63774718883d1aea381c6c68c791eba2b245f98e811aea2a9c75a8c7d1b660e3c6408d8f1c0e31e47648d8d1c6237745e58c890a9a31247418ca11d4a23dc6ef8adc9ebb31bc6c48e4911ee390c7528a59141a3e1423e8ca118721db471982af1bf6339c7ae8bc50c662c3c4f94d7595922a9c75a8bf31c6237747408d8f179631f46d9838f190232242a68c491aea3b245bf8e4315ba305c47b8cf11d4a363463c8e83194135d67408d8f165a36cc1c78c811b122e147214f5d965a36cc1c78c811b1231545518aa91d3e3d7441a8f091b1635d24b0ca131c513a0674089cf19153a065648aa71d6a31f46d9838f19023a0476489611c16363463c8a6f1e5e3284741cb99151e04f42d58e829e5f3cbc5648bf316a2253c62989211d1125867978cbb19153a0e5938c311ce53a067978b2d18de23dc65d8c8a9e5f2cb46d9838f1902322409d8f2f1702362462c8b7b170a310c7b28e429e5f2b245538eb50d022fcc71888f5027631f45518db3071e3204644854d189231847208d8715523a7c797898d134a2d1c7b28afb19163c9c4a18945169e3a0474189f112c21f0459a89b71bde25ec4f38ec915aa315460b8cf11b1a31e46578ca093cf2cb46d9838f190232246378c591c92280c76182bd157d3cbe5968db3071e32047038c791e5e3b246c48e4918aa3c2467381f5057a3b5a797ca6f165a36cc1c78c81191215346248f2f17e2392471f8ddf19393cbe5378e071b1a2a3c5968db3071e32047978d89159a31544f34f09965a31bc47b895b1b660e3c6408d8918aa26a441a8a6d1e1234bc6468cbc9e5f29bc6d9838f190232242a68c491bbe32746f649e78802017c6738cb114da2c026efca5b1ece30e415d8a0a9c2b305c62a8dec9c0f2b245478b8d165a33c47b98c4514b63b247758e330eee093c7034acd965a36cc1c78c8118de36247218a59159937865a68de0965705c47274f0994da3c22528cc791c8633de6788c16930b18f44c284fe962734fc5598d60965b2cb45898cf7192e2d545648aa717de29445638b2b154636cc1c78aa91d3e127470a8ddf1c2a2c4c5648aa717de29445638b2b1d3e279c52882930f9a25ec0478b1319ee325c5aa8ac9154e2fbc5638db3071e3204644854d189231847978ee10b4e2a3c5e2802b18ce2ef46958a51177a33dc79789eb192e2d545648db3071e2f346bd8e330a3e1fac0f98f0f19962f745ff8df716da10e45448bc9084a0eac1778bbb1eaa352475b4d2b9a562f445b68667099a30c47878bdb14ba0eac58249e793ce3cd45a98c8a9bbf378c4ae82331bbe3ccc5998b1b1e6a382c5c48bdf1b1a2e4465081291a7e13342d58f0e965b2b245538bef14a22b1c5958aa315523a7c7728b2d1bc52c4e67b8c9716aa2b245538bef14a22b1c5958aa315523a7c24e8bc70bc61d944538bdf1bc62e447878ee505262c4c2668bc5171234fa67bcac9154e2fbc5288ac716562a8c5548e9f093a) (ReplayFast.packedGroup 6 0x27544eb8ba313ba3c845eb8f4311ee27047bb838f19023a9c6698c790bc20af46734ba39ab229145d18a1911b229e44f98acd083a328464c8b9517ce30ec63c82cd19a60a146a84b3b961a177c5264ea785fe38940b5876d13ba3c845eb8f4311ee2d6c5c48d8d13823ddc1c78a79159a32845ca88771c8e30ec7538d6097af3c844bc8a31146627946308e411b0e27047bb838f1902322c3418bf11d563a8c71f896d17ae2fc471f8c5513823ddc1c78c811912153479085df1c922c8c6458b491d962cec6158a4d1e0e29e45d3897913ca31847518b5b17162e244ee8d8d119a27645ce8acd19422e545b18e91128e001c5ea8da297af23dc5eb8c8f1b9e19a42ef8e49149a3c1c6168bc103d6255c21189b11a5e20d449b4c838cce368a790c9e518c23c846418bf11e7638fc2908a4c9907320c5b88f210a4229345818b8903ea33d46734a4d93ca27047bb838f1902315464e8a4d1b113a9e21c8f1499a718dc2b88f1499073c844e08f77071e3204644854d1dae320c62a8a4d18963c844e08f77071e3204644854d1906096460f8ce6949b26344e08c8b16922d047654c1f957e07dc1608d129b47271c69f8b6d172203fc6d14e8799da199c3348f0716be2e244e38b9516ba3a1a790cf0716be2e244ee8d8d138e27047bb838f1e42307c7688a4d1e42307c76889e518c2334c4e08c8b174e338a669cae9126e3c1c5c489dd1b1a27047bb838f1902322c13b868313ae274c2288d3919a613bc41c8bb318f227cc46e8ea71872326c1fa8b931aa2110c78a4ea7985a3d9c67389a103d629ea526cca1172a2d746fe866919da199c743cd3f1ac22c4c5558b8d15623a1c1528c3a9bfb3c1c4e08f77071e32046168ce70a4a31e452c8f6696c727946664a7b92ae1bf47c34c9b938e19a46768c390cce0fd469f8d61162635445448aab1e2a2abc64d4c1f9e4223dc7838b8913ba36344f28c611c82361c4e08f77071e322c5f88f3b1dba38fc60f8c55068206646168cdd14f62e546508955126d29ee4e08f77071e32046458d3f13c236241d88c7c9e43279463089c119163c8476e8ba718f93c8649b89c11eee0e3c4ee8d8d159a32845ae8b951e4231544f28c8b174e3ca46668ba712b6279463089c119161a0c53d8b891402280c40c8b631bfa206460b895b1b1a27047bb838f1902322464588cd0d0607d467385e1149a31e26fecd971bfa33b40ee8d59142e3a9c56b8d3c94f732fc53d8b8913823ddc1c78c811916233412c8a571b123b945ea8b2715222aea53dca7b19cd31f67948a789e0f21044828f14957717e47764acd9382322c13b89d713a6003c2288d7e96c727047bb838f190232242a689c7191623343b6816b19da2d8c7268e4f14aa05c46c48e9d18553c864e08c8b16063b5c53c8f290d2e07d467349dd9382322c6788f3d182e2c5462a89dd188a3c844ad8acd1382322c3418979057a32f46738a79106a3daa566cb031c8a24da596c5e119cd3c866788f8093bb33c460b8c551bd927864e38af913c227742dc855d1e4131be4f089dd138e2be46378b9117262f7c78a8be50a0e2cb45b64c6f9a7e2cb65e28d8d13823ddc1c78c81191609dc4eb85e7025229e463c8ca110be114468e4b27894a0f5c78a4b439ee623345a14c1f947228dc60f4a8f947228dc5ac4a21944228746e94d979402280c6cb4d0b94ee3ddc710cb071c652b166d98f7713822bc467e8ac519b62fbc7598a3c9b7724c471f8bf11ec1337647b8a39146e33725c7ca3d17722b945f24c658ae218dc5628e329ecb31247b9813f18aa32747b28c2a92fb3dcc466897c9ef72cec0ed8f7a9ee72b245538bef1ee62d5464b8c6518622e3c6dd84cd1c42342c5478f0f164e2e3c5968db3071e32046378a031c922b3452e8abe964f155c5ed4e21959a36cc1c78c81165a2e3c7248c6f1406388452e8abe9c432b2471088b11c6538866328c311ee6325c5aa8a911af12e3e7b98ac914b631946188c9716aa2a9c5f78b8f1a1638cc4588a911af12e3e7b98b83171e38846324b8f94b631946188f73192e2d545488bda98cb2b345648f73192e2d545538db3071e3204644854d17de002c3338c650cce2b347b98b2d1b660e3c6408b8f0cce002c5648f73192e2d545538bef14be296c5c18e59164e342c55e8abb1a822a440ad8b731e0e35e25c7cc6f188a23dc5c48b8f0bce0f9c63c4c659b76297c52d8b831cb2292c5938d0b157a2aec6bd8d4115220aec5b98e09144a288c65b4dbb959a3dcc5968db3071e32046378c4511ee2e245c785e707ce31e2566cb2d1b660e3c6408c890a9a31246308acd1b76392429085df1e7536ee7b98b2d1592325c6d9838f190236ec5938d8918ca390c7478e329b773dcc5968dbb1592325c5aa8aa717de342c63e849d15922a9c5f78bdf1ee62cb46d9838f17e6376c09e8aa31b660e3c6408e1519e231e42fc8ecd19cd376e6378c4511ee36340948e311942376c47a8f090bf2339a63ecb8f0cce001c6768c31180a319452d8c7d1cb12b367b98c9716aa2b346768c3118ca296c5488bda959b3dcc5968dbb192e2d545668ac9154e2fbc0058d311a163dcc5968dbb0cce2e3c64b8b551b660e3c6408c890a9a312452d8e590ede2af456a8d7b193a0aec61c870b1c992b365488acc9a633dcc5968dbb192e2d545478b271599)) (q (ReplayFast.packedGroup 6 0x298e5318c4498af2d4462b4bfb968a26c47324ee18b4e3b843b28908969b16045a68bfa99fb28946e94eb397de3acc67e8cdb14793c1677f8ee91e093bd67248ef4949b2fbc4ad8b231266233424e8bdf13a23e0a5f7ce490c8e2fba6abcd571c93392452689e518c2148412c85df16093e1e4ab8f869c932e7472489c713ca27047bb838f190232242a68c6113de322c58981f715ba36ec62a8c1719e2149463c8c7d18720aec5268a551e2a2a9c4ed813d127131f65268a551e2a3dba57cc49f13e5322e72489e5195a29344e08f77071e3204644854d173a17841608c7915ba295478a8f6f18720aec5268aa7138e276c09e89389c9323dc16085e11c9229344e389c11eee0e3c64089e5170233d45818c55193a305c52a8cf118f23e142908d969c93177c526c9c11eee0e3c6408a4d1b12392462a8f61128627046458af9174e31f257cc9c11eee0e3c6408c89149a31644e38af912be3c344ea8d8918aa38fc5778b3716b62cfc6218d450c122d1c721881902e225247498ced0eda29e472482bd19ce35647b08c451b1a322c13b8ea519421fd42f08c7893ab271c57c895f1e1a27544e08c8b0686274c7658bcb1a6e351c3b389369e2b05dc0128f149d9727047bb838f190229346c48c551c7e39247b08b2319163b2c4db8aef188a275c63c85e1057a339a4ebc9c11eee0e3c6408a4d1b1231547248f611646322c7658c451b1a09dc4eb89d3147e2f143fa8ca1128a338251fc9b7027a29346a289c11eee0e3c6408d8918aa38fc5778b5b140639244a48a3f02ae271c5c28f671f0a30e43b68ac31432356251fce43057a2afa69acc391ecd29365268949126e3cf46788d8d17e238fc4e38af912be3c345a289e518c227047bb838f1902322c1a188cd13aa274c2148d471a6a2f2c5e285b70f8231e46508a3f135632747b388dd027a0a144ec4a3f9cca260c51f49d998720fd46a74a4d93ca29347b089d9134e33324eccba7138e2be44af8f0d168a270464588cd1cca271c57c895f1e1a10a449b493995222f6a526cb49138e2be44af8f0d168a27046458b2312863b2a4a5c069161525264e38af912be3c344e08c8b12922d245a2894b129229644e38af912be3c345a289a113ca31844e08c8b119a2fc471f8a4d1272271c57c895f1e1a2d144d089c1191623344bf8e65085224da49ccea3130610a449b494b929624e459189d8927324e452c89c11eee0e3c6408c890a9a279447b8b1315ba29740fb8ce69297271c57c895f1e1a2d144e089e518c2322c466894b138e2be44af8f0d168a2d244e08c8b1646250c765494b9ec22ba452e8ccd1efa339a4a4c9c11eee0e3c6408d891c92252462a8f611646271c57c895f1e1a27046458b47129631544b28a691406297455f494b929632f24a4ca591c85252e4db89d996363b2a593c8190eee393a4c1c9831cc927765c481291a7d257e4af894313b929a671f8a691605257e4ee8b2f12be2c4c59389c11eee0e3c6408c890a9a36ec62a8c2b1382322c2fe89d913aa25244a54b1393ca31847208d8713823ddc1c78c8116252c9e593893116422fb44f28c6113ba33dc65f896f12be39046c389c11eee0e3c6568d8d19422c7c7938dbb190232242a68f0715ba2cbc64588cd17aa27846a289ab130636d2498c931162a2df469f8b6d17263262589cf271d563b424c1c9831cc13c1e58a8b7d138e3c1c58986691ab6320a589cf0717da27744af89e518c239046c389c11eee0e3c6408c890a9a30b45908cf716262fb44988b7d13ba2cbc4af89e518c239046c389c11eee0e3c64588cd19ee32fc4b78cad1b1a328458f8f2718de36ec4f08ccd1efa3512589ccbf19ce25ec79d8c631625356e34e870115552c4e5198e4798222bd2590c931162a2df44ee8b21138e2e547238d3f1626358414087dd1b420a945168ab11ab52fb64ee894311ed24c64ee8931128623da498c4cd126227946668bec929b046c6ac4931800e277449889431df924c60038c71162a2df44ee89c11eee0e3c6408c89126236ec47b8c55182e32b46c6894d13ca3184333893111ee2a3c77b8f3b195a33b44e08f77071e3204644854d04b23c846fe81f715b9253662c89a7165e2c844e08c8b0b2e23347bb89d513ae25345ce89491ab22e9c01d8e6513e629e464a872d1b01391e5ca8b1516fa35847238c998e323c5258ac9dd025233dc4e08a79009a04a45e289dd12be27946308e411b0e3ddc1c78c8b0b2e27544eb8b1513e6328458f8c9915d12c564ee8d8d19e23cf44a18b1499ef257c4f28c611c82361c4e08f77071e25a458d8b1d1e4e32846dd8d8d19ee315250bca4b1cb12f5e1d58cee967738fc5f88af79e862bda6a2c9c11eee0e3c6408c8918b239247a18ec29297252c6a24f2193ca31847208d8719ba2c12641cced1872320a4eec9dd1b1a27946308e411b0e27047bb838f1902322c2cb827713aa275c4e98f21178a01342f3812913e629e463c8ca11a723384162833911ee2ba44f78c9992de1074793834f19313c867908a2f167627747908bd71e8623dc5ce8b5b171227047bb838f19023c1c50b89dd1e422f5c7a188f71b1a27047bb838f1d0e32845668936942f393c6168a170eee339c6ac8f150bc205ac5708c7896772cec4ee8f2117ae3d0c47b8b9d16b62e246c689c11eee0e3c6408c8b0b2e) (ReplayFast.packedGroup 6 0x4f46a54f439e86340471f8bf1167a2cfc6e78e4317a6342c1c78c8115422a946ab88cd174e37b415e8d8919ce36645fd4b3d9c6e342c1c78c81167a31e46808e3f17e22bdc40c8a59170a2cfc5e58e4d19da37b461c82bb058e2f4c5528aa11aee282a7a1cba71a0238fc5f88f6115422a946ab8b0316363ca475c4b3d9a0238fc5f88af7103229645c28b3f179639346f683411a122eac5e98aa1154a355c4668cf1167a31146cc8ef11f012cfe6808ded167e340471f8bf115ee3d0c40c8a59191638dc685838f1902363463c84f71e2e30e41fa8c0e967f2cfc6808af917be311257ccd011c7e2fc457b8f43103229646458bc51c6e342c1c78c811f0233c46c68c7909ee3c5c09e8c3907ea2be2607cbc5071e04f457cca0f1a9632843918af89e873d0c59fcb45167e2d1c6074f439e8634046f64f439a02342c1c78c8119123d0c5398d011c7e2fc47b08aa1154a30046ab4f439dd631645ef8d0b071e3204644854d18922baa5efcbd31b322a845528d57119a306c4d38be513062f7c5a68cbc99172a845528d5706863ae46458f4319e6359459f8b47181f340471b8d0b071e32046078d011c7e2fc457b8d0b071e32046448a7714b23cc46218ded18b129de6808d0b071e32046448eeb1bda3162607cc791bda311259ecd011c7e2fc457b8c431dd605c459e4cf397a62a845528d5706862d146cc8d649a03342c1c78c81191215346248d011999373e1588a729a0331546808d0b071e3204644854d1b9e30ac71b8c1719e231e452c8cf3181e362452f8aa1154a3ce446e8b8516be29dc09e84f71522393433483411872263c6e98df907ea0aec75c88e11a4639546ea4d019a160e3c6408c55191215346248c9d1a022a6c2908f4095372a6c5d48b7b134a38dc685838f1902305c6788c7915422a946ab813f153a2a6454b8a771b122d044da8bcb1c363ce42f38d610cce001c70f8dff1c0639743048d6b1496395a680cc2b1a0235a45d3897c9ad309646c44d019a160e3c6408c890a9a30ac6248c6115422a946ab88cd183e34046c48e9d1d713956692810b1ca9303e5508aa51aae23346cc8ef09b9f38dc685838f1902305c6788c791b9e29646794dcf9c6e342c1c78c81182e33c463c88dd170a2a845528f3914b23cc475c8dd596be342c1c78c8115422a946ab88cd153a2a5c61e8bdf17ca306c6c48a5f09ee2a4472686691baa28845138dce9e632e140b88f31181e2cf2679c8dd170a2a6454b85e70f8a35846798e4c9a03177c2908f3a983f307c6734f419a160e3c6408c890a9a312463082590bbe3cec58281f705823b4254dc9a5182e33c45508aa51aae04fc54d8b7b1c6e342c1c78c81182e33c463c8a99152e179c7a08b7b153a2a6433380071bfe380c6808b3d1ad22a3c77b8a2918fa0964685838f190232242a68c4918c23cec55f4c7d951e2a9472b4f419a1a021c6b04a9b9e722d1c53982b115f62d3c1588e371a160e3c6408c791b1a2a845528d57152e2a6c5328c011312328477e8bb316ba1fd47a04c8f95422a946ab8e3f197a2fc41198f6112b23caa59eca9d153218246b44f43969e29ca645caa51542322a71bce371e862cf4685838f19e236346508aa1154a323c79c8b8915322a5c5ae812918fa31ec0438d0c9e873cf460b8f4317f131ee54b8a9b099a2fdc63d82ef1abd38de5508aa51d72323c79c8d0b071e320447b8c890a9a312471b8d3315422a946478f391c6e23dc59e8d0b071e2f2c1f38e43182e33c478a8d8c9a670f9c6998e43193a3c946f68d889a672a845528c8f1e7238dc47b8d3307ce390c60b8cf11b1a2e745e28aa1154a3ae46478f3917122cf4685838f152e2a6c6508be716ba281c0b54d3395422a9475c8c8f1e7238dc47b84c517122cf41e38d5710d2032c685838f1a662e741f38bb51c86305c6788d8d19422d7409489f315322a6c46c8d531d5a35624f9c9f314e6273c73f8b5317be2f940708ba712113c566508b5d18fb2e2454c8a97153604a46b084cd140f2fdc63d82ef1abd323e5508aa51aae2bc45394e3783a23ae452c8819170a23dc59e83c715422a946ab88691a160e3c54c8a971c9a33b43338d611a822f14026812917aa38dc6508d8d19e2305c62a82f7188a391465e841d0526242259eceb915422a946ab827709de2cf47a48a72967b2cf475c8aa1154a323c79c8b8911ee2e745398d0b071e320442f84ef15422a946ab827708a232242a68c4918c2323c79c83c710d22a6454b8a6516ae2f2c53a8cbf14b2281c4c24b3d9d7229cc685838f190213bc5508aa51aae09dc644854d189229947a485d11679281e5038e4c965b2ba47518b2c940f33b45ea86671a81323e5508aa51aae2bc45394bc191ee339c66e8c63160a2f045198c8e9a0b2d144d88bfb130634126cccaa1154a3ce45038d98962730ac6c483b112f9322e41e890117ca2f7a677c2ef19dd27067b988cd18be31dc60d8be4938f32242a649e5953e2a945f44bef952217e45ed4e8d9d1a2fba655ccab17dd3ad67248eb49e6f392479b4d999b322fba78fce491e3d3abe7248eae9e733ce45f74ac7958e2fba792cf2517dd2fa67248be8932b26545f74bdf97be2fba4e1ce49138537c67248df09c1f39247074c5f9c92317a662ccc517dd37067248dc09d633ac45f74cfb99f62fba63bce4918ed)))) (q (q (q (ReplayFast.packedGroup 6 0x1f345354b559f06397c7318b45155e38c418884f31d612ab66e58bda995b23dc6564aaf9a0231dc5f949e992d625c47514dfb95fe34047598c89049e1ddc5388a5911ee08bc6178c391d4a2b1465c8cc7055e37ea50dcc2f14363492558c83511ee254c55889e915da273c7bb4ab19b6623dc5ea8c3d17163c4c51e8ef515ca2ac45578aad16aa2ee44d68be502c23bbc6338aff181e23dc7528f13106a1bf477085a7186a2f143198ec31912331c6408cb902ae04f41428c1519261f743918f1c9d8731647618a251dd5319e6668cbc96ab23dc5ea8b551e26058465e869d1d662e2c7778ccc93d323dc1a88f7696ab28a47c18bd50dfa20d447b89531a5e261c73181611dde3c4c5aa8ccd16053c4e6d98953114e2c6c7894b55953e3bbc6668c0f1f062e845ea897914623aec71f8cbd0bbe2d545f88ba713d22abc5568eff17722afc5f28ee1178a28947218c671902362421889b11cc52e2e7c1848117f528965128b8b1b3a29646ae4d9d970a20645af8b5b14622e2c3b68d9d1ab218247384d5d96be3d3a633cc0f1f063bfc75d8b5513d22ee45f28bd5174e25e465e8ee10b4e38fc5f882bd19ce319c0688bc51676280c55f8aad0bbe2d6c1d58eeb1c861a747598bfb0c6616dc6c48c59192632e4663872302ae0a146ae813d1e392d566598f7699fb2e2c4c78a9119f9349e5c986371a4d2a8e62f89b793ca2f926adcd011522356c6bc4f2d936e3cb2576cd8f15d93d8665c8b1f15fe320465c838f16ae28f44dc8ad0992f0d0c6d94c0f90d236ca57fc2771b65363e2048db29f0723346d94ac9827e36ca514c6831b65289e5138a291ab13dce5258e589b6736cc1c78c81191215346248f7315922fcc24e8a911f060aec6c78aff1c62303c64b8cfb1ec22a8c5aa89fb1a462ad46624aa39b660e3c6408c890a9a31246308e411b0e2a8c5548dbb1b660e3c6408c890a9a31247b98ccc9b7736ec7938f61181e3b2464b8ac917e638c46d9838f190232242a68c491ee6363c57f8f8311520aec5488e3f16762fc45e78cf118b231e45378d2315d62ad45af847d198a355c62e8a6d19ce288c4b08ba7185e3a7c4c88e6e979f3dcc7c04a6d94da26c474f4f61893a303c64b8cfb1d922f545648bf31c6236cc1c78c81027a17e47b085f9027a12746078c9719f63b245ea8ac917e638c46d9838f190232242a68c4918c239046c38cf118b231e45e78e3d0b6e131451d88f71a0a2f027b0cf3d182e339c62a8a6d1ec22c8c76f8c0f192e2b245f98e31098a2f3a76fcc79188a2d245a289b11dbe3992607cd0115922fcc7188db3071e3204644854d18923dcc6c78aff1f060aec5488c611c82361c5518aa9181e3b645648bf31c62363c6d9838f19023b8c5aa8a509db32f6c6bc8557076633346208aeb1b762cec60b8f2719e231e42628bcf1db2299c3348d9f1e1e22c46ab4d8f9b1e3dcc6d9838f190232242a68c4918c239046c38aa3155233346208dbb182e3c9c678894f1b660e3c6408c890a9a31247b98ccd1c7e2fc452e8c1e929f303c1f38c7896ab2d545648bf3179e06444a78c52981f3e0c15d8a9114de04f45ed4d8f9f060fd46d9838f190232242a68c4918c239046c38f7315462aa424e8bd5192e3b2467d8d8f168e33346208dbb1c7e2cec60b8d891e4e2fc45018cf113560f9c55f8d8d173a31e40fa8a6f161a303c51d89829dbf118476f8e9f19813b7e23081331ee62aa476f4f839f0636cc1c78c81191215346248f73199a2cea7c1cf8317fa342c5638db3071e3204644854d18923dcc6664ac79c7e2fc447b8db3071e32047b98ce70bc231e46788f809483280c50085df0a422902685c5f90d26342a7c1cf831ee604f45fe8db3071e3204644854d1892055c6858ce717e2333471f4d0b9b660e3c6408c890a9a31247b98a2314ba347c15e8d0a9f073dcc09e8a6f11ee36cc1c78c81191215346248ac917e612747c18ccd188236245a489b11c6229b45638e9f198a3ad455c8a4d17f633ea7c1ca6f11ee30e452d8f691ee636cc1c78c811912153462482c115d53a7e4ad8aa315523a7c5638f8310fa13ac5508b1b19d636bc0478e0d1b712a865508def0b4e10c40158f631cc53e0e5638b4912b62c8c7b98aa91f06398c7328431165e3a6c4538dad1b623a2c4cf4aa1826603d46dcc02b13fe398a74dc95b16463dcc5518aa91d3e37bc6d48e9b1b712f3e24e8bcf19f532ae6558f769a1710cc6668ed695cf2b9c6a74f7b93623dea680cb9d1a0238fc5f88f611a160e3c5508aa51aae3d0c5ad8b5d16062a746738eb91bda255471b8a62953b34047a18b5b03ea3b5a71bcaa1154a39146ab4f4395422a947a18f391a0238fc5f88e371a160e3c6ab8a9d0bce04a466f8eb919422a5c5508aa51e863ce46a58c171712340471f8bf115ee280c5c582bd157e390c5af8a5903a23d346768ed8952f3b5c581895503ea339a54ecd4b15422a947a18f391712340471f8bf115ee280c54e8a971532001c6388d5908ea3b5c5c582bd16ee2d7c55f8eea95332a845528f431e722e2454c8a971ac2021c6864d4b95422a947a18f391712340471f8bf115ee38dc685838f19022a6454b8cf118f2179c0ab83631ac2199c0038cb518e2352c685838f190232246808cf11bda31646c68b5b16ba3b5c650897b191e3ae26a5cd591432) (ReplayFast.packedGroup 6 0x32b24d6ce3f17e2307a583c9b1135a2c1a51ccc451c7e2fc46738a3908462fec567802115452afe71f8bf11b8e339c5868b3b14062afc37e8e431b1226c45aa898714f528de71f8bf11b8e339c4d48b3b11ee3b5c5ad8b0d191215345018ba7173a178455f8cad1c8636247bd87cd18562d5430485e71ab128e662c8c1f1dd53d1e5518e309b8f0af476b4b079b12390a622cb47168a31127b0cee715fe2e5c7108b7f14b62a447b08b7f14b60aec61c8b9d1c993d867ac8d790cd22a1c7254ee79eee3b9c6368f611762345447b89ef1c82361c5cb8a5b138a2c1c5628a91170624cc6e388f714b6297c15d8aad1dfa2dcc2928e09144634e26d0c5c11e093d867b08b831d662bc47bb4f61972e296c7bb89c51c422b144998a911ec22f146d08d791eb22a0c2668b6c9b431fac6188aad17ba2e445b685071b413d864e28ac5126638846f68ee7193a31242a68c89172e296c5488dc7138a2b14710865b172e30c45568b95172232e47b08da1163e3d1c5724dc79af22f6c7ac88b109da371c6554c478eea133469f8d410e0a311a585ccef16153b9e1f38f770ba2113c7508d131a2a27147108b97158a264c7428933167227947734d399a7228e451b8e469a732c145198a311c8d3a165a989929c27276c68a4d19963e3462664c54d1892318268cc3eb1a3124ce1eb8e209b671a743808caa969325c468a8eaf1dc92b265648eff11ee254c789883516b232f462a8c171eee273c1a88e2115da0f5c68a8f371692345479b8e2107ae2a4452d8b831b662e0c52d8d151e6e23dc49a8933140628047ac82bb155a30145b98e5919fa292c6644db389da147c5ed8d79116232ca5a4cb89169231647778db3057630e470982c111ed36ce6d982c119392d2641a89a916923abc2408b251cc6143c6974cb39b8e32ca7acc3d715222f6c6bc855711623c3c5554aad97060f5c3f58c3117ba3b9c2838d4095933bfc41a88f71d660b0477f895313522d645648aad17aa10a43b3883d12023d645518c89147a26f44dc89df1d0a331c69c8f2319712ab647b89531dfe2d647598b8b1eb22ab447b89531dfe2d644d48ac9197a3acc1608b8b18ae3bbc64e8f591742388457f8a591ede30e415d83f519da0b1c334881916be0abc5488db3027a309c6928c5d1c392ab62f08cc69e472e04548813d050a3c8c52c8aad14361faa791ccbd193a29047774d39963e2d4469c4e858bc223da6d9ca0b0bc2331a62bc8f71716254c5ac8f59172e315c5c085e1198d315e47b8a41027a17846634b818d6e38825cbc9db02c201fc7468d149e0b0d444c44a8d94b60c5c5468f690cd233b461c8f0500160aec72c8d79157a2e5c5554ba193522b244a98b5917422e0465e8eef18c23a8c5c28c1f19392b264a98c8d0d2e34ba7acc8f71eb22e0462c8b8505823baa7acc54d189231847208d8711ee33d465e8ea318aa305c62c8a5b1eb23dbc64e8ac91eed3dbe40c8f6f15ff093c7104f5994b623dc49a8933140628043348ced00163c1472c85df14963d646644f0582c201fc5554b598dfa3c2a796cb4918b23cb2689c8f700b2344c5ac4c0f9d66340401089e49383073c3be8aa296133bbc7788b089ef73e0c7bd4d059f063412680cd0113813b866078ee0930b303c4c24bfb9f062fea6c6cd8d15fe3c124c1cf831305325e64b8c569ed728a47b54f8794523e1a4f8cc9713e13bc67c18ef094eb2bfc53a4c379f0630da60dcf8318353b967c18ee49c8b39146d94ac995923a12592cb251b653cde6808f369e8b3d146d94f4995fe3d22752caff1d4926264c48db2980330046d94a6594ca36ca578caf11b6524ee564893a9e8f2bfc7a34f1f9a023c7a4c9c9931b65276e68089da9ea73e0c7a94e9d9f063a72795cf2b1b6537ae6078dea9f0b34047c24f7d9f063df27b6ca291ed92c065148b009eff3e0c7bf4eaf9a023aba724cf831c923c8a774caff1dd131e67c18c0c928f3e0c4a34efb9df636ca785ca291e1530f661e8db29e533ca46d9498b931636ca671cce31b652fa66808be89cff39fc6d94ecf9d9e36ca6d5cdab1b6532866508d8c959f3e0c5674da19a023682555cd011555367e6808d9e97d734045f54dd79a02375a711cd011c4529f66808a7c996332c46c64cad98f232b262fcd0118bd36f66de8db29b8b37146d94db79b6e36ca63bcd0118ed26d656489b49a332bfc68c49f5981e27d26bfcaff1afd2bee5648afa9ccf3e0c7334e659f063992731cf831cc5359664b8d649cc33e0c7304e5f9f06397a6c7cd8f0909351e64b8d4695a32bfc5684c67981e13fa79ecc0f06cd34e657f8d389a3b2bfc68e4cf1981e18f2697ca291a5d343e6808e491a1e1dc2530c9e914c138867108f76969b34046d98bd3138227940108b4c99b336346508cd9071e141477f4e1d931e387250dcc03199611f450d4f5595fe2cc45978ad0988b31647754a7b945229ea6c6cd8d195b32b462285df195a31142908f54995b32b46788f3d18ce339c6278b691f0624fc6128cf1195a3cf47698af5174e30d44be8c4318ce339c4d48c4f14d6397c5a08eeb02e22d7c52c8cfd0cd231aa5b4cb03182e3152633c1f518cd30fe0098c0316be2a446e58b69187d290652d8a9117b6290415d4c3599e23e02633c2bd1ea92a8e6808aa317e52ee66f886351a852f8e7c18be294d7)) (q (ReplayFast.packedGroup 6 0x327279bcded147a345479b8eb31dfe308c5518b97129627bc6f68d151e6e3acc77f8c2313ca252c6808ccd1892153477a8a95171a388473a8cc7170229645af813d1da927be61b8ba718f1252e62a8ded172e345479b8eb3147a3bfc6118aa312963bd454a8b8d1cea305c7778c59199a331c5c0813d12d232745af8a591c423b5646e8f170cd230e41fa82bb1a462a1470e8d2492d339046c38b47134a3ddc60082b111ee25a457d8ed49297318464f8c1b1ddd39d673a83c71dfd2e6e5cd894a9ceb39d44f78ee71dde31242a68c8912d628f477c8a3515463bfc68e896b158a28d477a8b91126625d454889dd099a16ac6534d1d9972217c27784511eaa34744fa8c67130a258c11989ff01c239845df8999132e132c6c7895112ed28d677c8eff1dd63dda77cc96b1a2a39d44f78ee71dde3abc77f4ac59d662bc47bb49759a2a3cdc7598af11eed25ae4b5895b098a2bb44e78f7692d725ac4b88e3b12ea25cc4f78f271762113c63649ef93de2b147108a591b663be44f78ac514b22e1c7108c39173a2a0277cc2bb1df23d643344ef994b2210477c8a87146927be4e28f769ceb39d46308bb1147a336c6f68e7518c239046c388f713de25a47938b611c9225bc5c38e7518c239046c388f713de25a47938bb11522345452c8f371e162e442928cab1a7217e46194b61889e3272724ceff18aa39245e28b610322318473a8bb11a2a23dc4b78f61078e257462a896f1cea31845e2804d078e39245c38bb11a2a3d845db8ba71bd636246ad8eaf178e26124aeccbf12ba229c795823312fe2b42795cc551e5633c465c8eaf1b112b466c48ad1197137ae6408cb9192611446f54e49825225ba73acded12de0f9c64e8a591c4236cc73a866918720aec7ac4e759bda25bc1f38c9d14b22bfc5c48b9d1c9925be7598af11eed25a64b4896f15d1356e6448cad0a9a356c7108a95172236cc6538e751ce619a426683d7189231847208d871a8239245458e05151e27bc6348ed107ce2b745ce8e4e9da33b4450e8c611c96295c2928d38943b113c56e4d5b9bda356c644854d18923ddc7108cab143a0f9c64e865b07ae141c6308db3116229644d18e4914c2364c5a98ef4934733b461c8667057635046bc8b39134639fa6adcded191215346248f771c4232ac50e83e7193a0f5c4e488b114b2364c724866918720aec6ad4d9398aa32242a68c4918c23d846c48a611dea3bec77f4a1d98aa32242a68c491ec236246308bb11dea2d4c77d8efe9dab27bc7934e499bda23dc1f38c9d0eee2e747274ad196ae2b42540ce4d150239426cdca011406366a6e2c9c71c813a0e6c38e831c8237141c78eff12d634547578233114e392464f4dc59b0e39046308c490a9a3204644499d9cca398c5988b2f01f22a8c0578dab133a3712741cd871d063bbc4bc85211da93a0e6308e409c2732041c78e1318463a946e38ef519722f2c74149c7938e3182788cc6919cd287e50f8a1d1e21289e5138d931b3628645ad8d5893b3207430889d89d7723747b38cd199a2321a785c9331a7e199c2668c311eb2388266bc83d154527664ec8e4c98ab31546f649c7938e31226f6cded19ad34660078d1899af335c7858c81071e3aec51e8eff1dae2ac46638b3b1c7e2fc46738f13159232f47678c591f012ac67858c81071e38fc5f88ab119ce3ddc640838f138a2b1475d8d1515222cec47b84c51e6e36844998a5d17122e5409485f91dd9368665c8b571b4229d415e8b0295632cec2f088f69daf3c2c71f8bf11dae339c59d8c81071e38841578f771d7628f447b815715622abc2b88b890bce3bfc7898b0316b6321c1fa82cd18e237345fb8d59148a23646498a2d184232e441c8f48956332041c78b3b11ee3aec77f8ac918463a945588b0c9dd7273c5a985e31b893b5e15e81f51dad335e0fa8cd6961b3bd46578cb89e273bfc78988f6945f2b246734dc7969e3c12785cebb1e1628f41c78dc716be32242a68e3f17e22cec47b88191c6228bc5868ed7057a339c77586fd188236244d88f7b14f617847b68c2b173e32b4658860902e2042c6ca8a5919f93bae59d88f712b63c4c41a8b5919793c2e7858eea9d9f1bf44d88ecf14f62a8c4c383111cc53c2e6e38a2f1dae2c3459d88f712b632242a68e3f17e23c2c51782bd1dad3c2e67386fd106a3c2c6208d891d9e2d6c4ac8aa3178a0c447704bf588ce295c1178b5f17ea28545098e510cd20d0461c898f07ea374c54986111a362faa5fac46714ae08bc68f8bf5036e3aa43bb8a7c945f2cec47b8a2f16062c6c5d38f289dd7371c7758b07195a3b5c59d8a59170a2d7c67e866918fe3b1a583ce3f17e22c1c6738b3b0bc223da583c2bd1dad3bae0fa8e3f17e2339c59d88f7145e2c0c5c28cf492b32cec40c8b851ef630ac30481711ab21db46768a591ca1371e6e381f5191238fc5f88ce712b2316460f8eea92b32cec47b8dc7145e2c0c58d8959160e0ec46468dab038a34ba6e3ce3f17e2371c64489ad161a38fc5f88dc719ce2c1c575811314f62cec47b85e1195a25145fd8953174a322475d8f7d1ed62cc459b8b2f188a2ef40e28a371b1a1db465a8a0e935b316460f8eea95d7371c644854d189226b45754bfb9c7e2fc46e38ce7167623dc5fd8e3f17e22c346e38ce7160e32241b18abf1c6228e45574bfb8bc2) (ReplayFast.packedGroup 6 0x289c5108a95187a2a4c46e8b851bae05dc4ec4c3d8cd23d9c0bb87c51d8e38cc5f48c3d18ed2a366408ded1912153454649dd972a27725b6cd3f16da2e445c98aab0a0e388a70ec6111c392d3e12c8c81169e32242a6852118d2307a546cc491999273638c80631acd26be4d789cd1b6d374e63b8f00969f2d3c78f8f731ba627145ce8b7f14aa33b45408e229ee7002c6cb8b7f14aa3dca6e9cb7f14aa297c6e98aaf151a314a6e9cb5f1522074450686691872263c6e982bb1d012d3e6408ded191215346248c9c9ceb2dfc5464935990224d268bcd17190332044dec38f1bda26f473a8b4f198e1534624896919392d3e4de8b4f18da2c647028ded163226f45a78c9d189215346448e21137e2e0409e8a911b6623dc1578d15059a02e463a8bdb1afa361452d88b11dde32ac5a88bd7173232e268acb9d190d38165308e051a2a0aec7598c5e963337b458c89bd169e31b464e89bf1702305c7798d1518be3acc15d87eb18ea31c45fe8ccb1b0a390452e825905d62c246438a1f16f6289a720cded169e26f46c28b1918da3bcc68a8c5f1d6630c46cb8c9d189215346448e411b0e25b47bb8e211702305c69c8d051dde296c5d38b011dfe2b0470980bb1df93ace6f68b4f1c422e0409e8a91182e36cc75989bd17b635f452d88b1186e2f9258ccded137a2d3c6368c9d170204f45488c171b663acc4bd8d85163237b45a789bd1b0a3274624854d191238844df8b81027a2a446d988f7055e2e7464380b918ea2f6c6be8a5b11623bbc6558b51195e32e258cca61163232fc68a82bb169a2f6c52d8eee969f3ddc7108b81027a2a4460b8db31d662d1c1588969189215346448a6518022d3c65c8bdb1afa26844588afb1956344c5cc89898b5639ca5a7c7eb1996305c7598f7705622d3c4df8b81027a26245d98b9d1a9d25a66f68c61182e3acc4b48ccc96a3305c7598b511372345451e8d01181e3d145724d059c82361c4b68c171d66298469c8d15181e34124dfcded137a26fc6c28c171d663ddc5a78bc5168e0ac46008d6514ca3bfc66b8a3d13fa1fd465c49bf9dfe3ddc60b8eb3169e2f144de8c3d137e31b45a382b1180227c47508b8e937f1fd46f689bd182e3acc4b48c9d189215346448c81187a2f144df8cb9147a11444908aa31eaa20f44748c9699af305c759890119ad384e6f689bd182e3acc4b48c9d189215346448c3d147a384c6118aa2992f325c2ed8c92982f315460b8e75192224cc62c8cc70bce3192499cf77126637b47108e7513d2331c2a68c49137a32745c18db314be2a4452d8a2f1eb20aec5568c0516e6396456d8cfd149632da517cded14b62a4473a89e9198e15346248ccd18c22e0c6d9865709da147c72c8bdb17de35e45178abd196527a62f38c64992339d46488c611892153466385e718c9324677f89331b6632444f48ca914ba36cc4998bef0fd62f7428f8eaf1a2a29247798cfd148a2dac5b98f0f1c4235042838f2499532e7465449e99dfe32447578d1513d22d2447b8ce712a620d44a28aed139e3dda648cc91174e37b44de8e651356269c6c24c919bda39d44de8b41193a31242a68cc70bce31925a4ceff14c2345451e8eaf169232445308d151d5e28f47208d8712da24cc11988a71e52262c5c48b33165e34e477d8e6714ba17e45518ef513fe340c5e28f3c992332fc648899d15463bac7bb499d9bda26f463c8d849693298468a8eaf147a269c5a48cbf0466267257fcccf1b352c267778c0f161126f662a8ded1dfe26f460b8e7515fe29645c68a5915fe36cc73a8c490a9a331c50582bb18723d9a5c6cccd171a382462a8a591cea3a747268a591b66282c69a82ba9c9b331c2a68c2b16f22e747264e0998b23d9c6634b8d94b22a446d98b5f0cd230e44c782bb1af22f6c0ad8dd31c422e344588aaa945f29844f48a2e95b7288c2fc8e0915b5285e7818657142d26f64de8a95153e38845bf8a551b662bfc7478e4b141a126c5438d79057630147018b19175e39624deccab1c422dfc52a8db315222bfc4588d79057630e45ce8a80937326e44de8b1f001e35fa77ecded1d6630f46d988f71d42345477a89e5152a34046bc82bb1dfa381458c89a5193a31b47778f3b04b2339c5d3883512ae26a428c8d2e9d433a845d88c6d134b26945a38183171531967108c651b662a4409e8c3319562e44544813d0cce13346188cb519de35ec5428d4895132db45448a831af6147c3f58cef1bcd259e1198ce295d3305c62a4935926a32242a6493592da3124630496d92da24d44b38ae89d073a0c71d4b119d062c4268bceab1a2d36ce6d98eb3172e2f544f18eef168a327c4d38ba71cc926fe6f689cf1c42277c4df89b91dfe2ec453089e91d4a256c60083511972363c644883519b215346738b9d017631246918c9c97170ac44da4c9f993e37b44f18c490a9a3bfc5ea8b971dde2e2c5e98f37176229844f48ce71eee38846008dfb1b09278e6f68ccd1bda3cdc63089e914c22ec44ef89e312e63bfc5ea8ac919ce2c8c64e8b9d1d1a2bfc5af8a5d1e6e29845c68a950bf2288c7148f4f142610cc6178d9719fa19a2746ce8d156a348e57f8a5d152217e45118d23187e0aec6058c39142630ba591cb23168e3ddc5a78945056224ec6b28d471cfe18cc4a1899b1cd636f474a8502984737b460d89691dde))) (q (q (ReplayFast.packedGroup 6 0x28040fa8d971b36374465a8e2502d6321c69f8a1916ea25325d5c8f707ce32b42f38b89175637b453289ed0c1232845ae894c94bb3c145e58a5d17de07d46188d969e0b0f9c6568a651e0a32845a98caf13293abe63b88f71e02270c73b8a791d5e3b947228da893a326344ad8bb91b8226d44e888d11b6d3d1e7a38a8c93830f9c4e08cad15c6314a7a3cf47170e31dc63c88f71b8a2e1c63b89ab19123c7c796895b0a9a2e2476383e7164a32b42f3815716da32dc6ac8b5d174e32846718c1d183d3b1e7a38c771e023abc53c4c79955e2e9c63c8eb109e638c265bcc890a9a11d465b4b6d87ce32b42f38b890eda05ac17f8e2513da2f2c5b649ed85fe38941f38cad0bce26ac5a08bab136a37b446889ed17c63b1a4bdc97b05822c126e0c9c31cee37027a3cc77191215345c38ba71ea531de78f8d88970f3c7c5c38c7719122ba462c8bd51a4a30a6644854d189231844a3c9a7174e39947318947165e03e465f8c291e523d1a63bcb8717aa3c7c644854d1402280c63b8c491b1230b452b822f199a3bc46158b7902e239443348c031ba2004c2198c0a985b3c7c6168d89191215346248cfb155e23dc5ea8ccd134e3bc46158b8502e2182455583411a122acc5f280f91c62398c7228481138e339a559cab3156e359a555ca591d2530b66c48bd5191215346248ccd1de230ac0b88c2d155619a2616ca591d252aae34e8701155531de644854d189232725c3ce81170e31dc0e88a57185a30e415d8bee98ef31dc6e58e8114ae2b3c61c82bb17dd2b3e6168e80936726cc62f8acf1cca073c4db4b879d022e1c63b8dcb191215346248f1f14963a046928c6116222c9c5bc8c54970f292c7408b871a4931a65888c890a9a339c6348c6319d12e1e5c38b1119123c7c5748c590a9a392c3e28cad1a7231246304e4b970e2c446448ae918b215346248c6118aa34e46568e4b15c2147c5054e4b94b2282c15d851f1872375c24d8e4a99bb2c44644854d12b6255c66e8f10964f2c446448ae918b2318469c8cad14b2282c15d8c391ecd34e669c82470a4a255c7b58f271ef733d465f4c5599122ba462c854d1a7230ac62a8f7b197d292e644854d14962c9c78f8c890a9a30bc47b89cd170e295c1178c07195a2bfc4e28d891522291c5068a811796388c5328f051d0a328459c8be9152a2622548cb87152221047194a9194ae283461c82bb17dd2bfe1178a57170e2bfc5068a81120a343a4e6cc890a9a312464e4c2f98ee312464e8e330eee093c1178a57185e30e415d8bee949731246664a4794062804644854d0cd20d046e88dd71a122e9c5238a4b12fa27346154aff9406280433481f51ba1301e52b8b87180e1f142198aff14192c9e644854d164e32242a68a911eae271478f8cc711ee36245ce8c890a9a3d5c78f8d89138a331c5c3847d0f8a2fac5958ef11856179c0b88cd11b3e393a5f5ccc7170e1f142f38cd11c652e766568b9d179621045328f051d0a328459c8e3317d22a542d58beb1cf12e7647b8351191215346248c61173a2e1c7af897b08ea24f46508a6516ae2cb42e08a74952331246664b2798ee312464e8e33049e31dc7198b85164e30e415d8a5915223a3c6bc88b11e7124f64ee812916ba24f40034b2b9d5e304c7634f5f991215346248c611b2e2c147af8ced12fa2cac6154f579e3e331c7ab8d271959367e61c8d9e9eaf3d5c420890517293d5e47b8c890a9a3d5c6c48f0113be25ec644854d189231847078819170e23dc5388b93178a2a4c5c9895b16162e6c5f48ca1163e0fac5968ba71b552f1633484cd1c9e34fc4ee8171178a32846238d1913c9383e4bd88f71c1e345c7228ca49eaf31a42f08ce69a4f2e1c69387c5170e2b8c2f38cd11ead349e6cb8d9b19da349c63f8a7c9eaf375c0b584cd1ead334623e8b27055e33427abc81908ea3d5a663cc890a9a312464e4f579712179c3e28f5695c72a4c5c98b890bce18dc5714f1f9e3e09646634b83914a2e0a571c59f15c5331e644854d0a4231a460f4d25991215346248ccc97071fb47934b4f87ce113c7934f1f9e3e2c44644854d189231845a78e81170634945e58a551622331c6568f6718720aec5054d2584b234e25c1cb11191215345c18c4918c22d3c7408a5516be297c6928b7f14aa285c5888c7716be297c6638cad11ba374c5328e33194205dc54087f50cd233b46678ebb13b228843b68a269a4b34e45118d25195a374c53289931d0a328459c8995152a16ac7a78e729be7288c5af860d08ce2a0433483411872300c70e8df29a4b288c5bf8a55142e31dc30684671ba629947198ca102ee2a0414283411872300c6f9cdf307ea004c6928e531a3d2e0e5a78e811e3e2c44644854d1706295450b8c6919022e0c52a8a17187932066568cc704b2339a6e2cc811b89271e64089c71db934e649a8d3898ab31546408b129f07320462a8f83174e09646068c4a9bdb3d946f64dc9990237226c4cc811b1231527a9cf531bd932864de8ca0982324d46084c899902322268bc9351a2e369a64ecc9d1bd932b66408cac9e4f345c49a8f26985730ac62a4ccd999a37b26d4cd17126a36a2663c9351a2e14942f08f269ca71f847294e81990237b4644854d189232725c8cbf31c612e5666d8c52987b1f145af8b8314be3d9c2f388dd0cd233b46678ebb0eda) (ReplayFast.packedGroup 5 0x276c4d58b87168e30047808e7718be260a4edcc8913b62ba412c8c5893b7276c6348cdb162207dc1608f2693b723dc66d8b8718020f9c6c48cad027a3c044ed8a410d6e1e146874cdb970e336c6d4842918be2e426d4cda919b630a46924da99b52270c5c38cdb1cca2f5462f8c131c65399666d8c890a9a39946248ccc9827304c5788cac9b5332242a68c491939270e4e18cda98bf00840ba8c5e9387270c6924e65934e2e1c5a28ba71cc9270e5c389a7168a270c5c38c1b0042317c78049c3930639de5c38e7713863c045a68da899b7349466d8e811b122e1c52f8a5516fe2bc46568f1719ba18345118bf5136e2a046f98f030cd126de4ed8e3299bb3c5c5bf8b87162232242a68cdd136e371c63489a9106a2d646248c61197e33d465185191e4d328e5148ca29b8f2bc46568a5514be2d7c47b8dc71d4a2f2c6508f69050a19a44c78dd717c233926ebc9c51bad3c5e52a8b8715e232b478b8c390576282a4dbc9db1721317e4db8c5e99b734946448cdb1b1232242a68c49193a39d45bf8a55191215346248c611ee633b474b8a551f093a5e6568e970bc223da74bc81915023a5c52f8e2314a6288c2908b0499b72ba47408c5919b6314c6ef89db17e5336e12c8b1118d2336c0128c890a9a31246308a5518d233745498a711c6220d45ac8f67197e19a434b8ce31735336e66d8cac97372e6c6504ddf9622377c6568cdb04b231a266dc5250bc23c9a6efc4f71bbd37ce0bb8df294e329c466d4e759cea314c4ed8bf29f0b2dfc7c28f72970f32245c38f1f1e8e2f542a68ba71ea53c7e78f8d889e8f34945888c890a9a31246308b871e3e3d1c5748c5913562d047968c551ba63c144e48aae9e0b2bec7828f269ba73cb46e94aaf955e2e1c7c18e311df63ac262acb8716223c7c62a8b7b12f53cb65888c890a9a31246308f1f1e8e2ba462c8b871e5a37c45c48b2512f537c65888c89170e3c7c5748c5913562d046f88b1119122e1c78f8f4715d231647968b4f191215346248c61176e26345dc89c1128d26365db89ab131a256c5a089b514f203e446889af13a12d3e5a78cac9be33c9c57d844f1e0237c431a8d43174e26ca592cb25170632242a68c4918c225044e489cb17960bac5db8a6108ce2f8c3e68cbf15ce32844b38b1d0d9a3ba2592cb4f19592b9e2f389dd050a2b9a4a0c9ab16822bec4da8f2712822c944688ba71cbd25ee5888c6912f607dc793497b98d225ec7bd4be393562d045d38e5e94f32f8c53c4f47991215346248ccd1e8e2e1c47b8eaf14ba3d1c5c388f71d5e0f9c656895b18ee26ac6448f1f1e5a2c942a68bab1796179c5c485531406)) (q (ReplayFast.packedGroup 3 0x32242a68c4918c22e9c7bf8ea3057a307a519cb87057a2e1c5198d8916be34946648b431d022e143e68971134e3bdc3338af514623a0c4ab84231efa044c7b58cad1cc63e1c5aa8b31165e2d1448c81c509ee2f544ee8d8c96bf32242a68b5f189232725afcb871b1232242a68c49199a2d7c52c8cfd0cd23a4c0b88c2b174e25f2664c9791912332465f4e839466362457a8a31048e255c7b58e831a7232246644a3194623724608854d1e32361a6c4cd890bbe2e1a4bcc979170d28c65188b86946728cc5c3cd25170e336c4ed89ab168e2c446008f2715f60ac460d8e77130600846e04e779cee276a600cd2519b6) (ReplayFast.packedGroup 0 0x32242a68c49199a25e45c38a331b12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040100002000040040060200000000000440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040100002000040040060200000000000440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  exact peel_all [9,34,58,66,77,102,106,153,161,162,174,186,205,224,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b76,b80,b81,b87,b93,b102,b112,b117,b120]) rfl
