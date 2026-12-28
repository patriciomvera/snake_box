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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 55958169)) (.fork (leaf 106113677861009) (leaf 679))) (.fork (.fork (leaf 99509627953203) (leaf 69827109511255)) (.fork (leaf 80823433846787) (leaf 58219437)))) (.fork (.fork (.fork (leaf 56318661) (leaf 4407803)) (.fork (leaf 52212482138) (leaf 4407723))) (.fork (.fork (leaf 138003407790235) (leaf 792339658304644129070137147424)) (.fork (leaf 4440531) (leaf 137997098901595))))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 136901614280857)) (.fork (leaf 56187573) (leaf 137997233135739))) (.fork (.fork (leaf 140204578889951) (leaf 931005867666333557036501631032)) (.fork (leaf 141304358985975) (leaf 12644987756547)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 55024167)) (.fork (leaf 58384761) (leaf 67626072694811))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 66528440148023)) (.fork (leaf 133605897429091) (leaf 473711993635))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 250)) (.fork (leaf 58384725) (leaf 4555249))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 58384695)) (.fork (leaf 615) (leaf 4325653)))) (.fork (.fork (.fork (leaf 4473219) (leaf 54335955)) (.fork (leaf 132506789388457) (leaf 443375084243))) (.fork (.fork (leaf 53565813) (leaf 141304224751857)) (.fork (leaf 58006419) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 106114751766697)) (.fork (leaf 57613155) (leaf 85214097530899))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1193447346517305449837751713954)) (.fork (leaf 4497955) (leaf 57629541)))) (.fork (.fork (.fork (leaf 4506029) (leaf 467805692693)) (.fork (leaf 4391247) (leaf 43435608825863))) (.fork (.fork (leaf 469013799703) (leaf 4243797)) (leaf 110512261111943)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 52231030431771)) (.fork (leaf 99515801968661) (leaf 118210990497927))) (.fork (.fork (leaf 132505178579145) (leaf 56711925)) (.fork (leaf 80814775779332) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 435857973953)) (.fork (leaf 132505178595533) (leaf 109411541508227))) (.fork (.fork (leaf 44964896879) (leaf 55417431)) (.fork (leaf 35736342749201) (leaf 110512261243017))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 455590388467)) (.fork (leaf 66527500738601) (leaf 141303956250849))) (.fork (.fork (leaf 123708011454609) (leaf 112711552966797)) (.fork (leaf 827006209981051255601953816590) (leaf 58039191)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4538835)) (.fork (leaf 138003407855771) (leaf 4227369))) (.fork (.fork (leaf 4243837) (leaf 1134023806189564056888371396682)) (.fork (leaf 4522491) (leaf 4407779))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 599)) (.fork (leaf 1079557465668652625655670014100) (leaf 56695539))) (.fork (.fork (leaf 62125695672337) (leaf 1228113899115955196763739390064)) (.fork (leaf 68726792233005) (leaf 138005018534011)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 440690401997)) (.fork (leaf 101716972740661) (leaf 55630449))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 66527500509225)) (.fork (leaf 4530727) (leaf 7129))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 46440415236)) (.fork (leaf 4522431) (leaf 39058595863))) (.fork (.fork (leaf 49796268086) (leaf 470624609051)) (.fork (leaf 4210987) (leaf 4571583)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 66528440164439)) (.fork (leaf 635) (leaf 469148033815))) (.fork (.fork (leaf 58203051) (leaf 4407687)) (leaf 445254361817)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 53942691)) (.fork (leaf 4530727) (leaf 136905775440055))) (.fork (.fork (leaf 4227393) (leaf 68725987057741)) (.fork (leaf 86322065793051) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 4588029) (leaf 55433817)) (.fork (leaf 68727597867061) (leaf 4588003))) (.fork (.fork (leaf 4456959) (leaf 58384657)) (.fork (leaf 134702322458677) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 473980461859)) (.fork (leaf 58022805) (leaf 135805324288227))) (.fork (.fork (leaf 94018647187587) (leaf 55990941)) (.fork (leaf 645) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 58384727)) (.fork (leaf 4243835) (leaf 4211019))) (.fork (.fork (leaf 4276601) (leaf 51132995575837)) (.fork (leaf 4276521) (leaf 109410601984131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4596271)) (.fork (leaf 4522451) (leaf 123709622395033))) (.fork (.fork (leaf 67627952005219) (leaf 42414448713)) (.fork (leaf 35736342732817) (leaf 4325715)))) (.fork (.fork (.fork (leaf 56728311) (leaf 136904835915977)) (.fork (leaf 53959077) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 67626206978075) (leaf 125906229502117)) (.fork (leaf 43432789811215) (leaf 4260113))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 87421577486363)) (.fork (leaf 4432411) (leaf 101717107974297))) (.fork (.fork (leaf 139105067229307) (leaf 4456873)) (.fork (leaf 464718308107) (leaf 140203907735783)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 698225385127853240133640929290)) (.fork (leaf 4424149) (leaf 625))) (.fork (.fork (leaf 124802288099427) (leaf 50467438656)) (leaf 469282267927)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 42336097181701)) (.fork (leaf 137997233119323) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 51809779796) (leaf 133606032564323)) (.fork (leaf 4227373) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4489677) (leaf 35737416605713)) (.fork (leaf 140204578824383) (leaf 56154801))) (.fork (.fork (leaf 4440533) (leaf 767577834835439091427274178582)) (.fork (leaf 69823350956063) (leaf 4276569))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4456945)) (.fork (leaf 641) (leaf 123709085573325))) (.fork (.fork (leaf 55530505183301) (leaf 134702322065461)) (.fork (leaf 40134925950981) (leaf 53762445)))) (.fork (.fork (.fork (leaf 54139323) (leaf 5021748)) (.fork (leaf 136905372803273) (leaf 72019286745091))) (.fork (.fork (leaf 623) (leaf 132506252353681)) (.fork (leaf 87421443301511) (leaf 4555257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 85218258313243)) (.fork (leaf 141304358969569) (leaf 127008962797667))) (.fork (.fork (leaf 56367819) (leaf 56498907)) (.fork (leaf 4407759) (leaf 5021876)))) (.fork (.fork (.fork (leaf 4440491) (leaf 68725718491165)) (.fork (leaf 55073325) (leaf 4489713))) (.fork (.fork (leaf 56548065) (leaf 55810695)) (.fork (leaf 955748349207967563039883952259) (leaf 106115288703129))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 54680061)) (.fork (leaf 58384693) (leaf 451026428647))) (.fork (.fork (leaf 55220799) (leaf 817101480593356630685620125706)) (.fork (leaf 58384717) (leaf 125909316690019)))) (.fork (.fork (.fork (leaf 4506097) (leaf 55777923)) (.fork (leaf 68727329169461) (leaf 461630923525))) (.fork (.fork (leaf 457201197817) (leaf 141304358969585)) (leaf 66526426882133)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 17 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(endC h 25 true (by decide)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 653)) (.fork (leaf 68725718556701) (leaf 54155709))) (.fork (.fork (leaf 69826438094895) (leaf 106113677893785)) (.fork (leaf 1129071441495703231432567619656) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 689) (leaf 4268551)) (.fork (leaf 437334549187) (leaf 124807791796355))) (.fork (.fork (leaf 112706183635021) (leaf 132506252353743)) (.fork (leaf 98416693764227) (leaf 4571559))))) (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 69823350956087)) (.fork (leaf 443643552467) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 128108608430249) (leaf 37933755179011)) (.fork (leaf 136905372803303) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 4309257) (leaf 4276563)) (.fork (leaf 4555177) (leaf 107212249784323))) (.fork (.fork (leaf 54663675) (leaf 123708011454621)) (.fork (leaf 4260161) (leaf 4227381))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 841863303177095435342177665044)) (.fork (leaf 4276565) (leaf 13745036271621))) (.fork (.fork (leaf 435992208065) (leaf 128108608643239)) (.fork (leaf 139103053652125) (leaf 55040553)))) (.fork (.fork (.fork (leaf 4538825) (leaf 141304358985919)) (.fork (leaf 655) (leaf 57990033))) (.fork (.fork (leaf 88521357598865) (leaf 5014111)) (.fork (leaf 4587989) (leaf 87421711769627))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1129071441495734758279361364040)) (.fork (leaf 132503030833297) (leaf 132506789388489))) (.fork (.fork (leaf 122) (leaf 139105066262651)) (.fork (leaf 4587977) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4538837) (leaf 141304358969537)) (.fork (leaf 473846227747) (leaf 454113813233))) (.fork (.fork (leaf 4210971) (leaf 70926889607277)) (leaf 67627683438675)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 56892171)) (.fork (leaf 127008828317795) (leaf 455858856691))) (.fork (.fork (leaf 97318390046765) (leaf 47245819920)) (.fork (leaf 54532587) (leaf 123708011454617)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 57269049)) (.fork (leaf 58399683) (leaf 57072417))) (.fork (.fork (leaf 44535523156041) (leaf 69825364353055)) (.fork (leaf 56171187) (leaf 66528305913909))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1084509830362490931463398277174)) (.fork (leaf 4473319) (leaf 2698708711537573147103288501221146424141955106))) (.fork (.fork (leaf 4538779) (leaf 57826173)) (.fork (leaf 123705863938193) (leaf 4555239)))) (.fork (.fork (.fork (leaf 673) (leaf 117110136316053)) (.fork (leaf 1163737994057491022556762914902) (leaf 4325753))) (.fork (.fork (leaf 453979579121) (leaf 133606166782051)) (.fork (leaf 51944013910) (leaf 140204577906811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 112707257376845)) (.fork (leaf 53008689) (leaf 4211043))) (.fork (.fork (leaf 16079800114231795843) (leaf 80823165411331)) (.fork (leaf 5014110) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 123705863905425)) (.fork (leaf 56908557) (leaf 66524279136309))) (.fork (.fork (leaf 130307497500845) (leaf 132506789404873)) (.fork (leaf 40134925950983) (leaf 85218258296859))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4522465)) (.fork (leaf 448207512287) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4506083) (leaf 136904298930389)) (.fork (leaf 48934106603603) (leaf 47380054034)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4235779)) (.fork (leaf 123710025162959) (leaf 4292891))) (.fork (.fork (leaf 4391295) (leaf 112706183602245)) (leaf 127005875314855)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 653673446877058986333161201670)) (.fork (leaf 4440475) (leaf 4465183))) (.fork (.fork (leaf 54696447) (leaf 4440451)) (.fork (leaf 4309265) (leaf 649)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 41877512257)) (.fork (leaf 76425118900227) (leaf 40266702889))) (.fork (.fork (leaf 18143082831881) (leaf 1119166712108022117865006071876)) (.fork (leaf 965653078595662189055595044870) (leaf 118207768879239))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 4473301)) (.fork (leaf 4489725) (leaf 53385567))) (.fork (.fork (leaf 25841275035655) (leaf 44025258081)) (.fork (leaf 29140078370853) (leaf 46173003905)))) (.fork (.fork (.fork (leaf 4506095) (leaf 4571563)) (.fork (leaf 593) (leaf 46574649350))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 99513654517813)) (.fork (leaf 58384685) (leaf 49259331630))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4571537)) (.fork (leaf 50601672770) (leaf 4342045))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 53401953)) (.fork (leaf 39033266823171) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 4399639) (leaf 43488321625)) (.fork (leaf 99517816021045) (leaf 127007486189767))) (.fork (.fork (leaf 123709622493337) (leaf 141304358985967)) (.fork (leaf 639) (leaf 54499815))))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 14844816416771)) (.fork (leaf 120406926319643) (leaf 441898509007))) (.fork (.fork (leaf 4571585) (leaf 64328208916533)) (.fork (leaf 4391267) (leaf 464584073995)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 681)) (.fork (leaf 131407143526567) (leaf 53221707))) (.fork (.fork (leaf 444985893593) (leaf 452637237995)) (leaf 461765157637)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4456953)) (.fork (leaf 1247920940039705221736103870584) (leaf 66524816023605))) (.fork (.fork (leaf 42334217805837) (leaf 132505178579089)) (.fork (leaf 55401045) (leaf 4522395)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 123709622067353)) (.fork (leaf 85214097530891) (leaf 45099130993))) (.fork (.fork (leaf 55614063) (leaf 4334095)) (.fork (leaf 443509318355) (leaf 99517815234611))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 470758843163)) (.fork (leaf 4588017) (leaf 478275953455))) (.fork (.fork (leaf 450892194535) (leaf 4243813)) (.fork (leaf 569) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53002939)) (.fork (leaf 665) (leaf 4292989))) (.fork (.fork (leaf 92918464454791) (leaf 226)) (leaf 629)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 56138415)) (.fork (leaf 4407767) (leaf 4309289))) (.fork (.fork (leaf 100616656707719) (leaf 133)) (.fork (leaf 58186665) (leaf 35736342732825)))) (.fork (.fork (.fork (leaf 4407763) (leaf 4538755)) (.fork (leaf 4497955) (leaf 22541666164743))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 440556167885)) (.fork (leaf 120407194820635) (leaf 33538661785629))))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 58384669)) (.fork (leaf 1158785629363652716749034520660) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 40132468775) (leaf 4342033)) (.fork (leaf 4489643) (leaf 737863646672391243276268879882)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 66524279119913)) (.fork (leaf 4243763) (leaf 2163392811492445440261135065858036871672676356))) (.fork (.fork (leaf 55528894341157) (leaf 85218258280459)) (leaf 85214231765019)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 101717107974313)) (.fork (leaf 57662313) (leaf 34638307647519))) (.fork (.fork (leaf 4292893) (leaf 138005152948451)) (.fork (leaf 51129237069845) (leaf 140204578889967)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 4309293)) (.fork (leaf 110511187435657) (leaf 139105067032699))) (.fork (.fork (leaf 109411004637315) (leaf 4456929)) (.fork (leaf 124808194449539) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 671)) (.fork (leaf 45636067449) (leaf 72019286777859))) (.fork (.fork (leaf 70927023808577) (leaf 478410187567)) (.fork (leaf 54494462076) (leaf 141304358904033)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4309291)) (.fork (leaf 130) (leaf 119311307448473))) (.fork (.fork (leaf 4489697) (leaf 139104933028021)) (.fork (leaf 46843117578) (leaf 585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1054795642494563965795006758954)) (.fork (leaf 44) (leaf 123708011454623))) (.fork (.fork (leaf 110511187370119) (leaf 1158778375661147563935220793428)) (.fork (leaf 767577834835439090877182820374) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 476799378221)) (.fork (leaf 136901614297269) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 4424177) (leaf 56335047)) (.fork (leaf 4440573) (leaf 132507057823917))))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4227357)) (.fork (leaf 22541129293829) (leaf 16084238292916330507))) (.fork (.fork (leaf 58384741) (leaf 451160662759)) (.fork (leaf 52229017165851) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 4424189) (leaf 8246941245443)) (.fork (leaf 141302345244833) (leaf 4555237))) (.fork (.fork (leaf 141304224751841) (leaf 4473299)) (leaf 436126442177)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4571547)) (.fork (leaf 48051224604) (leaf 66527500738633))) (.fork (.fork (leaf 58384681) (leaf 4276579)) (.fork (leaf 792339658304644129070137081888) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 4407735) (leaf 121510062301261)) (.fork (leaf 931005867408065628105368862776) (leaf 52642485))) (.fork (.fork (leaf 35738356211743) (leaf 24740957921293)) (.fork (leaf 57088803) (leaf 437468783299))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 25839664226311)) (.fork (leaf 53823291506) (leaf 4522393))) (.fork (.fork (leaf 4571523) (leaf 442032743119)) (.fork (leaf 138005018599603) (leaf 4268551)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 125907840344261)) (.fork (leaf 4432411) (leaf 123709085556937))) (.fork (.fork (leaf 51407077454) (leaf 683387635040034771392100712452)) (.fork (leaf 4358525) (leaf 95115071037483))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 123709890928845)) (.fork (leaf 139103322218653) (leaf 29139004497941))) (.fork (.fork (leaf 4325659) (leaf 757673105447744466510940487698)) (.fork (leaf 139100905971885) (leaf 97318389293101)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 136905641074869)) (.fork (leaf 1223161534422098876556561989742) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 54628696190)) (.fork (leaf 123705863954577) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 792339655980340863884071403552)) (.fork (leaf 4325697) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 55531042021381) (leaf 4276531)) (.fork (leaf 137997233119347) (leaf 4309347)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4522493)) (.fork (leaf 35737953558581) (leaf 141304224686305))) (.fork (.fork (leaf 4334095) (leaf 432904823479)) (leaf 931005867666333555936184696888)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 134705544077493)) (.fork (leaf 34636696870935) (leaf 4571565))) (.fork (.fork (leaf 4563499) (leaf 136903761928345)) (.fork (leaf 56531679) (leaf 4571575)))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 24740957888517)) (.fork (leaf 1228113899115946189564484649072) (leaf 85222151577731))) (.fork (.fork (leaf 136905372803241) (leaf 4243757)) (.fork (leaf 139103322218701) (leaf 135805726941411))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4440493)) (.fork (leaf 4235779) (leaf 92919001391241))) (.fork (.fork (leaf 53926305) (leaf 106115288703145)) (.fork (leaf 53778831) (leaf 4366867)))) (.fork (.fork (.fork (leaf 52828443) (leaf 172)) (.fork (leaf 55530505150469) (leaf 87421577420827))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 38521659407)) (.fork (leaf 114912724066449) (leaf 56924943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4555235)) (.fork (leaf 117111747322053) (leaf 4407683))) (.fork (.fork (leaf 57285435) (leaf 110512261177481)) (.fork (leaf 114912724033613) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 55827081)) (.fork (leaf 473577759523) (leaf 4522453))) (.fork (.fork (leaf 4325683) (leaf 476665144109)) (.fork (leaf 1084509830362490931464203714614) (leaf 1105924))))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 463241732871)) (.fork (leaf 4456905) (leaf 43891023967))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 58384765)) (.fork (leaf 46732801122309) (leaf 120406926254107)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 460288582399)) (.fork (leaf 52883652708) (leaf 92919001325703))) (.fork (.fork (leaf 70927023349823) (leaf 116008879808643)) (leaf 66527500640329)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 55056939)) (.fork (leaf 4243795) (leaf 42951385169))) (.fork (.fork (leaf 55450203) (leaf 4374825)) (.fork (leaf 940910596906454227163330347068) (leaf 4407755)))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 4243739)) (.fork (leaf 70927023611969) (leaf 44531361898505))) (.fork (.fork (leaf 53017886822) (leaf 53188935)) (.fork (leaf 87420906365063) (leaf 141303419248833))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 106113677910169)) (.fork (leaf 128106594902153) (leaf 127004935774343))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 91818415939715)) (.fork (leaf 68725718556749) (leaf 69827109511223)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 139103053717709)) (.fork (leaf 101716973658265) (leaf 4440571))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 1247918824308831417896466317432)) (.fork (leaf 454248047345) (leaf 4473257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 132506789159081)) (.fork (leaf 35737416622125) (leaf 54712833))) (.fork (.fork (leaf 54352341) (leaf 4227345)) (.fork (leaf 99517413531813) (leaf 53025075)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 38655893521)) (.fork (leaf 935920755438411884356153589818) (leaf 123705863954585))) (.fork (.fork (leaf 4374801) (leaf 43354087511)) (.fork (leaf 4325661) (leaf 657))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4301323)) (.fork (leaf 4588027) (leaf 4473337))) (.fork (.fork (leaf 134702591025205) (leaf 463107498759)) (.fork (leaf 98) (leaf 54843921)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 43085619283)) (.fork (leaf 1228113899115955198964373258352) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 647) (leaf 26941189365801)) (leaf 140204578889919)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 111610833232003)) (.fork (leaf 575) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 28039358603267) (leaf 40133315338245)) (.fork (leaf 132507057627309) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 4506085)) (.fork (leaf 121509793800269) (leaf 50064736314))) (.fork (.fork (leaf 57056031) (leaf 4260217)) (.fork (leaf 55253571) (leaf 58384705))))) (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 140204444672231)) (.fork (leaf 136905775308983) (leaf 4391293))) (.fork (.fork (leaf 43756789853) (leaf 136904835899593)) (.fork (leaf 457066963705) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 601) (leaf 1247920940039705221737177612408)) (.fork (leaf 140204713140347) (leaf 4243741))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4440499)) (.fork (leaf 448073278175) (leaf 138003542139035))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(endC h 31 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4325755)) (.fork (leaf 140204578660475) (leaf 132504104607917))) (.fork (.fork (leaf 114912723574861) (leaf 100615582834823)) (.fork (leaf 434515632827) (leaf 137996964618331)))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 15976151900248694787)) (.fork (leaf 112711552868493) (leaf 76424849481731))) (.fork (.fork (leaf 22541129293831) (leaf 54319569)) (.fork (leaf 127008023060679) (leaf 56515293))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 139104127393965)) (.fork (leaf 136904298930329) (leaf 55974555))) (.fork (.fork (leaf 4571561) (leaf 4522489)) (.fork (leaf 1015176725534081272640691126410) (leaf 4506057)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 26941189365777)) (.fork (leaf 1059748007188411278803332268172) (leaf 42334217674757))) (.fork (.fork (leaf 461496689413) (leaf 124808731320451)) (leaf 822024830477183337389646970892)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1109271653573455062324326301760)) (.fork (leaf 4292907) (leaf 43433863553039))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4358465)) (.fork (leaf 72019286728707) (leaf 577)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 141304224751809)) (.fork (leaf 11545476112387) (leaf 136904835670185))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 41743278143)) (.fork (leaf 45501833335) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53582199)) (.fork (leaf 25840603750407) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 48453926946) (leaf 39192829977)) (.fork (leaf 57645927) (leaf 643)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 452771472107)) (.fork (leaf 85214231748619) (leaf 1044876405701877051850725834790))) (.fork (.fork (leaf 42334217707533) (leaf 54893079)) (.fork (leaf 131407277777123) (leaf 841863304062557166928214392852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 67, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 70926889394241)) (.fork (leaf 57105189) (leaf 4292929))) (.fork (.fork (leaf 4456857) (leaf 4571545)) (.fork (leaf 54303183) (leaf 4440501)))) (.fork (.fork (.fork (leaf 154) (leaf 40134926016521)) (.fork (leaf 48856629288) (leaf 140202833862863))) (.fork (.fork (leaf 120407060602907) (leaf 4456855)) (.fork (leaf 136904298930377) (leaf 136904835899561))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4571535)) (.fork (leaf 137997098901619) (leaf 133605898084451))) (.fork (.fork (leaf 4538769) (leaf 1129071441200555326253214793800)) (.fork (leaf 1247920940039705215139034103928) (leaf 4374849)))) (.fork (.fork (.fork (leaf 53598585) (leaf 57731139051561)) (.fork (leaf 437603017411) (leaf 16084304263614980227))) (.fork (.fork (leaf 132506789404841) (leaf 467671458581)) (leaf 58383297)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4596271)) (.fork (leaf 464852542219) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4260137) (leaf 4473289)) (.fork (leaf 1104319288879598739917588643902) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 55794309) (leaf 110510650499207)) (.fork (leaf 18143888236565) (leaf 139103322218709))) (.fork (.fork (leaf 136901614280873) (leaf 4440549)) (.fork (leaf 52822711) (leaf 633))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 69827243728959)) (.fork (leaf 127007083520135) (leaf 67627683438643))) (.fork (.fork (leaf 139104664330421) (leaf 35738221977645)) (.fork (leaf 4506061) (leaf 443777786579)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 742796666782183246296282071052)) (.fork (leaf 4276533) (leaf 447939044063))) (.fork (.fork (leaf 4292909) (leaf 4505987)) (.fork (leaf 130304007577645) (leaf 55531042086981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 452368769771)) (.fork (leaf 99516339658901) (leaf 4424137))) (.fork (.fork (leaf 141304224686273) (leaf 66528306044981)) (.fork (leaf 35737416605737) (leaf 72018481422339)))) (.fork (.fork (.fork (leaf 54860307) (leaf 85221614641283)) (.fork (leaf 583) (leaf 53286355050))) (.fork (.fork (leaf 107211712913411) (leaf 122609976631495)) (.fork (leaf 140202833862815) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 125909315919971)) (.fork (leaf 464449839883) (leaf 57809787))) (.fork (.fork (leaf 4391269) (leaf 1228113899115955198964373520496)) (.fork (leaf 54876693) (leaf 29139004465157)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 475322802985)) (.fork (leaf 455456154355) (leaf 67627817787491))) (.fork (.fork (leaf 44535388905489) (leaf 134702322327605)) (leaf 2431034422976244434814670925645829369170640906)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049843277800734667185862017064) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 42145980485) (leaf 4506023)) (.fork (leaf 24740152582149) (leaf 56875785)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 56351433)) (.fork (leaf 16079734143533146123) (leaf 35738356146207))) (.fork (.fork (leaf 31339772813353) (leaf 57252663)) (.fork (leaf 136905775440087) (leaf 51129505521691))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 40133315338247)) (.fork (leaf 88521223381137) (leaf 7147429601283))) (.fork (.fork (leaf 4424185) (leaf 55530236715013)) (.fork (leaf 99509627953173) (leaf 123705863938201)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 88521357615255)) (.fork (leaf 35738356211759) (leaf 114912724066501))) (.fork (.fork (leaf 53205321) (leaf 4506027)) (leaf 4210999)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 26939175854089)) (.fork (leaf 57729796874249) (leaf 132506252353741))) (.fork (.fork (leaf 476933612333) (leaf 54483429)) (.fork (leaf 4301323) (leaf 112707257475149)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 48185458718)) (.fork (leaf 4424105) (leaf 97318390276241))) (.fork (.fork (leaf 7194383321030331514884) (leaf 29140078338053)) (.fork (leaf 45631544647683) (leaf 53975463))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 72018749874179)) (.fork (leaf 70927023825015) (leaf 26))) (.fork (.fork (leaf 4325685) (leaf 1104319288916514748262167855166)) (.fork (leaf 140204578857083) (leaf 132506252353737)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53746059)) (.fork (leaf 123709622493385) (leaf 445120127705))) (.fork (.fork (leaf 136905641205941) (leaf 460154348287)) (leaf 136905372803301)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21344a149a79286153c11149a589fa250a4d1c61d1285268607a8942933f1ad44a1499d833e250a4cdc2f3128526664a085591285265e4a082b11285265633989429327250c2e68940932325041af8942931f250c3ce8940931b250c0fe82229317250c2df8222906720cc4a14989928608444a0498786d6250a4c2c0ab1285260e3b78942930318cc4a1497f8eae13ec059496d8c2a08b249ac93512621ec401784490492094c0f8813f0a8624e24b4c2a9111a222c44389690b7a1dd422b87e712ba14b44b683c292f7256c4af84090cda1d6404b84570f2624fa4bec6af0a2210544ba88ef11da23a422e835712fa24c43d8893511de23b40f8813f12e6150c140893906d2094c15a84490726080c07d897a92fb092401782e50406094c07d885512a70bac4a9819a92f70fa40cd49758d2a23b44ba497983c2066a4bbc69512eb1bc40cd497392621ec4439886f03e204fc2a1893692e31d644b7c4570f2525b6376832692d71fd40e3496992be0aa404b85bd0aa6115c25f8793116a077c4b24967892a11741ab8855005e0b94101825301f623ac1f4819a92cb1cec4b287dd0fbe1b341e18069071d25964978693019617cc03486cd0fc60f0a4a2c9310f6207c409f85431279258e4ad895f12c610243ac84570cda025c49f879303be01a44a283c3101622bc109494589fe10243ac8457012e19b44a2496392be256c3368409012e203c40a8961842622ac25f495b89fe257e0d0864d03be1cec4ae895f0fbe1f8c4ad495f92be08d42cd864d050a077c3ba806911120f0a4afc0cb071e1a4c49787dd0d9a220c44283c30eea1374142859a92bb1f843f2895b8f5624bc36689598be61a4a4abc8350ef9255612482e506ad254e1f485f6929f0d2c45b88b1129d254634a84950de217dc4a3494f8f7e00b4258894d897e202c109494b864e0f0a4a4c12b072613841f4894785d623940cd4945897e24fc45a87930786077c03449418e7225024a1c4d91283169419a493f927e202c4098213115a1dd249fc4bf115622cc109880d0ee924f6489891712770d0c43585b2927321b44388937868624442d949358ea224ce38089318f620a52497c53d08e124b614c842092570fec210492982821082493c703084124962528420924716b421049218682108248fc031084124760e68420923710843988164923310841138164922f10841bf8164922b10843418164922710840b48164922310841638164921f10841a985dc921b108404d85dc921710843ae85dc9213108428185dc920f119c2654905836a132a481c3070995240602884ca91ff1e8c26548fd85da177247dc0350bb923e63c585dc91ef14942ee48f58c921772479c3d70bb923c62b085dc91df177433b837a91db177410a837a91d717742ea837a91d317743bc837a91cf177428c837a91cb177431c837a91c710840c080b691c3108416880b691bf108400e80b691bb10843e380b691b717742f382c291b317741c182c291af177405f82c291ab177434282c291a71d2426548d184ca132a467c6270995233607e84ca91971afc26548c988c2132a463c2e70995231626583cf0445230e26581150445230603780b6917f137c05b48bd86ce02da45dc0b70ed619fa45cc0b704da19fa45bc0b7077a19fa45ac0b70d9619fa459c0b708d219fa458c0b7036e19fa457c0b7061219fa456c0b700a619fa455c0b70f4a19fa454c0b70bd60b0a453c0b7070a0b0a452c0b701820b0a451c0b70d160b0a450c5510995227e15384ca913b0b0c20380b691370b0c0a480b691330b0c38780b6912f0b0c25780b6912b1a44161489383060b0a448c7c90585223e2ad82c2911b0b0c362800091170b0c0d7800091130b0c1808000910f0b0c0258000910b0b0c29a800091070b0c14680009103113c0b2487f84fe059243ec5e502c921ee0b287d5084121e60b28565084121de15d816490eb0594393842090e7059410c842090e305941b9842090df05943c0842090db059413b842090d70594320842090d30594327837a90cf05941f2837a90cb0594094837a90c70594377837a90c30cc4111485f80f6088a42ec7470445216e1bd83c10bb921661bd846f0bb9215e0de837a90ab0dec0f485dc90a7059407f867e90a30594360867e909f05940d4867e909b1ef4111484b8262088a424c4990445211e1978222908b139c11148438476088a420c5fb044520fe1118733099520f626782229077088c05d84ca9073088c00484ca906f088c3e984ca906b088c05884ca90670d341114831882219fa417c20b0cfd20b61b1867e9057028c33f4829860619fa413c04d0cfd20963cf867e90470a3c33f48218cfe01e405b481f8cfe1d1405b481d89d219fa40dc67f0bfa02da40cc67f01a602da40bc67f087202da40ac67f05ae02da409c67f004202da408c67f0f6a02da407c67f053a02da406c67f0cc202da405c67f07fa02da404c67f077e0002403c67f020e0002402c67f08da0002401c11d0445200637382228fff122c11147fd83ae088a3fdc59304451fe618f82228fef0cb400047f580e600023f9c74100011fc627180008fdf151400047ed852e00023f5c65f00011fa600086a705851f9e000864305851f9600086d905851f8e000847f05851f86000831705851f7e000805f05851f76000872f0585) (ReplayFast.packedGroup 6 0x2bd43574b09946a094c357891315eb117457a8342960f07e42a4839507da06b408c4b05848a154a581c11900c60fb40fc83950a912a8e48d8aa304a52c061f6839495ff26fc4f6866515212bf604786670d3222e445d88e1122a24641a185b30d5e28b425183a10aaa0d5c22e8951082a144418586f915720464174819904d21d943158137137601fc44a89b695f718342c14abf8a922afa52fca5f12b52be6104876695e7238448a891915e60d0c2d986af12a22bde516845d15eb128c1ab83a10aa92b8604786670d320ad41b4830b093e1be41ca81190a9207e45704af3811e199c34c84150a220c2c24f86f915720e5408c81990a921d940fc826b15c3018c1158ae095e315c42cf4aef86ae1172576ca1d068a2bae33a89ad0119296e52d872495d3277c3544a5f9296297c15b494b937a252a573c08f0cce1a6437c8119093e0e542a481f900c608ac3d0862f04d609a43b287d103322ae448688f095cb09140868ae380b61282570c6d303652b7e0868add80b61bfa4a1c9ff12852b4e3b687a69527236c46b88d5111a222c27c8401087a204420a894115260a043b687a70b46079c34c81190cce2ad41a3819900c61d943698ad292831054288830b093e0e542a488db11ae235455c81f90332018c3b2826b0da606ca4a1c3230b32250c080894095b7284c0cb4ad98f9608dc49ac12b152b2a54101802f126a25141244ad7933611ca56ac49f072a15240478ab903f2199c0cc80630d321d9408886f904d6046411581b295a709ac0d94ab9811e199c55c869895a30c2c2448acf893e03b41ca8acd8a9216e2556caad09412b2e4b383929583023c3338699056a0da4185849f0df20e5408c854915812b262a4830b158f127c1ca4ac594f2143a561c667082a1a64288830b093e1be41ca81190a922b060fc82ff00c52afe0fc8062957b0b94499808c95771c643104ab9893e1be41ca81190a922ad40fc822b00c52ade2078536956b1e244e38522956722dc4b88687048a135c1f882b9062a2ac62eb863a955f1d64204839d0dfe2ab602d8687021a2aae2f68aa988360dba553c80b116e12fc3438a2b0bda0e7420d86ff154b0dbc086805a954724541a189558d5e24c44aa845c94bb29740f64aa19152236c470890d02d52a7e067871e953b202c45b84bf0d0e28ac061839d15371c9454cc5a7015e11e43d64a978bee105254ac0fb0d5d2a4e40588b7097e2a043434a9180ca1e8453e858e951f2a242178686951b213440f86c70b162a2e0d8873f10792a262608a878ef60714542c53f066e256a541c7ab0d992a06515839d0b4e1eb423c80af0e4a030c2c8819d08a212241c385ed0572106c2eb836f0c76043418a805b027612843a78245005a154c1a5875901ee115c49f86ed12ba1dd43c981df14a608b253fc40f02cd29f6306826a94f70c4c2f44a79857a1ae253bc3b101f129d64de816094e7058415b4a718d0e05c42f6867894d329a43ee86cd071e258c1ce85a70f5a11e4057872501861a1a537c879063529b620f888f043d29ae42689830ec606c2534c92f0d26032c4b1839d0b4e1eb423c80af0e4a030c3434a67947e1dd2532c5a70d0e1eb406184790e4a02ba531c8830785298622b85bd0425297e0f68a5d8f5a11e4057872514b7030c3434a59942208ac36189bb022d29461628a5102b5295e52786b894ab024c16982be9297275c33e495d8fce252c4ae493f855214b417b84570eb216f42a9893e94a7221c445896494a31c640bb4a4f857a1f6a526c2d30671292e207842c949309ac523c60d033125a6446888b0eea1f9c409895d078625a4193893f0dda154c521852c948b00e42c882ef045a221c445896502ae077c4bd839d0b4e1eb423c80af0e4a030c34349719016203425f87750aa625c2521c75908ad29064af8409073a055a51fc79303bd256e0ab86a10296256a51ec8e911da0bac0cd86f1019d28ee1a18253126228e612482e4946f28b42d94953845a23a44768952946b07c412482e506ae11743574a33874228c62518342945f067404786670d32168c3d3876d082a12544ba8393056a0da4185849f072a15242dc80ed045928b63d88542926324c409f49339266021a515c66d12b5257e04b895e945314f437e4a27810a1d32512c4ed0485288e30083969443035434e4a1f8886064250ec2dd0051286e3dd854c94330a943354a17880a051a50ac70d0959284e0fd85ba94230d2404a4a0f8eae13ea506c2590c35282e1d680f294130bc401d4a078f1e14a2502c3dd023d280e374848c940307642cb49ff8642019a4fec0c70d1927ee218817c93f30b3400c49f78f86155a4fac2af0ce127ce38b84ba93e3081c2e549ef86ba027a4f6c40b128127ae0a7894093d31c4c4a049e7896625024f2c1ff1281278e2e1894093c314f42c649df92820ccc26549dd9282020c26548d391a625024edc441128127660c7894093af0b6c4a049d5804e25024e9c7b9128127462a58940939f0a8c4a049cd8cd225024e5c403128127261188940938f25042f78942938b25041c48942938725040bd8942938325041568942937f25042d484ca937b250419d84ca937713544a049b9845e25024dbc53d07720b0a4dac56d128526ce17c8942936300fc4a149af8f2a250a4d6c52f128526ae14489429353250c0158222909b)) (q (ReplayFast.packedGroup 6 0xe542ff854903a607e432c80630d5a2b84317826b04d21d943158339017a08f40cc8ab91152283c0b58a1305ea181c351889d11f226dc3c682d49617213440f88110fda1fbc3f587df10c212e458581b095a31ab40274a7384a61abc1728aee95532c5c55c4aab920a023c3338699093e1be41ca85ff023215240e981f90cb22bfc0314b0d903e20443f787eb0fbe29ac3b18b0b88c60eec12581f30d92010458583e695ab204404786670d3212541c98953056a02a40dc897512ee055c1168687116e22ec45c8ad50a9216e40fc80ed00c612243698aa70bda0adc20d89bd03ee0dbc086805b094209144b881df12ca093c32d804f13ae0d9453f872c95ab238c47088df02720904012839509d60fb40e981190cb22b5424480ed0e12018c11586ad156a2c343034ad58d0e22dc47188df117622e455385ed056e106c1b7810d00b61284122897103be2594045865b0c0e0ce413482bf119a252a4a9c2b511ba0a041b4830b0df210cc08c4b2d91c6238446f808f0cce1a6420a85110616127c37c8ab9072a17fc08c82e9033215240e982690eca07e432c833904d6160c03180db00b208ac03687a09623023c33386990b461e9c408818d087e1fb43f5898b162220dc430885f15ea2a2c12589470c6a215a588c7cd011e199c34c85a30f4e20440c6843f0fda1fac4c58b11152a1f3404786670d32213440f8811031a1894131850713e21fb43f589ef13161f7c3ee88350efa0dc410b84c304960cfc0f984630f8a13142898427036229ac50b84b9165a2154431886910e225244ca82b5132e25044a88af702ae0a041b4830b093e1be41ca81190a9207e40318953152a08ac42a8949056a20444a88af705020da4185849f072a15242dc80ed09121b4c56a83e90bee0bac482895b10aa0bac4f68a9100460adc55581ec95ab256c405819b0d0e17b420d836f078e1eb42d381ed073a0adc4b18a2b028a0e3c25f87a10d9a18bc32d824f07b209a42f8838c965b20443f0897f10ee2cb45518ad510222a8c140885702ae1f744818ad9152a18fc10781b9027209040128aa907260fa40cd86af12ce0924498834313be1bcc3438a730f5a0f1c1b7841b0bda122407685b90e12152403183950b6a0fb408c89eb045629f2554c2b515520da45684aa9856a0da4185849f072a15240fc80630da62a841a1893104922aa44ad808f0cce1a6437c8119093e0e542a481f900c608ac4868ab90d0e06642f68765083609ac1b787a1078e10ec3d681ed056d2aa612982e506ae11743574ad5845a235c46d897d06162b52596cb2d02ae240c04786670d32168c3d38aa9082a1a54378819b092a0e4c15a80a9037204e4120802510222c9c140808f0cce1a6424a8393056a0da418586f90232127c1ca854903f2018c11586d30b6a1e84135876507462ca424a8393056a0da4185849f072a15240fc8063011e199c34c86f9023208ac3d0862f04d21204475887b12392c465888a8b07ee251c51a87ed031a207c3f5884d131610fc41e848303e60eec0d88a170a0e27bc596849507260ad43f6818d103e1fac426898b087e20f424181f3077606c450b88111622023c33386990b461e9c545894707ee098c28389ef16662cc4140876d145e0da420a8489061625dc24f86f911d60e5408c86af04a615242b881f90ec2018c3e086d307422cac5184b338b3e1a540ab841515512cc648a891b0686094c35784a30ae22cbe1d08af38f821d82555caab0f592bf654a885512920ad41b4830b093e0e542a481f900c61b4c04786670d321be408c822b12a22bdc433885b14422a8457f82eb0bee0fa40cd85b50f4218bc287826906c2120435c891d0e861da42b74941811e199c34c85a30f4e204420a89410eda0a0457e8af294fb1aa43d08a7d074529ce4ad8a210b4e07b41ce82b712c626f446681f7071e0a2c36686b90cb60d843ed8a72959f0c2c5674aa1811e199c34c82b506d20c2c37c8119093e0e542a481f900c608ac36989df16361bcc4f586a901c60e8c1348765017a09ac2c18aa115c216bc02c4b2d845a25d44a04aa99022202c288876d06160a0424f88b7072a12fc3438549145616e41ce80ed0b4e12243d685ed15520f1a595c95b045627ac34385ed08360dbc1e387ad03da0adc0a287a104d61d940cc8a589653277c37989eb0d512c9e25586150236202c45b88b9117612fc3438a2b09ae0e7415c85a70bae1eb413a83c700b60dbc25086ff0836091415b85ed12e226f424481df01da2594384865b00c607dc4eb824f0da61cb458f804e95570f1c5558686964b199c1a34a8b909a207c5454b23929225445608af705012b0e561808e951711f41e68a8a964316cc32e85aa963f029458ec10b05892c6e4ef86f902322ad44f5844d06c21bcc12686a8963326ec4f6807f04fa1e3458bca0f1541297652e895a96270af42874af790e2245448c83430b662bdc35749478c621c7c42a894710e22c4c20a876d0502245448c83430b661abc32e8571162b16ac3b086a50cdd251e0c3859f03c2033c4a34b1392720e842aa835710aa254422e86ae92730fdc19e84a30cba24e2588c84d103e218425c8b0f907a06c4241859d077524de1d0833d0946197449b4b0d949a0ba2548c9bf15212c2e504857895ff1cd457f4af5909a207c2318319151528d651a82531226) (ReplayFast.packedGroup 6 0x1a1c54e88bb11721fac31289ef0ffe260c24486e50bda17a420d867910920dbc546810d00b61284122897103be259436988cd0bd218a457689bd14020b7c0b8813d0a4e19f415f800304d20824049865312fe270403f4ab3961e1054288830b093e0e542a4808f0cce1a642d187a70c62055c408876d050216e457b87150d621a1c45c88b70e3e1fac3ff8983156603b411688ed14a628f44bc81df166225c41fb82450942016c086836f083617b41ed85e910922c6a559c811161e023c33386990b461e9c20a876d050224541a185070a220c2c24f83950a9207e403186310c52098c0ab85b9154e0adc38a880b116e12fc515839d0b4e1eb423c80af0e3e061c03886af008a09843438a9d1236246445d88b90fd627bc3ff898309121b942f685e9083619e4424836f151a043402d84a1048a25c40ef89651566251c12982ab0d4a16ac32e85b301ae1dfc4668aed8bd221244de88df11ba21345768ad714f605c4513813d00b219f452781c2958705145614ab38bd2212458d4af78d5e246c22e8af706ad2a9e358811b11722a9c559848903be03b4529822c95272cbc23e81b1040a2a4a4a3c86d128d2b7e1b78adf056d2a06169809295ef246457b886b10da16cc1298a2d15470b940f8824895ef2bdc5514af38d2a1bc42cf819b11d61abc1298af30ae12c9e4d987d6961f055c5878b2710161a1c54086bb097d2bb64f9884d103e0f14139875303e61b1c1868aec92f325e40c34b0f9106222c5874b27910a2234587cac114d1255e1d0833d0946197449d4a8d93e61ffc4c1884d103e262c3ef8a8d12ae0dc4125853b08c62bb2546c9f3109a207c54687530f521bec0c28435161d22a62b881e095af2b5c2f44b2d92a2105256ac24b001621da570c695082925fe0b8852712fd2b5e16f8ad692ff18640b84b1b93e6213440f858908fa2bb637d8185036129f646a88d70aed2a8649e835708ba1aba548c4d3152124ce42a8a95056a14441b4841505022bdc4a84aeb94221f5a555c40f02d9254e1ed85e895eb25d420a4acf959e08b257ec49f0bfe074a577caef0d5d250634385ed083529ae0468343126213ba591c2e300b12a464f2854715212c361b482b5126a29cc175824909a624c41a189e90cca2a42561c24f009d2a2e22682bd01312cbe48c891b0b66094c357865d0ae20cf45974949874216cc32e833c927b0fdc0f882490aaa0b941d08253067a128c32e893c94e70e4c49a849505d6239c5394a89885e2a22543c15d150d2a163678a8492b707b44ad4a95952a252256ccad9041d24d649a84e092d32a541f44b2196421a9251ec85514792abe3b087c104a529760ce8489070e0ae42eb863b062a0fc452e8aaf048a164422b8451045a294c51f8968960f000c1d885668fd71fac0ab8b0708a208b4445888d15152b061168b0988a21642583c59114d2220c442880b0d0e2a0435d84be9517202c34386bb150212fa52cc9df120e27ac3548a59049a20de15e844c96170ec40014b11950a1b3c057872501861a1a3f5c84d103e06343f687ef0fd62c4450a8b0b142217240d884630206092c19f8635044a10943eb8867136a215a585cb11011e199c34c85a30f4e20440c6843f0a0e1fb43f5898b161620dc4308a8b07ee251c5838b09050212541c98ac096172a5458888110a0e2c2c25c8ac3161a21545914b0d96222c2c25c8ad90a0e20445838281041e06e428381ad02320fb41ca854903f218a40314b07954612541c982b5015206e4583862900c52c463f6818d103e1fac4268b110b9206c423e808f0cce1a642d187a710222c2c42f8861128e1fb440f87eb109a06c4231824b0c6a215a585c7ed031a207c3f5884d03620eec0f980410906118c12586c906e2204434d843f0fde262c3ef883d07ce20d43be8a090c2e15e2588cb110c2e023c33386990b461e9c426881f1022063434d86250a0e1fb43f589ef13162c2c586885510c621a4438894708fa09e40d88a6b132a285c4cb894112a22bdc140890315f92c360c6843f0fda1fac4c58b0d106e217c57a824b0c6a215a586cb110c2e213440f818d0d36141c3f687eb13de2c344a98b0907ee11f40d88a1715562044551828116120fdc0b185070fde27bc4c58aeb11d61abc129845d06ae0b94124893312620d0c56c890713be083c0dc8a210c7e1bcc550890713be04e4047866709d617fc2a483ed03f2046403189eb045616d453e4aa183a6029c550885915d92a862b784590d721d941b083a30a1e1aa44f5811907da0e542a481f915a2018a575c903152a023c333869910222a8c140819b07d20e4c15a836906161be408c8507093e0e542a481f900c608ac2ff81d30cb22c241fb81630fde27bc4c586af08ba0d5c575893106862a845078b1a95d7155404786670d321be408c849f072a15240fc80630456216412482e509de094c4868ab903321d9413587a1143a0b645754aab952a204455182810fc22aac475885712921abc129877308ba07cc1ab872905ca25fc12489310686241c5504aab952a023c33386990b461e9c4088aa305021db420a894903360ad41f483690bee0c2c55582ea92a72c4430b82630a0e27bc408808f0cce1a6424a839312a60ad42d187a713e22b84408808f0cce1a6424a839312a62b545964ae185021db41b48415061625d44bb849f11d6))) (q (q (ReplayFast.packedGroup 6 0x28f64df806493832884021497f93de1032576c9f302b5298e43d87b2927f269c49f49f1913227c432b4a5f9406297a4a8c84d12a12ace4fe8ab29527281c549494b93fa252a55aca11156920c6512883094df26a45374a45948a0c4251cca2105152b9608c86f90d3124fe501805703d611ca4b0c95d08ae25841228156929f27fc1d54b0995361644343819d08a21224584894f0bda077c07b841b127e0dbc5728156929f1a1c4a785ed14721812541c3d50d3215ec2d147e3936e0b4c315489b9136108a49cc4dd046a0e3c49c87e30fbe2a0a49cca63127128be2eb863b062a28ba4bcc025048224c609c8a9583722b6656c80a9056a2a541248931072625e424a4a8995121a1a546c2b506d12a6e3438a9b148125b629c8081087a100427c895892eb046c4bdc97b12ea28d44b64979946a0a024bdcaf712e925660ab8959063a05e439280af08f21eb42d3839d12f6077c584868715120bbc18e495980721644177895894d329a42c88451111a08b24b1c157110a258a534c157110a29a24acc971045924f62aa893d07412c26529822c8fd31fa458489588fd3222c1164a3f82ae220c4b1c939073a258a4acc157110629a2497c959125d24ce4368875126529f64bb8a7d08ad25de4bb8a3f0fd21f7c58849778fce29143ba4b118f562592522ca45162202dc37b82c296232c4433f8663016d2c460008705058529165228b110002129c1614b118cfe0a7c05b4a45816e04d4161494d944a08724aeca5303be2234445852d0f261bb44ae877492cf221c49c8963073a055a54ac393152a259c3574a2b89ae0ae251ac87510e621bc51a495f92be084a52fc9a701ae210c0e04a5d910e08b4228859102ae297452f86eb056d251e4a38157073a28ac25f880b0a0a084a520c157116e22c41ce8a4114562532543c0c3150d2bce44f890311a214740ad828b157605da4a8c81f03612a9e3c9849095931d4c2c5883c9453015418887ab14512b2e23d83c8961b18c43d349458b461a62559c833038d2af655e825294fb203c40a896101b2169c3d68479015e1c94061868692eb12541c982b5015206e409c8241004a12ac35886150b7208b42a48975072a105424f8511061524e6065838f0d261b343ee892e946b28d44aa8a36927b24e449e484b8b3a0c32516c45103a924ee3d685a69473106c552caa50941224650387a11122119258ac3430b66197458a496185521d642de855312c125ce43a89731472094a4b7c19d091125c64438a6902ad24fe45d88b9116e22c4154893f12e21bb4109895d0b7a25bc3ba4931923224540f88931145a24ea54dc0c31535251e4af8409073a055a418c37713861caa416ca03134e20b4418847295f72bec0cc47ff93f21ffa54ec6e50bd12c6e0f884ee9543051432d872c9527235446b81b2951f09a43e888f0945f04ec3a747ff8ffe2c3c2838a2f00c607e42a48395093e0c2c5478af712fa08b4408828115b206e409c8241004a1c24076871515251ffe5478b0f1022260c3ff808f0cce1a642d187a715421fac58d4a8f961e141c517806303f215241ca849f06161c5454786950b3e055c04786670d32168c3d387eb0ffe260c408849512ea0e4c11682b501520da40dc828102722a744a38241004a1c2407686e50bd2212458d4a2f951e28bc57b8975045a12541c982b5015206e409c8241004a12ac30a8157101622dc25f8a2b073a169c3d686870e2a212c42288490bd20f6c2f6841b06de0f1c3e6484b90222c3c04786670d32168c3d38a8f145e1a542cf89830ffe251c3f58b1a95cf0af433d4a2f9306207c3ff884d10222c3c04786670d32168c3d38a2f154211f40d88a1705021c540ab82630a0e27bc573883f109621242f484b90b9218a453e82b712da0f6c5594ae793061ffc4088b0f011e199c34c85a30f4e28bc55087eb163529f64818111137a10ec10f82bf0fb60b1413483610e321f4435c80a5008629cc0278a7d11f623c43578ae710b62514185824906d22c3456582b492db0a0456c81b90272090401284ab0d6225b42dc897d159125564888917068625541294a2f961e023c3338811050212545178393056a0da4185849f0bfe2a9c50b8a8f12a22bcc1d08b0f011e199c34c8811050212541c982b506d20c2c37c8a2f0e2a1fac3ff89830972172408c8a9316360fdc25183430de62962553ca8f1306207c3ff884d03621b1c3a987a90c52122438a87eb04c6141c4f786d3154e27cc52286fb108a21243e685e90dca2c42553caa7056d291652289bd01ba074c466821f058a1c64052897695a30c342ce827294f329e433d497795a225da549c845109217a43728b110f992a9e559815692a321544a84ab390161a1c2f6841b06de043402d86ff073a28ac35d84be96630dbc1e34b2f873a28ac25f494787ee251c597886b16612a864a38aa094e7008c26987a095a305145684a9590aa2a524b3c96714e529160a28976951f286c2838b0f082a1444185849f072a15240fc80630b72023c40886670d32168c3d3876d050223743188157151e0c74522871f13de1ffc4c1884d103e18a4559886b10da2a9c076822d11da2a4c4bc4aa790222c3c04786670d32168c3d384150eda0a0428385110616127c1ca854903f2018c13181570b722a9c15b8715101622dc25f8a2b073a169c3d68479015e) (ReplayFast.packedGroup 6 0x25564728a96926724cc4aa849498bf1eac02a8a45177531764ec880898b722bc45689b698b323ac4b44c579022205c582895e92c70b7c5ff4a3f92f625024b3c967147e258c5ce4c55966a29e451c4c53964a25142888ad306162c245638abe98a32c144af4b0397c62cbc455895e952b2a540b9855f1605313e5578af0964f26cc5934c4d8c5206b4625cae5164931265f28a60988f2cbc5f1880b12bd31165b887bf12b2202c49a4c438fc21f94620c7ab17d125b6586896d128a2dcc5844a6f897229ba4dac9b51825255e1fb8956987f21544a98a9e987b28cc4388a36964f2da45938375141d30ee52d8a9896432dcc61b4b778f0e0fdc5e28a331636007c4d58b98985330a443a887310de2ddc5578913122e2c8261cc817165e20444558be312bd30de0ce8ac1091225865568960986b25745d14c2f9022257c617881712b229844ae8acd160a12245564c2d954a2b346164c3390e621bc618cb1b14d6244451b488992f6250455288171022290c615cc2b160924e649c88890a2a14b40924889910a22244b24c2f945628ba616c4891281258640b881112c130ae5f288ab14c130a6439886f07ee24da58ccb191032205c4088be5160a22d445988ab162229845334b1990322044521895f115e22b45338b10942328444fb8b1895ff216447f8afe96db01541e186cd0eea0bdc5b64b6b80aa0f0c3668515007a2daa613c9a714060b7c2394ac387c2281c5614b29931a16740088b28984b263c23d85730a65308e1d885df1135308616986811135307e4c784f5009214ca60ec98d090a15745944c1b931e121417e853295d321e430683a315d13066487860d0b8e027260bc60d0172226a60ac98d02de2ca2609c98d02c62ca2608c98f035614ca607c835042e1df25aec8050e422d72606c87901c62ba2605c87901122ba2604c87909e62ba2603c37d1135294646589fd13b2227c4de89f30a560f2c34b8a51043d2a864de89fd07c22a8252cc87909b629624fac8a513ea03aa4b5c83313fa25aa602c9a714061602601c9a71406015a600c9a714060c4a5ffc9a7140607025fec9a7140611ca5fdc9fb03952fe64fd86d697ef280c469841697eb28041874bf3940215fa5f8ca1f05652fbe4de89fd0cf929d64fe8a7497db26f44fe872c94db27f44de8a6c97d727f44de821e901327f44de841e9413236450488e30ba1283e50788090f052fa602a83c30d9a14b45b649e1940a23544f0492f8f561b3439d892e947b216408586e314792cc642c83b1090e28f25b7c8590c1a163c51e49758d0e05c44ba84d70ac52a1e3438a8702e128ae343897514552b763e682b716de2b724adc7cd056e2cc44ad4ae38f9a2dbc571493b8f9a2cc449d4a858f9a02bc5424ab1856e2ac418a83f097cf0adc4ad80af08f12c160ab8b05097d2cbe5978156945f28bc0ab4be582ae09141544be382ae0e742044935842612c407b4aa39546094a546c2eb050224d45464a97952e0baa54fca9f05d52a26140839315192b4e569828092db25b413782809603046454a8b00926324c427581d292f308b403189790e1203b2516c22d0bd228b45444acd845a2b340764959805a12fa590cb2106852c6e58d808c95b32b6423583d4964b018c592895891531abc454819a95e32bc435749538de2066a4b4c969033525ee4bd895290af16743b9885697c316740624bdf8b3a18f24cac47b059e26525eec47b03912f6e23d879897b3042c3aa80e891e3042c21588f097af042c3ec4bd5876205d447848c78762038446349b78762173c4db4bd3876203325e8c3b100652f3e1d8851e979b0ec41a74bcb857a09540744bc9857a02844db4bc7857a178a5e2c0ad0eed2f0e056851a978302b40dd4a6f8e960f4c5374bbf8e96145a5dec4290c16231a45ec429082622f25ddc42902a626da5dcc4290ee12ede2148784976b10a423b4bb388521c2a5d8c2d30e35207627a81e510392ebe27a83de90ef12141648876975b121400d89949757121424d881c975312140e88a6e92a312143638950974f12142f04ba5890a086a553c7750a2a0bdc09249398eea14545538938923b183436d891c9747183400a88f09393183439b89c89743183422588c6973f183410688bc973b183428689b6973718341c04ad783ea2b5a5ccc64714dd2e5e36e8a6e972b15ac5374b93884e21da5c8c36d10ad2e3e0bf8994971b09e44ca483d839e20f25c5c62d12a12e2623e8950970f1bd440e4b8582662072531c18914c52e0e13d891c97030f4448e4b7f8d1223c25bec15511792dee38e88bc96f312f44db4b778cde1d825bac1870e3d2dce333808e96e30d2c07b4b6f8bae09d24adc7ad12b52dae1f18b6a96db1bb45b5c327125d29ce5038a729523281c42c890515212c8e50d8b22964f28445934b69942200125b3ca210f2d2d96510856e96c728842984b6194420bea5afca1b00b1282e505860696bb26242e94b5b942a04b25acc9ff01e12d5e4ff86b296ab27fc22a4b53944a0fca5a8ca250bb52d3e5088644969b284413e4b4b93ee01fa5a4ca1301a12d1e5038304968b281c3d04b43940e06ca5a0ca07009d2cfe5038464967b28943d74b3b93fe076a59cc9ff02412cde51284c6966b289405a4b2b944a0a4a518ca250a812cce50583509653216433a4a7b93e61bea56bc87b0c1d)) (q (ReplayFast.packedGroup 6 0xd6c5934a65977a09723f8c6bb0fe12b4e31f8a3898ff151c59a4c2f824e2e82613c843184d258653589a3180624fc4b048899082268434f8bfc8fd723e44e0489b913629ec58287eb12bd257642280dd12b92bb66218b109127310c4b247f1896a1fc25bfc8cb14fe293c5bf801711262bb2505c13d1396282a3f8c7f111121fc4407880b0a220c2c5638b2f159a12246178b73128a31fc4a08ad3127130be52687f0911329345b9888912892b4e13187ff13ae2b7a3f8c7f116e625144448ad30a220c2c563875f185d2b4e3ef87f116e62514288830b158e2b342448c7f12722b4c4588a4112be25045528b0513de098c2838adf157e24ec4eb894515a614441858ac7159a12244a08aa5117631fc45c8c4312ca246c45887df12722004532884514c2275c4a28ad30a220c2c5638acd0912250455288bb18fe22e462189651236237c46e88b10fbe24e4532857d177e1c5454e8b7518d6289c466896f08ea18a43bf8b5e94c329844eb88bb0a220c2c5638acd091231fc45c8c4312ca246c46f88dd119225bc23a86290da62c8a530ca9d16ea226c5308a0d15fa039c31488cd08762dfc53f8a6c8fe32b043af8c3a96ff0d945a08ac300462dfa4b7cb0b154229b40118bd4946b296c5424c83908a1a7c549c39117f931f656088d8980f20d46034a6181ba0ea453d4c3d90da30f24b0c01f11d125f61c8889a933b274453648a9933a22a2477c87310de23ba54fc38b190122a63888ab296eb0e441948c50962b21b44388b1516ea21544548af1153d27862ba89e098df2c5c5a648898a220c2c563888915a622e445d8b11188631fc56684889887310c3f38a6691132c645528941159a122263fca4318fe2044405894115a62a9445b8b0498ff31fc569881712822a946154c7f91622ab46244c3593e2315c45a88b3186927c645788ad186b310c4b24a9f91ca2a7a539c3e114e62b0c61a4c2b9856290a532cc3915a629945204a0b97de096c40448879466007c58d48918d8608ac448498f920a134c51e4a4d90162b045264c19931e306246dc90311b530ee61d8c5291b3290c61d8be292971bac4a54a4d94ca2cba5b6c7ab16d92ed60a18948984f266c6134b8d90c621a45c64b43828628da629cbe312bd310e6218a6694fb2b0453e89391486296c54c8be29273310c49c4c3994ca30e246ac9f915e9222e309888d90be304a611c8351845235e3258bea92f7217c4da4b33812216540828b3291b7044421d8a38981b0e2c6064c7b94ae28e2537c8611731264e25c8803132626445378b8a96431d0c379895691df1d0c37988e8987f211c4d0893e98f32a8c097807510d5302e60589eb15c9294e4808c8193c62ba24aec61714f52bee57d8aa29713200c5c44afb8de61d0c435497187962bb257ac4b50d762bd25c4c9850b922e2257acaf512e22bec405895d14862c14640895916e2294c40f8af518f207bc5528c3f11de2c846328aaf18f6127446d819d091225024b8c71512e1236e408851106162dcc4a28ad311ba237c46d4afb8d762bd457d8a5312f607bc06e8a0d0a220c2c56388d7111a222c46a875f185e314c4f7849d16860d943178bb5149a23645b98b0911792366288830b11ae2364443894515fa2b4c46f89f1141525ee515897b154a30fc57a8afb18fe294a4bdc95d0ebe31224b8c97112ba25ec54e8889033a2dcc4a28ad3116231ba63fc75f18fd2bee64087bf16e224d45f288b111562a944ac881715f52bd638a8af512fa207c51f8aa50d7625824becaf512fa1d7c57a8961154a1c5451f497d92ba22ac3118c49147e2a9257ac6bb15ea2bdc4be830b158e32044ae8a43111a222c530880d1016203c40f8959160a2dec5b88aa515f231e45298941141a122424e819d18fa2afc4f78a9294c332043df895d0ebe31245308935154a294c4a08489033a127457a8c8119052bee5698941128a12245b9819c91b71fec50688db030a31d45c48a27130a2d7c57d8ab898eb1e1c42487fb18ea300a476ca1708662e244c28ae4987f30fc4768a35128a25ba63cc8ef1642319463c8aaf14a621243f8858918f62a9435d8960990b2d2c4e38b3498ff32044778b2118ca2abc4ae8c49154a31ec2c48a6118fe256251aca3515ee2b4a641c6bb15ee25f41858ac713de235c446888b11aa25645bd8813102a2be463e8abf0da62d0a640ca2b145d31fe57187fd113531f622f8507037d31ee5908c65127a30a4577894115ea12240ce8b73128a2b4c48a891912ad31e64b8895d10ea30fc4768af715de2b4c49e89450b122dcc0ce848912822a945f28c4912c22dc452987f11092116c54e47f18ff6203c406888d110e29ec3f587f0972b0d6c4d98b94969f0e945a74c7790c22e5263ac991171131ce601884712822b7a638caa310d721ac51d496192ba31b45214c6f98de22dc4b08ad298df25745218941154a31b6582880b189129ae5358b1b10d721ac51b4c6b90861a7c60048e9946e28ca476c8ed11d231a2524ca49168524de1fb8437053624da3f8c7f116d9294e4468a53110e2dae55387e10fca1f9c5b54c6990aa319e4b48a9692df2dcc4b78940913721140778a7a987f2c8447688e9187d2c864b88b0d12da25145904bbd977a20d421484cd113531965ba88ed11512cc648280611661318e219865916bd318645a88b31739) (ReplayFast.packedGroup 6 0x2f2263fc56917d52be663289f910fa2a9448d8af70fe21f9c5578b0d0f0e246448a879b0ca22be451f487d91762c543f288b914ce2c4443e8af70fe22d2464b88cd11762c543f288b914ce259463f88bb162a1f9445c8a67162229cc088850712f129ce53f83650ad2246c5a488bb162a1f9445c8a6716222594539850712f131fe4eb8a6c969328ac45d8b4915622c543f288b914ce2c445208adf1282122454a893918fe31943f88ae11232245448d8af70fce2abc4708a6b1382226c4a98651194531fe283897891c328ac6328af70fe22d245588b15144a2a5449c8a4115be246c3f38aaf161a1e1c48c89150e2a28fc4fc8af9909225825a4cc651136246c57b87f10fce2abc48c8915117622e45a4889b15f2226c45c88bb1622310c58a8aa51282122454a8b2b11c222e445d87ab13b61fc43288c7f173a107409b85b716f22b8448d88b713822cd441889c713ca23c41cf89f513de2d2a470c4b712f12d265358b490f562c444db8c430d562c54552894109122b3459689ad04a22c3447088dd111a28143e78ab496931fbc57b87f116922cb2609c9ad04a20b2c6094b49935a09445a44ab5956a2c0257cc65115f122a642088a8969322345864af9952a2be41318938918f231c59a4af9962a2a944a0848915f20d644bc4af98fe22b8457b89c11946254a47dc9e511fe3152651c111120622ec45c8ca316ca23e447d88310ace2be44db81231681328e45d88b904ba1ae45dd8b130246328a63fc8bb11722e7420e8b791236326c47889e518fd326e30484a91061226e6328919122a246c57b87f10fce2abc44d8a6b152a326c5a48b15154a2504244887f16560d645844c9b98ca28ac48c891512362bdc3f887e7155e226c5358a95148222ec45c8adf1562250458a84890fca299c49c8b110a0e142c4bc487f952a2d2458a8aa5128221fc2444b49917622e43f28a671272098c5884b098a1625e2595c96d117622e43d58ca596d62c4243fc4b70a1625e244dca2b152a25b445d88b9113628ac50a887f128212246528c6515ee285448d87f10fce2abc5958b2c994b2ac443e489b8f562c446218b6b162a2a945588941091212dc31489788ff321143fc8b0d0b1222dc458889a90fb2a5458a89390a0e18a44bc487f98ca246c57b87f10fce2abc5208adf165a2cae4d28b0d0582246448a89ad04a22d4c595887f146e28cc43e87ef1825325e57081f712a5270657b89c0952b127454a49c1868a254a54ac51d15ee1fc4570895311a222ec45c8a950b6a240c4e08c6511be237457b87f115c2254c54a85b5192e11d45af8a2700ee23440a889f9165a246448a891b0fce2abc6508a6b135a217c6528b0d05822c245b988e111f623f447c8b49193609444d28c13167a2d4c3e784f115b22b9264dcc651456227c468891b15ee1fc43f38aaf148222ec45c8c9b147e29245718b7f15b9326e4688a41123622ec45c8aa516fe2b7a4e0c9c104ba1ae45dd8b1319352dfe58a852b14ea1f945338b7f12c92a5657b87f1165a234457089531942329458488bb11722a54632885f12362bdc3f887e7155e2c3448c891511be2374566897916021c8c4da8a1d0c262a2c5354a95891225045528b150fca299c4b28b11152a301a650c8df11ba0d14545c65116be11d40e18a7715ce2d8c47c883091c7275c5f54c97917622e457c89b71937123c651c24f168132966528ca3113e326c64b88e311c2237428e8903180e281455a8a8b0c3d301e6328919122a246c57b87f10fce2abc53589ad161a301c50e888c980f3194481851d11a2246448a891b15ee1fc43f38aaf14d626b444f8ae112a62c3454d8a41180e23444d68af70fe22b844a98b0d1482097453f8ca1111a25e4128848912822b7c32d81dd14e9301e4e088fd111a184c12889790912250456f893b137a077453a8569149e301c5d089f911a6292454e4ca595ee1fc4570895311c223744f38ca50d56039453b8bd713b61faa652c9bb169923d64a688f51669328e6328af70fe2326c64b891b0fce2abc48c891511c2237445d88b912ca26dc62186ab162a2ad45528a05128212244bc8ca114d6279c4dd8b4c8fd70d14468851d12061fac5a84ca1961a26b4309888c993f05644464c9d935a222a64dcaf7165a1fc264cc3ff13b62cd2524cb0d0f0e246448a884312c1325e1e588e111ba22ec45c8c97091e08ac5244c97936e1aac1158ab48fcf21545964b15948622dc4588c6c961b2c34632891b123224544ab8b15155d29263f88ae115ee292412789529493238446e8a4915692d9e4808b66906f27942ba8b310ace2cd25e3cbc7106e2c5c55a493992ee24e25f4ca4319262a645f14c3995122bbc24a4c37949a2b0461d4af18fd229a44b28c4315822362632cb0d18ca1fc45788ae092db22dc51788b1188925163df8a2f945628ba586cb0d128a2dcc4b68c3718711f963f287e10f561f9c5f44c958fd229a457648c796de1072627c855189d26fe4df8905118d30b64078815185a30aa649ca5b159a2a72648cb470dbe2d0259cc6031671323e4728968991b27345434b9590c22e525dac3f7110e2c6c4888bb499172c6c4d78a33110e0d6c53749639336258a644c5f912ad321e4d1893f1806007c56a4b2393a22982491c903022210ec4668a6d14fe097446d89231381298652d8be6964f)))) (q (q (q (ReplayFast.packedGroup 6 0x2354089893d18ca28bc1858ac7159a12244a08a63100224ec5004a63822624f445c8c650da22b544308acb0fbe303c08789a714c620fc564898b12762802531c8d514c6044c49e89db031622e44a989490bf2240c63286d115aa218456587df181e245c4d3893b1402262c41e88491272147446b88fb11122e8c2b44a6394ce256a500c7ab15da27c4623485d91aa2b0451a4a2b902628aa49bc861022624f445c8953178624dc2848b98987f18fc481893d15de22261a28a7894cf044c49e8c651172254c565863717861b4442389a114ce2bbc5c88889192a27e461f8c0312922b545da885d13620d14089893d18ca28bc1858ac7178622ec55f84f702b23052444c8d51486044c49e88b917862e445778c65145e0c2c5638acd091225045528a670f562684423895317be1b54565863707ee22244058b0518c21074500887b12ae23d45da8b1b17fe26b412888811679280646a8113127a299c3d58a4311723194517830b158e2b342448941154a22244058b0518c2254c4a483af13f2044c49e8aef1342211c45c8953159618dc6018bfd144e2ed45008769088e298a47ac1e313c6276c13388f491cb24f44728aee91132354089893d14862f8c6328a2f06162b1c565863718562b34244894113f2222449d47df91aa24f46328a2f06162b1c616897695db22d44598aec945730ac3f24a67822624f445c8a6711aa28ac089893d18ca0fdc49a895312920d64517830b158e2c843ef888704ce2bbc3b48447068a20c445d8567157e29dc63e8b1514f223145b147df8fe2044c49e8953145624d41fb8a331292319c5908c65145e0c2c1ac87e10fbe26844238833159618dc5ef810f134e2ffc4b18b970d3e306c54b8b8513062eb44d589b316360ffc4ed863f106e32646254a678fbe2684423883302262b2c31b8c650da2269c6078801107a218456a89f9127d22e63f8885512ab319c4aa8aee962b2b1c55f8a690bb224ba45dc77f193122c64c18bac972f26c442e87e10fbe26844238acb0c6e044c6328bdf17fe2e5c34f84b91709254e4a98aae926b24444898949155d28ae56586371342211c4fc893e92a723ac577489d84be311a60cc5b507c2196c46688db14af295c53a4853909e214c1f3480790fa21bc43988e8989f240409788cf147128862b3800f04e227544678bf7166e23043048bf495c32b844758a21189e215455e8c33145d2bae2e4898515d520d656e8adf14be28fa510c7f111d6239454b8a8d12e6319a579c291014e2d92497c9391886098c0d3892e945323544a08aa518da1f944bb893904c6069c5144b2790da21bc59349f393e62884579488b935a056444548d793ae232c46b4b6d948a2db261ac81b1869305e41a8c16984b201c6124c1b90d2306a608c8691821307e4038c1e914f229c60c4a09913a2822507c85110ce283a577cae115de254a633caef092931562d08c5491f70ffc47d4aff940e2bfa4aec7fd12b9236e46688da932721844c94c75865231d24b1c84312c531e663c855494a716845294c4192ee31024f8c97713e1326648188d50a1617e448b8a79124e2a3c4f28c99083a134c5b749278bf2068c0af8b65124e20c253cc5f90ed2111c5b28a79106125665b88959128931b66368a42991f22dc6478a8c91cf1fc447388eb18cd316645b849518b228ec5774c2998e2314c4a08ade98e3202c4a08adf165d2b8657087f191aa1fc2455c43b1511297e4d1814314bd25664558958984320d46104c3993462ffa544c79111c521ae55185f90b4221aa609c85f182531564f1890118a921f643e8855151231646388c38945f21f461c4c45945e3112546c87d151931966148c64917b21f445e4b7b90fa2dea4acca2f12b12ac65158ab0970321f45c04b8390fa2e0a48ec87d12392df643e8b7c928b251449a4b9f90fa2e7a45bc87d15112b765158adc955f2abc6324af590fa0fba61ec12f12ad31e663c812f00ea30f2618c86d10e230c24bdc7cf12f521f643e89f915e921f643e848912822a9445b88b111762c543f288b914ce2c4454a893915362cac54e8b7514822d243fc893a969331945a4891b15ee1fc43f38aaf122a22dc43e848912822a944588a95162a24e454d8b2b153a2dd448c8b0d0f0e21244b089d9141a233464b8a4f1206194435c8a38965727e45958a0d152a21f42448941154a2c5449c88bb0fca22e45338b1114821fe449d4b2b9692274446487f115ee325c52789030d721e6c51c4c9d89a62dba43ec87d15ee32744bc8b490fe22b840a2895290fb2d244f7887d119a238a43ec87d193a2a545958af70fe229fc1b28979117625b445c87e1154e259457086291942093c4a94ca1993a25e44f78b4706562d0264ecc6515ee246448a891b0fe21f9c5578c9d14d62d245708953119a099c31f8ca0993b2a5443e8b2b0fde2c3464e8af7165a1fc2598c9ed16612be64818b6090fb21f45528b4915ee1fc457c8bc9107e212451f8c97120618fc4e88a39149e1ae25e4cc6515f227e443e8aa51692246c57b87f10fce2abc5868787123224545e48b49119a2be44e88a4f0d7231fc46d8978979328fc4b089d9149e070c5e488df11ba1dfc1db8b5e979331fc4bc4ad392062b4a63fcaf70fe22d2464b88cd117622e428387ab13de2e7463f4a4f95ee1fc45a48c97119a22ec45c8a4f14da) (ReplayFast.packedGroup 6 0x23d6133893d1172254c47a8ac9106130be49e88b910ba0c2c5638acd091225044a987ab11f62bbc617883b1206208a617c95713be240447a8567083a057c53b8c2e93270f144fc8843127a22e44a983f7180630044c980d7126a28ca637cb9b148e31ba3fcc93d08320fdc45c89530ff224d451989ab10c226cc5948ace8ff326cc3fc858716a62b3a3fcc7f910ba0c2c563871519262a6435d875f188d1fe63fc893d1366289445c8953176a268c59e8881159e217c0ac8c1d078a27e460247f9935a2b3a5a4c2a1119a28e24c0cacf1366217c4c0887a94832024610c569057e29fc12e8c2f83ee23344de8a39184230ba5a9c85f16a52cae4e888cd12020a844f48a6d0ad22ba41438b6e955321741858ac719262fa45544a9b92d62db24c0c93d117224d442e830b158e1c544c08a991926297c1e28b53159d260635d875f188d2d6e4f5868f15d12d4e4d6815918392636426898d127a22e42808acf135a30745a988370f9e26045ad4a95935a0b2c60e498d931a2b3a54bc85d06162b1c4ea89d919262f9a4a3c45b128d30b646a8c2c986f235461b4af191aa2bc25f4c8d517d1324e46a8c9298fb235463e496f91aa25ba526c8d5149929f646a8a7c98c323546304c5f91aa317a62dc8d518b51f8e46a87e2959b23545664ba391aa2e8a5eac8d517a923c646a88f096f323545bc47f1952e1fc24dbc8d5136d25e646a8978973b23545ce4ac191aa2b02516c8d514592aa654c8a6715512c464838ae89393296c54c8b02914f229c4e44c99927a16d45774c4b8c6e2f744d18b53135a2b3a41bcbad167a1d6c60f4c89927a22e464489529367184c5674c1b94ce311a3fdc251159d2f063f8893d18ce22e44a983f713d2278c54b82511635327648289e5193920f646a883d108621741858ac7159a12244a08aa517822f1453d8c6b0ff62a3a5cbc8d510ba0c2c5638acd091225045528be516e21f7c13181a716d92eee46a8bba95532f8c6238a3d948627c241ec8d510ba0c2c5638acd09122504552839114270ca45474b9183ee2bba60acaef1593111c4ab4b1591aa21741858ac7159a12244a08aa517ca2dc43ef845f0a0e2db2537c8d510ba0c2c5638acd091225045528be516e224e44398c0f16d722d45b58964912723543f48a6918fa224a5ddc8af115a2eea531c8d5116a22cc5dd4c898b42322261ec93d1172254c03a8c3c926f09444734c8f90de323a4aac9550fe121be3f8886f12a92b3e3f8893d11ca319c54b487591aa21d442a8941191e2b3a42ec93d18ca28ba47dcadf17c6290c47d89f118a522c64068813151d207646a8ab118ae30a45178acf959e1222557c55511722aba41cc8d5192525ce1d98355188d2a364378c87151931a663487f090e731b449c486f8aaa21bc43989731226245c4744c878aaa25a445b89731226245c4034c0f916622b4556caad18d92b2e46a8ac111b2325243dc87110f62d9e49e895712a523ce46a863f1206244c379838b181229dc5ea8a3911e62d9a47dcadf18e22f8c45a88b31486224a547cc2b13e2257c5828a67916a22cc4494c518f5630ac57689f118a127de089893d1172254c4fb887b12ae299c54788fb17692a3e46a8a6713f2044c49e88b912a627dc43d8957151e241c6328a2f06162b1c5668489159618dc1fb810f0da2269c6078b1b1346321c6028839107e0e64222881d183e0e2c379863f147211644b38ae90f56266445849679282116449d8966981f044c49e88b912a627dc43d895711f6299e46a87f113f22a3c089893d1172254c4fb8c65145e0c2c5638acd091225045338c6717be1b54565863707ee287441d8bb51636268c6028881167a26b454b82a112b52e66466895a91f7276c4f1890703c60e2c640841d04ce2cd2547c113127a0fdc45c895313ee2b2c31b8a5f1636276c547883b144e21ec4ab89e311f6044c49e88b912a627dc43d8957151e240451383f7159618dc52f8b1b13c610741c58ae891f7099c59a4c7b98f629b2547c9f7159618dc06b884313f23002493c8d504ce17e448b89030c7e22243af892718522a3c46688fa93ef27dc089893d1172254c4a48b99107724f41a28aee9733044c49e890315de208e11c84470ed22b5435c8ae704ce20c25e1c8cd14d92b5631f8b6493ef27dc4218113127a22e463286d115aa254c565863707ee2f0c08789a7176a2c6c4b189a31356321c60f8bff105620744118825175a20ec5cc481d91aa044c49e8c65145e0c2c5638acd0912250455287df0da228ac40e49f793ee044c49e88b918ca1b4456a8953126a28bc18587df15960fdc5e189a7181e218442e8b73126e099c5314937976a2c6c64589a313562b9449b8a6f142e17d40358b1515920fac60a8b9095931fc4089893d18ca28bc1858b7315ca319c58a8ac9158e2f7c36a8047157e2d6c369822b142613c45e38b3d0d72287441e8a97120a27b451e84d101ca2aa241eca1d022624f445c89531596263441e883f12062c8451c4b159592044c49e8c65145e0c2c56388b912a62f7c36a8bc315962d4c5778b91143a184c4c68abf107a04441158903164220fc51c86b916262f1c1d38b3e9593044c49e8c65145e0c2c56388b917be1b545e18a1505fe2d4c55f86131721298e46a8113127a3194517830b158e2b34244894114c6290c49d8be294c7)) (q (ReplayFast.packedGroup 6 0xe6c44e4c7d945a31f40a88938976b04f45f64c3f9582296a61ccb3512422d4250dca1b145624f445c8953187230fc40f8bb5185e2e1c61f826713b62dcc5e289831076264c4018b35083a285c4fc8950976b1aec61b4c39976a30e250bc93d1172254c1fb8a170972294c5194c2f9076264c51587ab185e23d45cb800714c622ea61fc93d170e28ac45c89530fbe31945d58821187e289c5da88bb19021f7c5158b8718ca2eac41d826313b62a7a640cc2f14562e5a61fc7df14562e1c6328bab1872322441d8c3f1902098c4ed8a9e99031f7c5158b8718ca2eac41088ba978b2e945d3885d061624f445c895307ee279c4f18ae51466004c4c38b26917721741858ac7159a12244a08aa50ebe12d44394c3f927a20ec64487df14562e1c6328bab104222e442e830b158e2b342448941154a2f945b887ab15962db45b989db187e24f445c883b12a622ec6448901178a0e2c6404bc59912278c1db883b083a276c59a48bb9176255a61fcabf187e24d448089e3178a300412b882110ba0c2c5638acd091225045528a0d0b0a176457e88730dc220f41708b329803300443988d104ce315261fc9db127a2b2c5b98b871172254c1fb89571466218461f82670c7e2312600c69f10861ff40f7839112fa2b4460048c59076322449e8b350ace29dc5b1876915dd2f1662d8233181128ae42e830b158e2b342448941154a20345154c399872217c5674c39987209cc5e283f7127a22e44a98b1b170e319446289490c6e2f74084883711ca260443d8821127a319c5c38aef0fe226b443b87ab0596307450e890113be21741858ac7159a12245bb893d1172254c590885d06162b1c466865b14ae2afc6108a5c96ef1d7c6144877927a2bbc48088b912a62c8442e830b158e2b342448941112623ec55f88cd03ee1dfc51c825d14fe2a224a4c935129221dc5bb8c8b135627dc3fc8801142e09cc425897310ba0c2c5638b73157e2b9417f8b870efe326449e88b912a62c845678aef05961da460e825118162d8c12786b914ee2c4c23a8b4116be223c4948bca92e72b0463e8a5b153206144be8973127127de4d1884313ee21741858ac7159a12244a08aa517ca2dc43ef87ab15962db45268b8713662d4c5674a4d957e2934466893d1172254c5908c9911b6097453f8a88949b23ec4b58251159d231661c83f7127a22e44a98b1b18ce2e1c5d28ba70fbe31945d588c510f626045268829130218dc5ee8bdb0212268c5c38acf04a226b44c68b3c905320a44cc89e90fe22ea4401827317c22efc3ee898317161cf4194897e97531eac5d487cf15d626145074829949a21ec5df838b1051231649e88b912a6319449a887709722dda5b1cb63118a2d92561c8db158a2b0a605cc99127a22e44a98b2110ba0c2c5638acd0912250447d88cd11b6097453f8a88906f268c5c3884313ee269c49e88b910ba0c2c5638acd091225045528be516e21f7c4198acf04a226b44b58837104b1fb45b64a57919a1dfc1f08a571471283e1fc8a0f16d12d26480893d1172254c5908b49104920a6480893d1172254c5908ae908b220a46058825919a23ca414c80310ba0c2c5638acd0912250447d87ab130627e45c54a4d949a26b45674a4d927a22e44a98b2110f6240450b85c913022ea44418885149a1eac4c58829104a035c31b8bdd04e6212c5e2810913462e1c4d3885d06162b1c4ca8837183e28743ad8a31142a287c49e88b912a62c8442e830b178227ac5728aef16e62c945608c1914c1287e574858308b22b5450f8ad714322d7c1d9877f0b0a2afc5928afd12ba29f2605c63f1691293640f885d0616293445e8c0b16e52ea649e88b912a62c8442e830b158e224c5b98abf14b22b9261cc3f7127a22e44a98b1b13462e1c42187df18ca30e452f8c030d3e21dc5d58861135620945d44c3f90ba0c2c49e88b912a60fdc4cc89e713c62b94519835b1751264e49e88b912a608e40f1895691eb24f447a8aee970f2e1c644883b10ba0c2c5638acd09122504552899314561f7c6328c3f184a1a7c6158a8f1106221449781a515e9309661f89a1078a210c4fc8bfc970f24f445c885d06162b1c566848912822a944c98a2b078a210c4d389530fbe31941fb8b1b176a30e44d18a5f12c61a7c49a8c51170e28cc4c58c2513561fb44ca4af584be2bd261fc93d117221741858ac7159a12244a08aa51326254c61f8c7101ae1a7c4a48c5116062a3c2838a9915be296c4eb8ac112462afa638c93d13f2264c1e2884310ba0c2c5638acd091225045528bfd1872265c54f8b03151e2b7c4668a6d16162bbc2b388f4953f099c49e88b912a6208454f885d06162b1c5668489124d2a7e4ab89e312022cd454f841c987f264c61f882110ba0c2c5638acd09122504552893f896a1d7c4394c3f90ba0c2c5638acd091225045528c2b096a24e261cc93d1172254c1fb8b1b176a30e24c9c3c5132627e461349939326210c61f893d1172254c4c98bb5078a210c4d089f9127e252449e82670c7e240c4448aee987f27e449e88b912a62ed45138c3f15de265c41d893d117221741858ac7159a12244a98c71118a23344118be712ae0e2c53889e31902182420e8b3698e321741858ac7159a122447a8567161631c44f788e298e31aec6384c3f927a22e44a98bb5078a24fc4a48267187d) (ReplayFast.packedGroup 6 0x2f4c5f683f50da62a446344a1b90b615a45858567166a30e40f1891c97a71c1c3db8c6892031aec62349578ebe1aec61b48e990b62abc438886d09ca125c4744c1590e221b442d8aaf182a278c4f28a3318d228dc2238267106130561338b3497870ffc1a28c688fc722d445987e293ab22d445989b696f7220c4428b7a977b23ac41dcc8f190f321c5774a8d90ba323c42a888b15c22a344b48953186622da430c7dd17c6290c5004ca58f5622d44598ca4984f24f43c38c269527266c0c98a92927b24f445c895310c220ec6448bbd14ee27545e1841d182a255c4808a5317a6275450d885d06162b1c554888517d22a5c468892e97a7124c51c4c15952e21741858ac7143627545f48aa9110a3054468892e982b24f460a876915dd30565de8a7710c2322441d890316c12756430893d119e2ef453b8c89107622e44a989d512ae2bbc3b4890316c1275643089d5182a2f4c5de4c15919e2ef453b8861191220ec4818a38977b2a5c49e8861191220ec45c885d06162b1c566848912a6003c2b38bbd0ace2a5c4308a1b10ba0c2c5638c150ace003c49e8861191220ec45c895311a6233c4ea8bf7189e255c496892b166e240c09389c514ca2d8260acaa9145a1eac4ed8c150a160d6455f4bbd9786234c46789d517ee23046278957125a24ac5b18b37120609744e28bbd1142227c5144bc3952e218450d885d06162b1c5548a2d0f56276c60a850b06b22afa54bc861143624f4644885d06162b1c54b8c4f19262f0c5f38c2115dd2a5e4308a1b152e24f4644883b1172254c4ab8a2104ce2182510cc150ace001c5858a7715562f0c4678a2117ed2f4e46788611202322441d8a7717a62d844f1891109260a445298bf1083a23e459b4a21925a2be25e1c86114362a5c41d885d06162b1c5548c9317862f9a627c86113aa322441d89e3189e24f4577886113c6240448888cf191220ec47c8b6114ee2882627cb370ace107453b8a530926313a60ac93d10c2322441d88b912a62cd441889e31829218650d88611582270c516486190c2286c42e830b158e24d45f3871519252186430810f07ee24f445c8953163622a45674935927a22e44a983f7163624d44ab89d711261da45774893927a319446688b912a62c844498a1b145621741858ac714da29fc12e871516c62fa43bf85d9157e2c5449c4c65927a2e42430c8930f560fdc49e88b912a62c6c49a8a3310c231943fd8a95159d319644987ab143628ac42e830b158e2b3424487df18ca2e944c18bab10421fbc49e8c6707ee22e44a98b1b11261eac5d2898710ba0c2c3ef8a2b18ca260c5d58821174e2dcc57281ad110a220c46686eb13ae31344d98b530fe20a84471856916162e6c5238b9f0ca6032450847ef97ce30a42828c92974f286c56089c314592e9649e8c6707ee22e44a98b1b126a28cc5d28ba711261eac3f78b27189a26cc5a985070fe21c5449e88ff1172254c5908a1b10ba0c2c5638c9317d22f9c49c89d70542176463d4c4d927a22e44a98b211126286c42e830b158e31345778715192628b45f38abf0efe2b0a57fcac716e62afc572877f15fd224e1fb893d1172254c58d893514362aa4449893d1172254c4ab89d1187a233c49e8aef0ed207dc4818b6104ba29fc4f78bea9127224c5b9885d061624f46338ac7159a122445c894111f623943f883f712a624d451989ab0ff62184454810f183a1f3c57287df14562a945f28b71152a2db40a68a050da22ebc5ef884115362afc64c895715de1da44d28833135231944f786bd0fe62e5c3618a6f17562d745d68c1113fe180c4a18a230b822a0c1d38b4706ca02945db8bf917b129be40f84b514dd22a63fd89a5108220cc1fb893d1172254c49a8a33135621844d48a2b10ba0c2c5638acd091225045528be516e21f7c454896b16da1fb43f78b2918222e3a54dc7fb134a28ac42e830b158e2b342448941154a2f945b887df16a60d640878a9a926b24f445c885d06162b1c49a8981191a1fec5918abf127a2bbc64687fb143a286c42e830b158e22e44a98a4110ba0c2c64687fb127a2bbc5638acd091225044a38c3d119e323450e89d1184227bc5f5494795be251a520caa919262f9c46683e10cb629d45908c219202277c6104b2394362b045168b2314812d2632d8a74991b323442f8ace991b24f445c8935130221741858ac7191a30f45a48acb16e62afc64c89f315ca27ac480811109b620724f9c9f3127a319c4d788e50fe21f3c60e4b4993e62a54567481d989e29dc6044c8d93e6286c55487ab152a2b3a63ec8cf151229fc12e88da9387296c54c8946948324f448089df14362b044498a2d119e30f452049f3927a24044ef8a1b1172254c59089f31582224c51688cf138629044f98a1b14562e5c63e4a4194c22bbc32d81f71481270e50d89d3145927ce087893d117224d44c08a1b10ba0c2c5638acd157e27cc4e188a913a62a7464649f3927a22e449a898110ba0c2c5638abf0efe32644a98b21120227cc63d8c4f04ba29fc40e49c3938624f43bf88b912a62c844808a1b10ba0c2c56389d319262f9c5a4845907162ba240ec8cf127a1714311881d13de2faa63dca1b10ba0c2c5638aa919262f9c4668c7a93e724f464c88b912a62c8450d885d06162b1c56689ef0e2a2aa454e8be9110a296c54c892f13e6))) (q (q (ReplayFast.packedGroup 6 0x320c4ab8833100a1fb441548659892290c5f18855191e0c2c563885b155e30b44c88c3113462f0c43a8aa517ca2dc456782c1022621944318b3d1786312446c8ac114862f8c42d8aaf132230c44d1887510aa323c1858ac7159e0b04432886314622f0c62488d91582216c55789911862268c42a8c8f06162b3c3c38a070c521dfc4d389f91806289c58284590d72318458987ab02462d044c3824f15fe31a2518cabf0b620fac56f8a3113ae289c64a863f16092cf659e8825144e275c64a863f1609209656f883312d620144124c9584ba116453f8a6d18c1269e6248a4317c6216c55789911862268c4d38bc310aa2b3c5c6883313162a243d58c610ad1312643a8c4914023254421893a992b27e442d8aaf132230c44d18855159e1e1c601885b155e26446188a271892325450087e51056268c5e18855191e0c2c5638875154a2b3c3c3811317fa209c5138c4914022a643d58bc310aa323c1858ac7159a122441781930d3e29c4481863f105a320c4b3482d939a216c55789911862268c42a8acf0f0e20b45138c49192a2dcc50087e510562f0c43a8c8f06162b1c264811310ca219c56f883312d61fdc4c48a1d0b622b6c51c8abf150609743148037156e27bc5a5482798a2209c64a87e51056320c513898514fe097431f8b04930b2154647830b158e2a2446b8abf08be24e2413cadf106625ac4138985187e28742d881ad157e1dfc58284590d7229dc523847516262154647830b158e2afc5b98acf11da08ac55c8b5f178e16bc59f495790ea21545678113143a320c4b58ade960b240c51c496792ce28e2624c9a710b62abc4c88c3113462154567898b0fda2e325b7c06116dd320e0fb82a118d12f0e42d8aaf132230c442a8acf1786269c4d18c8310ea2a946248a4310ea2a9440586bb160931263af8c489907320c4ab898b1305255e3f288cd10aa323c1858ac7159a122443a87ab105623ec46881a71271320e42d8aaf132230c44d1885510ea2a9456787871906216c55789911862268c4d38855159e262c3f68b8c9907280462888d11276320c49c4bc390aa323c1858ac719262fa45e18a991402262c42d8aaf132230c442a8acf134a255c54c880b147a2214468892e92af255c5814bc3919a2f9a4abc84d1307260c5c64bed8dd6196c5f64bff97fe300a4c8c9910fda255a51ecbe3147a314a4c8c957132220144158bc310aa323c1858ac7159a12244308a9910d229c2630c855191e0c2c5638acd0912303c43a8aa518c22e744578c6c90d32154567852110d221943f98b3a905721d45528be516e22154647830b158e20aa5e1cbc30fba279c6528875154a255c61f8a8f102a20145f28b7110aa323c1858af116e62b944c38b6d10c22b1c566848917a623ec4c88acf0f0e289c4748c3b108e2ffc63947dd8fba099c4e78b35106227944f8482b96da30b46204bff90562ffa5e9c267139e216c5e98b310ad230e45c14b3197a632944ab880510ea2a945f28b7110aa323c1858ac7159a122446b89e7187e2cc465287dd139e255c4c8880510ea2a945f28b7110aa323c1858acf0f0e30fc547881515e22dcc572898716da305443088e91276320c61d4b31951e24e44108c6d181e2cc261cc5a10bf22472598c8af154f2a9c4b249e78fba099c4e789571312216c4f38b31166a30e45a882290d562e041238b17123e2d32652c9570fda1eaa3eec00712ae1f743f68c5e8fbb159c5858855191e0c2c5638acd091221d455287dd0f56275462d8af118da329464d88fa994b1f740d384b519492cc64f38267139e2d4459889f18c1231a261fc80510ea2a945f28b7110aa323c185880f130626145b68ae510c22dcc61f8a9896230c945884c1b97c6290c4f88c1a98772154647830b158e2b3454e8be913e230ea59dc7f51675329643a8aa517ca2dc4652887297072c2c53f8b8292af099c3af89569707159c5c1495790ea2a944ab8c29148631b45f1845b106530a66148aed12ae116c4198c5313b606943ff8938906721d442a8c8f06162b1c54c8adf1066324a614c95710aa323c1858ac7159a12246238c29153220cc41c895710aa323c1858ac7159a12246148201120224e2419c83310aa2b3c4d389a11719240649781a704c629125c1c85b166a20c44f180df1705255e5e989bd13b6255c5b9885b10aa323c18589010fc6310445389010fc628046208aed17a6276c4ab8875154a2154647830b158e286c42a8acf13f22e2250dcc5114362f4c4fe89db10aa323c1858ac7159a1224438886d10b62abc4f18a33124e28da50dca1b11ae24e46378a9917a6276c42a8c8f06162b1c566848910ea2b3c29088690f222a245488bed119229c44fd8c931276266c0068b3898df117c55f48a795ca279c4dd8c9b0ad22c2c2b38b3516a230e448e89df123e229c1238c6e99372f4c42a8c8f06162b1c46b893908be2afc4668a888fc724043d58bd313b6216c43a8aa518da1f8c531815f1936278c4f28b8318d2111c5544c9b90b62cd461c81e31705240643a8aa512021aec636490192022a644ab89ef13162f4c4ed8855191e0c2c5638acd0912216c5678715096a324c49c89a7171a141c4cd8abf193629c2627c855159e08844338863002617245b44a97888e2aa611c883099372a442b48b0b1436159c4f189e5123a31a411c8c9a9523) (ReplayFast.packedGroup 6 0x28fc4b1897497332e645494c77973231da43acbbd10e92ffe5cc8bfe92fb22944be49639732258a41acb991069297e5cc8a5e90d72ef4435485d972a2172446c88d10b9304e609885c92f725ec42e488b9116217264fcc9f10b931e65de8c7892df2ef44b74c6b973231aa63acc7510b92bee5de8afa94772ef451d4b7395ca2dca5c0cbbd170124765de891c97472ef45d14bd5977a2f52478cbbd11e12b0655f8ac095472ef45514abd977a2af2590cb2116d125ae644896a98072e646014a7b914a29ea5f4cbbd17d2235432a4c2b985630d2643cc87191d28965de885d144a21d4624801f13552dce5b98ac1958228b42828ac1145a116c61b4ac195822c3c6298b990fd229a456088d9188625944fc8a35184e2a1c4508939108a2c3c4e48bfd1342298409e89bd119a27742b48a5c98a7314c52d8a989143069445048bd919e240c51c88bd04b928d65608a349143097c61b49c98d3e2722615c811102e30aa43ec87d191d27764ee8c17120622824c7c9e50a8e263a429cc49146d2d065a088529643088442e4b4186f221725ccc78710b93226089885c914b162442e48a3914622945a5493d91822fda42ec85d06162b1c5668489128224f46448b99168209744818b210c7e28e4632895a9913322449e885d06162b1c566848912822a945f28b7114561f7c49d8a8510c2296c5b68ac1193221741858ac7159a12244a0893d12762f8c52188d11201326664c8359157d32665a0825d120632640888a3899132d041b2885d06162b1c566848912822a945f28b71127a28ac3ef83f7144e322461e8b1b0ff6269449d8a8510c22f8c60d8a5b19262db452188851582211c1ac892f16e627bc55f81a519322cbc50a8c4b17fd2d065a0885d06162b1c5668489128224f449d8c1a917b2214441850508b622f25a0c88511061d7c35d88bc9123254c6474a9390922a4a50aca15061604444488b4115ca18445414bbd8ebe2ef435d8c46977b2ef41858ac7159a12244a0893b153228a45de830b158e2b342448a0b14e22d0c52d8ac1157e23345838887192610ec3cd8c7c94532ef41858ac715322b34244894115be28a4473845b18d9239e47389fb139a21045a18bbd06162b1c52d8ac1157e244c48b8b670226243c485890911d6324c4d08ab3143a24dc535850b16a2159c0038bcf17662ee45fd852716b223045f94a2994e228a44b089f9184d25861008c9294532ef41858ac7159a122435d875f1451221e489891716ce1e1c443896294172d0c5de830b158e296c5608abf141623345834a0b919a2d0c5de830b158e296c5608abf14161aec4b08acd09122504552875f10e6284c38a8c929417275c09e8a0b14aa21524b0cb43177a0c2c5638a5b15822afc489891716ce1e1c4658b070402324c42189f912c12c1e3c889d712162424285869716a22c1c5f54901920224e2636cbbd06162b1c566848912822a94100850518da21cc0d382631881239e4208a5b1582244c48b8b670226239c4e68b43177a0c2c5638a5b15822afc48589090a1625344e6890f1216159c0038bb31772253c42a8b5713aa316c452890d04022ef41858ac7159a12244a08aa518da24ba486c9d5122e2fca4a6c94d00fa2d42473ca6b134a239c128896b135a09445a18bbd06162b1c55f8b731226245c5b38909121a25ec609888d15ca317c50289bb0d862d3a42ac90f1216149c5ab4b439226245c5b38b4304ce29ac44588e69687244c48b8b67168629ac44588e69427244c48b8a6b16ce1e1c4438c779346212463b8bff14252d0e5a187ab177a0c2c56389db096a21542b3800718b6275462f8acd09122504552845f10e52156485890916a201f44a64b438a0e2ef41858ac7159a12244a08aa5127f1aec49f48879226245c5358b43110d216e5388c930652309a43ac93d0f0e2a8c55e8a5f146d312648889171475201e481851d1471254e403895290d72fa44354887910e254a4b0c96112a523be477895294d729ac4a94b219642254a57dcbe915f528ee5f48a3a90af2fa442b4aa397d22a8a5c9cbe917252c6e58d8952957b2fa455e4ae193c6241c1c58c0898ef268c4248c02935712e44d58c76914322845d04c3392a630cc5708969116d31665f48c5892a72fa42aa895296cf2d9c5f4cbe9189221d4552845b040214144394be993de2fa442d887510aa323c1858ac7159a122455288b115e220ac0d388fb10c22a6452d8ac108be2afc4718a7f04ba31244648c69117231e40888b0491c731244648c6911c52a0e1fc8a8295e32fa443a8af118922154647830b158e2b3424489ef0a0e098c55f88fb119231a44718a7f04ba312445c885b18f204445824be98f56098c2838be91892216c42a8c8f06162b1c43a89d30ffe314c54c8adf14b623245608abf12de116c5bd4be98a0a312642a8c8f06162b1c6248c9317d22a6450087ed10aa323c1858ac710b62abc6248be919262a645008a2d16e62b3454e8bc3132230c45678997134a267c5f38a8712be202c5978a6707b21bac09e894b1616194c6278ae5137606b45a5495f90aa323c1858ac71892324c54c8be30ebe257a567c855159e323c1858ac71892324c54c8be317d228044c58b8d109a1d7c4af4c69828a008c6344c499892290c5f1887510ca210c49d48659892290c5f1885b155e264461889a310ca)) (q (ReplayFast.packedGroup 6 0x29fc12e8806963b077446589d9163a29b447b87b717d12e7e56684891282311a53acabd1282311c577865b03ee07744658a7514fe09744034883928224ea442c88511062b342448569057e2e7c5d18a8113f222fc4608c27188a29c258ec885110615a40d28b9e94a3232c4ec8a510d2e0e6c58e8a6c990b2b342448c85157a25046238aef03ee2af457789d717da29fc12e88cd120630845b0876914d52dee566848912822a945bd887316ea2c2c6138bb514e13216642890516fa2b02482c7ab159a122435d8aad0a0e24e25bec9d916fa1a5c4ec89050a162c7c4ed4b7d96f62df4585898f154223c24edcba3026e10744ed4b1f87c22fb41278b1e93b71bac1ec89da990b2b342448941188d276e4ed850b0d2e3212482c90513ca276c285854709a6231a457cacd0912250449d47e18fc222ba54cca99158e216a649cac719262a625b9cbbd16e52b365638acc988f2b7c6234ac1958e2b024bbc9770fc22db2538ca71153124ee49d8c46970b25dc3f08b84991f2b1c6238acd0912250456f4c458c1201745aa493d801e2dec4e888c9127923fe4e888fe8fc32b1c3f0497792ee2b1e5638bbd8616311c5de8c45191e25e4244894110822b7a647cbbd191e2ac45318c2b188e298c5de8c8f15be25042448acd190e18a45228111120623bc3d5824f192209ac0528abb14722d9456e88cf0ed228fc44889af162227ac5804c9193de3242615cc2b177628bc12e8c331545298e6238a63177a323c5588adf0c5229144528c57145e2a8c619825d0d722aec55b8a4b16262b7453b88d104020a0c4ba8c91113227344514a77988e323c5de8add14c62ac462b8a2f154630cc53b8b7b15be2f9438a8a3e9867311c6478c87148a044448188a511de30cc5de8a3916ca233c3b48835146d298e6238bbd191e2ac456f8a450222240c45288ef1866208456e8a63188e323c5de8add15be25042448acd190e18a45228111120623bc3d5824f13de32440528abb14722d944678769147e22444d78a591601298e6158a63151e28bc12e8a251472233c51f4c8f991e321c5228111120622944778c33134a0944420894109122b344bd8c13135a2c0451c8b65107e1da44b58891136e27ac604c4db181126b635c8b13114a30cc6478251135a18a45228111111a28144f78b449083311c55288a51866210449d49af914a30cc4d7884f145e22dc43a8c4910ba24ca5f2cbe516e2204c4528c33185622bc5178c4918ed229613388a5120623bc6438c8f14f22a4c47c8a7715a92b4e1c88ad2963b2c745be4ad386522a3a5dec8cd177a23bc569825d14fe26f442888cd177a23bc569825d14fe27644f78bea90a321444f78b49190d214654c885114b6311441d8979153a30cc4d18843091225045528c2b145e31245128bff151d26f66238c45107625e42448941127520ee41d89bd119a22aa4baca3f189225d24dec8cd120623bc4de856914fe305c12e8b611472049c5d08c8713be1da448e485190a2241c4888c8713a223244778bbd1842202453683f511fa2d8412e8aab1772298c5fa8bf690a3224464389d1119223bc4818bbd0ed22d8412e8a7f13de23da427c84f10a2261c0098b2094f7114c53d4c5194b62a623f0c7e1159a12223f0c81312822a92409c8130fc22034628481f903e25124bbcc2d12ed21065f28b71134a21046478c1304a21eac407896b17dd23be4778afb145d311662288ef10d5311662288a510013116622894109122b344088195126228345b1890314ee11d422c8c59188a25042448acd102206544988b5b17021adc631857516de2a325b1cb63014e321a5b7c9ed16dd31664088c45128212245668b01191e08fc4bd48119022316443c887d100222944358903116e25a43b48ad50d722b9c1338a9698b3204445b8c59191e25a442c880113c622944358903140e18fc606838b11e62b845d888c3179a29dc5e88af315aa282447c861f13c229e2400cc331116323a435ca2f10d630cc4458c8e9023204440084191682217c64748119022205c4ac881b103222c45b68b19076a2ac2458c8b1151a321c4668b2b18ba22c454688cd13b2321c53f89ef11ed317612e8c5d125a15a262ec8cd0e0e317447e8af8916321646474c45988a2a9458c88b712d2311c6228aa517ca2dc43d588b1101e2db44b88897102a27646228aa517ca2dc43d588b1101e2db458c8903145e23344358b3513c6117c44888af0a3a22224b8c3b515bd225e1338814988b311c40a835915be23346438b2b188a15a453f825d12593116623881506b22b7c4668bbd13b627bc5f548159866222c647480f901e20546284bef91622db247bcbeb11ee2fba5bec883110a2df240fc81f0d76311244cc899112e25c2451c8a316f22df444a89b916952c7e58f8c90966b229459a8567083a29dc4968c8695332a64623c75f0d76311a45ac9ad133922be45788b511662a9a457c873115e22b45534c9f9362327a53cc63f120619444528a791062254c20e838b14a522961a28c86965716842fc8890925b0d144818a3916c2124c3b48a53123929162da8c86933b0b2c44648ff919e0a8447f899d0ad22c2c53f8a45001e09745fb8b61125a2cac48e4bbd83ee321a522c12f00ea247241dc145107526de3d58055148a26da624cc3310ea007c6244a93990e2b84223889092eb) (q (ReplayFast.packedGroup 5 0x94452f886f17fe007c5c9486f90de2b32609c8af188e2b34423893f134a304c4aa886f15462ffa566cacd192631441008a9c9927324c49c8c47103e069c131897699271eac623893f18260d646498ac10222255463c88bd0b6a19945f44c47896a311c421893f18fa280c566848918ee289c5518aef1722306445789411511306660c888b158131de63e8c771276210c49f87ab116a287462389ef18fa2b34244896314e2272c35d8b7a98ef31dc49c4c47959a12244a08c469087210c63e4aa3803e050c5514843908622ba49dcacd0912250449d4843927e210c4d18aa5127e297c00f8aa312a92a965ff886e98ef24fc566848918ee2504552486f927e21bc42b8955144a2e1263ecc7d191e324c3cd88c9127e222c56088ab14fe097446d4aa390a62a8a63ecacd18fa324c56684891282311c47f89d111922b342448941154a24f458588f7119225ba47bcac111ee141c3d548f78dd623dc61188d317aa26fc44f845b10e531f66288c8f153a1e6c40f8c7d15821fc410089388fe3117c283897698fb10ec63e48ff91fe1fc463c8c6692df27444b7893c927f22bc566848912822a9449f84b5157a207c38a8a99139a207c49c8b99034e25da5ccc93910422e6249fcacd091225045528abd0f56098c49f48219042098c4394b9390ae21bc5c94abd896a207c5668715157a314454e89d9144e24e4566848912822a94457884915a6300c4cb8c6b0ffa2a3c0c28c74957b276455e87151196324c56684891282289c49d896314e2275c09e8527119a0afc54089210de629aa490c921124a2d52466c8cd1295232e6498a27159a12244a0893b12c629c409e88cb123a15a2465c8cd129524762d085f912392af656684891282311a4eccc8f13b22af40c588cb11ae29fc12e8806957b2af45c88c8f1196220c53f825d100d220e46b8c8e93b3323c4ec8abd17222b3424489410e2a220c64788af15132a9440f8a8913962a624ecc883191e27644574939903e2b342448939155a303c5b549d993b2207c566871518a22a742448ba30d2e2b043f0894115492e8e4ec881f159a314454e848912822a9454c87e115822e8c64e845911b52e8e46688db04ba116453f8ba307ea2022544c81f159a314454e8aa50fc22b0446688db04ba29fc54447fd8ffa210c4be8a8f0ffe0ca453d89768fc31f840f7845f0ffa25f44bb8b998ffe2a3a54ccacd18a22a7424487e114e22a645cc8a8e91072b342448883190a1c54566848914ea1eac5cf89d9119607745288ac1163a216464989f9110a29b447b8a1d17aa25ec4ce8c9f16e6266451d8907181127e64ec89f90e0e2bba4fcc8cb14da) (ReplayFast.packedGroup 0 0x3af88af127e311c5668847134a207c609897712d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040200002000040040060200000000000440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040200002000040040060200000000000440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [9,34,58,66,77,102,106,153,161,162,174,186,205,225,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b76,b80,b81,b87,b93,b102,b112,b117,b120]) rfl
