import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 66528037642341)) (leaf 4210987)) (.fork (leaf 56548065) (leaf 4374825))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 58384705)) (leaf 74225826193411)) (.fork (leaf 4227417) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 123708011454617)) (leaf 110512261111943)) (.fork (leaf 1049843277800734667185862017064) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 139104664330421) (leaf 123705863905425)) (.fork (leaf 1059748007188411278803332268172) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 92919001325703)) (leaf 4587989)) (.fork (leaf 42686259806) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 51809779796) (leaf 33538661785629)) (leaf 4506085)) (.fork (leaf 123709085196433) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1010224360840251973481320742936)) (leaf 131407143362735)) (.fork (leaf 66527500738601) (leaf 476665144109))) (.fork (.fork (leaf 4407791) (leaf 62129722466349)) (.fork (leaf 141304358772929) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 56564451)) (leaf 965653078595662189055595044870)) (.fork (leaf 4571573) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 470893077275) (leaf 51129505521691)) (leaf 136903762026697)) (.fork (leaf 136901614297269) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 138005018534011)) (leaf 105015105904687)) (.fork (leaf 141304358969569) (leaf 4555189))) (.fork (.fork (leaf 122) (leaf 742796666782183246296282071052)) (.fork (leaf 56531679) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 127005338443943)) (leaf 4325661)) (.fork (leaf 4473267) (leaf 4456897))) (.fork (.fork (.fork (leaf 54352341) (leaf 95115071037483)) (leaf 5218911)) (.fork (leaf 4325725) (leaf 141303956283609)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4440525)) (leaf 91819355463811)) (.fork (leaf 123709085556881) (leaf 17044242358287))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 69827109511255)) (.fork (leaf 645) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 21 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 22541666164743)) (leaf 70926889607285)) (.fork (leaf 136905775554777) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 110512261243017)) (leaf 1084509830362490931463398277174)) (.fork (leaf 11545476112387) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 64328745918563)) (leaf 4473241)) (.fork (leaf 117111747322053) (leaf 58384657))) (.fork (.fork (leaf 17044108140551) (leaf 48185458718)) (.fork (leaf 437603017411) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 16084304263614980227)) (leaf 35737953542169)) (.fork (leaf 4473239) (leaf 4260175))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 138003542139035)) (leaf 35736342700049)) (.fork (leaf 841863304062539150880236142612) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 58039191)) (leaf 250)) (.fork (leaf 132503030833297) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 35738356211743) (leaf 4211015)) (.fork (leaf 99517413531813) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4440571)) (leaf 45501833335)) (.fork (leaf 851768033450251791294590943256) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 54696447) (leaf 127005338427527)) (leaf 4522465)) (.fork (leaf 861672762837928402911926845516) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 35736342732825)) (leaf 653)) (.fork (leaf 136905775308983) (leaf 120406925860891))) (.fork (.fork (leaf 49796268086) (leaf 53002939)) (.fork (leaf 24740152582149) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 136904835915945)) (leaf 58384685)) (.fork (leaf 64328477483107) (leaf 70925010083873))) (.fork (.fork (leaf 128108608430249) (leaf 70927023808625)) (.fork (leaf 4432411) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 120406926254107)) (leaf 56138415)) (.fork (leaf 52212482138) (leaf 4243755))) (.fork (.fork (leaf 22541129293831) (leaf 4473289)) (.fork (leaf 99509627953173) (leaf 4489633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 66524279136309)) (leaf 58384717)) (.fork (leaf 7194383321030331514884) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4424189) (leaf 70927023824991)) (leaf 118211393167559)) (.fork (leaf 445388595929) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 112706183602251)) (leaf 469282267927)) (.fork (leaf 140204578660475) (leaf 4342033))) (.fork (.fork (leaf 52228882915343) (leaf 4538755)) (.fork (leaf 455456154355) (leaf 119311441666247))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 469148033815)) (leaf 55646835)) (.fork (leaf 4489679) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 42145980485) (leaf 473711993635)) (leaf 41877512257)) (.fork (leaf 4424105) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 46173003905)) (leaf 1109271653573455062324326301760)) (.fork (leaf 128106594902153) (leaf 43354087511))) (.fork (.fork (leaf 18143082831881) (leaf 681)) (.fork (leaf 139100905971885) (leaf 4276489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 16 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 70926084087889)) (leaf 57088803)) (.fork (leaf 53205321) (leaf 56498907))) (.fork (.fork (.fork (leaf 56679153) (leaf 1105924)) (leaf 14844816416771)) (.fork (leaf 4211023) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 69825364418639)) (leaf 70927023743073)) (.fork (leaf 45636067449) (leaf 53328528777233))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 69825498701855)) (.fork (leaf 72019286728707) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 96211495673871)) (leaf 46843117578)) (.fork (leaf 34636696870935) (leaf 451160662759))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4473257)) (leaf 96218610196615)) (.fork (leaf 70926084153425) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 22541666164741)) (leaf 70926889394241)) (.fork (leaf 47834326425623) (leaf 141300197744801))) (.fork (.fork (leaf 31339772813353) (leaf 68725987057741)) (.fork (leaf 827006209981051255601953816590) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 107212249784323)) (leaf 134702322458677)) (.fork (leaf 4292909) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4571567)) (leaf 1138976170883411369896696709196)) (.fork (leaf 85214097530891) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1247920940039705221737177874552)) (leaf 445254361817)) (.fork (leaf 53008689) (leaf 4440549))) (.fork (.fork (leaf 4374827) (leaf 4276563)) (.fork (leaf 123709622493385) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 2163392811492445440261135065858036871672676356)) (leaf 106114751766673)) (.fork (leaf 4587981) (leaf 39192829977))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 55531042086981)) (leaf 35737416605713)) (.fork (leaf 55530505150469) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 119311441272983)) (leaf 4571537)) (.fork (leaf 4456905) (leaf 51132995575837))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 43085619283)) (.fork (leaf 54494462076) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 454113813233)) (leaf 136905775440087)) (.fork (leaf 1010214688548219814063071363096) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 85218258296859)) (leaf 72018749874179)) (.fork (leaf 30238247673863) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 12644987756547)) (leaf 134705544077493)) (.fork (leaf 96214716899371) (leaf 54319569))) (.fork (.fork (leaf 134702591025205) (leaf 8246941245443)) (.fork (leaf 35736342732817) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 85221748859011)) (leaf 51944013910)) (.fork (leaf 54909465) (leaf 13745036271623))) (.fork (.fork (leaf 43756789853) (leaf 43488321625)) (.fork (leaf 665) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 125909316690019)) (leaf 69823350956087)) (.fork (leaf 437334549187) (leaf 226))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 47245819920)) (.fork (leaf 1015176725534081272640691126410) (leaf 846815668756377456688769843222))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 127008828350631)) (leaf 48934106603603)) (.fork (leaf 1104319288916514748262704726078) (leaf 58384695))) (.fork (.fork (.fork (leaf 475054334761) (leaf 141304224768237)) (leaf 846815668756404478836625424406)) (.fork (leaf 4538777) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4563499)) (leaf 67627683438675)) (.fork (leaf 44) (leaf 139104127590573))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 38655893521)) (.fork (leaf 69827243729007) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 130306155323469)) (leaf 62129454227497)) (.fork (leaf 113811198697607) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 55450203) (leaf 30239724199943)) (leaf 55433817)) (.fork (leaf 935920755438411884356153589818) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 106115557138605)) (leaf 56892171)) (.fork (leaf 641) (leaf 55810695))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1010224360840251973481186525208)) (.fork (leaf 68726792233005) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4538849)) (leaf 35736342749201)) (.fork (leaf 767577834835412069279418597398) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 56515293)) (leaf 139104127393965)) (.fork (leaf 112711552868493) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 452905706219)) (leaf 140204578889919)) (.fork (leaf 4407767) (leaf 84122371432583))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 117110136316053)) (.fork (leaf 4424161) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 105015105904783)) (leaf 4407743)) (.fork (leaf 575) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 841863304062557166928214392852)) (leaf 62128917192781)) (.fork (leaf 4276533) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 138005287166179)) (leaf 112707257376845)) (.fork (leaf 58384693) (leaf 4407707))) (.fork (.fork (leaf 55614063) (leaf 138005152948451)) (.fork (leaf 29140078370853) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 67626072694811)) (leaf 98416693764227)) (.fork (leaf 130303739125805) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 455724622579) (leaf 112713163448397)) (leaf 31339772813337)) (.fork (leaf 122609976533143) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 55040553)) (leaf 140200686117039)) (.fork (leaf 1079557465668652625655670014100) (leaf 4243757))) (.fork (.fork (leaf 48453926946) (leaf 55024167)) (.fork (leaf 68727329169461) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 673482905652448238364382052364)) (leaf 1138976170883411369896697167948)) (.fork (leaf 647) (leaf 57826173))) (.fork (.fork (.fork (leaf 4407727) (leaf 4489665)) (leaf 1064700371882249584611865968782)) (.fork (leaf 47830836371463) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4211031)) (leaf 4596271)) (.fork (leaf 136904298930329) (leaf 22541666230281))) (.fork (.fork (leaf 4424097) (leaf 1005262323854377006304043515926)) (.fork (leaf 4301323) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 114912724066501)) (leaf 443509318355)) (.fork (leaf 62125695672361) (leaf 54483429))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53332287348761)) (leaf 4301323)) (.fork (leaf 101716972740661) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 112707257475149)) (leaf 111610833232003)) (.fork (leaf 4235779) (leaf 56335047))) (.fork (.fork (leaf 4506083) (leaf 4227441)) (.fork (leaf 615) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4571575)) (leaf 4522491)) (.fork (leaf 127008828317795) (leaf 64328208916533))) (.fork (.fork (leaf 106115288719541) (leaf 136904835915977)) (.fork (leaf 85214231748619) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 29139004465157)) (leaf 136901614280857)) (.fork (leaf 631) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 123709622493337) (leaf 46732801155093)) (.fork (leaf 52229017165851) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 438945358537)) (leaf 140204578857083)) (.fork (leaf 54663675) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4538837) (leaf 118207768879239)) (leaf 135805190037671)) (.fork (leaf 100617059360903) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 56875785)) (leaf 141304224555201)) (.fork (leaf 70926889607261) (leaf 54548973))) (.fork (.fork (leaf 140203773452463) (leaf 56859399)) (.fork (leaf 35737953558581) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 136903762043093)) (leaf 1084509830362490931464203714614)) (.fork (leaf 58203051) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 435992208065) (leaf 585)) (leaf 110510650499207)) (.fork (leaf 130) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 123710025113807)) (leaf 4456953)) (.fork (leaf 57613155) (leaf 440556167885))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4522493)) (.fork (leaf 54303183) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 72019286745091)) (leaf 56171187)) (.fork (leaf 469013799703) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4227393) (leaf 54499815)) (leaf 46440415236)) (.fork (leaf 473577759523) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 34638307581975)) (leaf 55958169)) (.fork (leaf 443643552467) (leaf 57252663))) (.fork (.fork (leaf 4571585) (leaf 139103053717709)) (.fork (leaf 4424165) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 891386950410702958152473182248)) (leaf 4588001)) (.fork (leaf 464852542219) (leaf 4522489))) (.fork (.fork (leaf 131404458746027) (leaf 96218744414255)) (.fork (leaf 57039645) (leaf 55466589)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4465183)) (leaf 132506789159081)) (.fork (leaf 1158785629363652716749034520660) (leaf 133606166782051))) (.fork (.fork (leaf 53565813) (leaf 4440451)) (.fork (leaf 57645927) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 15 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 123709622460617)) (leaf 40669405231)) (.fork (leaf 453979579121) (leaf 470356140827))) (.fork (.fork (.fork (leaf 53598585) (leaf 99517815234611)) (leaf 106114751766697)) (.fork (leaf 16079734143533146123) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 58384737)) (leaf 4407799)) (.fork (leaf 57105189) (leaf 55417431))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384727)) (.fork (leaf 1129071441495703231432567619656) (leaf 653673446877058986332691415044))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 70926620893241)) (leaf 136904298930377)) (.fork (leaf 106113677861009) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 56367819) (leaf 4456849)) (leaf 123709622067353)) (.fork (leaf 4506001) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 66524279119897)) (leaf 599)) (.fork (leaf 464449839883) (leaf 99513654517813))) (.fork (.fork (leaf 4440533) (leaf 53746059)) (.fork (leaf 668530540958600925356459376646) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 105015642841255)) (leaf 58006419)) (.fork (leaf 106115691372719) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4374829) (leaf 106115288703129)) (leaf 4309293)) (.fork (leaf 4227429) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 62125695688749)) (leaf 4596271)) (.fork (leaf 693292364427837485998026178580) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 138003407790235) (leaf 141304358969537)) (.fork (leaf 39033266823171) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 827006209981051255601953849414)) (leaf 454248047345)) (.fork (leaf 137997233119323) (leaf 4276531))) (.fork (.fork (leaf 94018647187587) (leaf 440690401997)) (.fork (leaf 141302345244833) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 737863646672391243276268879882)) (leaf 4456865)) (.fork (leaf 68727597867061) (leaf 4473299))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 133606032564323)) (.fork (leaf 46732801122309) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 53286355050)) (leaf 137997233119347)) (.fork (leaf 4374801) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4522401) (leaf 130304812884013)) (leaf 4440493)) (.fork (leaf 76425118900227) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 577)) (leaf 436126442177)) (.fork (leaf 58384725) (leaf 62129856700463))) (.fork (.fork (leaf 123708011454609) (leaf 68725718491165)) (.fork (leaf 4424149) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 53221707)) (leaf 127008023060679)) (.fork (leaf 70927023349823) (leaf 4227433))) (.fork (.fork (.fork (leaf 4588005) (leaf 53975463)) (leaf 4522389)) (.fork (leaf 55073325) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 26940249612297)) (leaf 4571547)) (.fork (leaf 53823291506) (leaf 54628696190))) (.fork (.fork (leaf 57056031) (leaf 1208304440598833875863278518376)) (.fork (leaf 35737416605737) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 46574649350)) (leaf 52822711)) (.fork (leaf 623) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1129071441495734758279226654792)) (leaf 4227357)) (.fork (leaf 655) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 125908377215173)) (leaf 66526426882133)) (.fork (leaf 35737416622125) (leaf 41743278143))) (.fork (.fork (leaf 4571561) (leaf 125907840344261)) (.fork (leaf 80814775779332) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 58219437)) (leaf 136904835801289)) (.fork (leaf 68725718556701) (leaf 4243813))) (.fork (.fork (.fork (leaf 4587983) (leaf 140204577906811)) (leaf 54335955)) (.fork (leaf 593) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 61029271330831)) (leaf 18144022437905)) (.fork (leaf 137997098901619) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 135805190037703) (leaf 61028197523471)) (.fork (leaf 53778831) (leaf 44531361898505))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 97318390276241)) (leaf 124808194449539)) (.fork (leaf 58384665) (leaf 42414448713))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 437468783299)) (leaf 5218380)) (.fork (leaf 140204578824383) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 990414902064898750246649167888)) (leaf 461765157637)) (.fork (leaf 50601672770) (leaf 95119232573485))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 990414902064898750246649135120)) (.fork (leaf 121509793341517) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 461630923525)) (leaf 439079592649)) (.fork (leaf 70925010313297) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 57285435) (leaf 56924943)) (leaf 57269049)) (.fork (leaf 140204713140347) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4268551)) (leaf 4325755)) (.fork (leaf 53332555767837) (leaf 139104933028021))) (.fork (.fork (leaf 4588021) (leaf 4506087)) (.fork (leaf 58186665) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 23 9 (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4358445)) (leaf 123710025179297)) (.fork (leaf 141304224751841) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 4260137) (leaf 7129)) (leaf 54680061)) (.fork (leaf 583) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4260209)) (leaf 4456927)) (.fork (leaf 58022805) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 55531042021381) (leaf 18143888220177)) (.fork (leaf 4522421) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4538775)) (leaf 130304007577645)) (.fork (leaf 48051224604) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4571543) (leaf 15976151900248694787)) (.fork (leaf 70926889525345) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 464584073995)) (leaf 26939175854089)) (.fork (leaf 128108608643271) (leaf 4211027))) (.fork (.fork (leaf 67626206978075) (leaf 56711925)) (.fork (leaf 4497955) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 140202833862863)) (leaf 98)) (.fork (leaf 4489697) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 135805726941411)) (leaf 807196751205625974773244248070)) (.fork (leaf 931005867408065628105368862776) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4522395)) (leaf 4456879)) (.fork (leaf 4522451) (leaf 4456929))) (.fork (.fork (leaf 4440523) (leaf 4489627)) (.fork (leaf 635) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 62126769446957)) (leaf 43432789811215)) (.fork (leaf 100617059377319) (leaf 44025258081))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 103916265447477)) (leaf 767577834835439091427274276886)) (.fork (leaf 58384761) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 443777786579)) (leaf 55056939)) (.fork (leaf 52232104501263) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 136901614280873) (leaf 475322802985)) (.fork (leaf 5014110) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 58384671)) (leaf 105015105675311)) (.fork (leaf 53330676293661) (leaf 4227345))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1188490447982663666200514658400)) (leaf 125909315919971)) (.fork (leaf 1030033819615609698666218127392) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 5021876)) (leaf 85214231765019)) (.fork (leaf 69823216672815) (leaf 4334095))) (.fork (.fork (leaf 4292987) (leaf 5021748)) (.fork (leaf 4227373) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 70927023808609)) (leaf 4260161)) (.fork (leaf 4440475) (leaf 139105066262651))) (.fork (.fork (leaf 476933612333) (leaf 476799378221)) (.fork (leaf 1223161534459014884902752075886) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 53332555702301)) (leaf 85218258313243)) (.fork (leaf 4588027) (leaf 47782756376))) (.fork (.fork (leaf 140202833862871) (leaf 136903761928345)) (.fork (leaf 138005018599603) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4243741)) (leaf 53332690001951)) (.fork (leaf 51407077454) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4276569)) (leaf 470758843163)) (.fork (leaf 70926621089897) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 1049843277800703140339202981928)) (leaf 114912858317001)) (.fork (leaf 53330676293663) (leaf 4440469))) (.fork (.fork (leaf 4424185) (leaf 1247920940039705221737177612408)) (.fork (leaf 80823433846787) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 445120127705)) (leaf 53332555767885)) (.fork (leaf 136905641205941) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4456857) (leaf 4407779)) (leaf 119311441764553)) (.fork (leaf 4473315) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 643)) (leaf 452368769771)) (.fork (leaf 120406926319643) (leaf 38521659407))) (.fork (.fork (leaf 96210421899303) (leaf 66524279119913)) (.fork (leaf 4407703) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 42334217674757)) (leaf 4538785)) (.fork (leaf 461496689413) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4489723) (leaf 136904835899561)) (leaf 4407803)) (.fork (leaf 4424129) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1064700371882249584611597336622)) (leaf 473443525411)) (.fork (leaf 135804653084887) (leaf 4456911))) (.fork (.fork (leaf 40132468775) (leaf 1064700371882245078263190896686)) (.fork (leaf 114912724033613) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 30239724216359)) (leaf 131407277777123)) (.fork (leaf 4292907) (leaf 97318524526737))) (.fork (.fork (leaf 4407775) (leaf 85221614641283)) (.fork (leaf 35738356211759) (leaf 461899391749)))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 54843921)) (leaf 140204444672231)) (.fork (leaf 121509793800269) (leaf 4243797))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4358465)) (.fork (leaf 464718308107) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 20 41 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 55630449)) (leaf 1247920940039705215139034103928)) (.fork (leaf 876496006111077417330701516834) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 1158785629363652716749034913876)) (leaf 4473301)) (.fork (leaf 1188499817268455153417153937504) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4407755)) (leaf 822024830477183337389646970892)) (.fork (leaf 4276565) (leaf 463107498759))) (.fork (.fork (leaf 4571523) (leaf 99513654550581)) (.fork (leaf 52883652708) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 67627817787491)) (leaf 4407783)) (.fork (leaf 444985893593) (leaf 55990941))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1030033818471898054197563752480)) (leaf 24740957888517)) (.fork (leaf 4497955) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4366867)) (leaf 30238650343447)) (.fork (leaf 31339638497305) (leaf 4473271))) (.fork (.fork (leaf 70926889525313) (leaf 460288582399)) (.fork (leaf 1010224360840251973481320841240) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 123709085556937)) (leaf 911196408632676376074215096368)) (.fork (leaf 92918464454791) (leaf 4571545))) (.fork (.fork (.fork (leaf 4292893) (leaf 4260113)) (leaf 463241732871)) (.fork (leaf 53959077) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4440501)) (leaf 96214716899343)) (.fork (leaf 56187573) (leaf 53188935))) (.fork (.fork (leaf 139105067229307) (leaf 452771472107)) (.fork (leaf 54532587) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 53332287348821)) (leaf 133605897429091)) (.fork (leaf 4530727) (leaf 4424081))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4555257)) (leaf 1242968575382764907674482425974)) (.fork (leaf 138003407855771) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 57629541)) (leaf 96218475782191)) (.fork (leaf 130303739076653) (leaf 56744697))) (.fork (.fork (leaf 42682916941) (leaf 40133315338245)) (.fork (leaf 4506061) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 22 9 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 119311307448473)) (leaf 55253571)) (.fork (leaf 1252872095844639916863203786938) (leaf 53401953))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 66528305913909)) (leaf 53582199)) (.fork (leaf 70927023611969) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 137996964618331)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53332689936415) (leaf 4260119))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4309291)) (.fork (leaf 106114751783085) (leaf 122609439695047))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140200686117047)) (leaf 4530727)) (.fork (leaf 55528894341157) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4276581)) (leaf 141304224751809)) (.fork (leaf 4555201) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4260167)) (leaf 4555235)) (.fork (leaf 4432411) (leaf 4440499))) (.fork (.fork (leaf 4424109) (leaf 55777923)) (.fork (leaf 141304358985975) (leaf 131403384938543))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4555237)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4473321) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 58384681) (leaf 70926889590881)) (leaf 58384669)) (.fork (leaf 56908557) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 57219891)) (leaf 53942691)) (.fork (leaf 4489725) (leaf 5014111))) (.fork (.fork (leaf 4538769) (leaf 467805692693)) (.fork (leaf 434515632827) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 649)) (leaf 121510330736837)) (.fork (leaf 990414902064898750246514917392) (leaf 470624609051))) (.fork (.fork (leaf 70925010280529) (leaf 55827081)) (.fork (leaf 101716973658265) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 47380054034)) (leaf 671)) (.fork (leaf 110511187435657) (leaf 58384719))) (.fork (.fork (leaf 107211712913411) (leaf 4276579)) (.fork (leaf 4587977) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1138976170440675999679115264076)) (leaf 4440531)) (.fork (leaf 732911281978543932467369525284) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 633)) (leaf 455590388467)) (.fork (leaf 58399683) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1109271653573455062323789299776)) (leaf 123709622509769)) (.fork (leaf 688339998553290462583100424198) (leaf 136905775554793))) (.fork (.fork (leaf 4538779) (leaf 1109271653573446052925511303232)) (.fork (leaf 123710025162959) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 128107668906181)) (leaf 639)) (.fork (leaf 4334095) (leaf 442032743119))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4227381)) (leaf 435857973953)) (.fork (leaf 4555177) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53331750412305)) (leaf 1049843277800734667185996464168)) (.fork (leaf 22541129293829) (leaf 29140078338053))) (.fork (.fork (leaf 44964896879) (leaf 4235779)) (.fork (leaf 4407759) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 103915728511021)) (leaf 4260193)) (.fork (leaf 1064685864255900868649226977326) (leaf 133))) (.fork (.fork (.fork (leaf 4563499) (leaf 123709085573321)) (leaf 792339655980340863884071403552)) (.fork (leaf 99517816021045) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53025075)) (leaf 101717107974313)) (.fork (leaf 1143928535577249675705230868558) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 4391269) (leaf 4473223)) (.fork (leaf 55401045) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 15971647750865510403)) (leaf 114912724066449)) (.fork (leaf 99515801968661) (leaf 4456873))) (.fork (.fork (leaf 70927023808577) (leaf 141304358985919)) (.fork (leaf 105015105871919) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 4506057)) (leaf 119309428007063)) (.fork (leaf 70927023825015) (leaf 54893079))) (.fork (.fork (leaf 4227361) (leaf 18144022454295)) (.fork (leaf 569) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4211019)) (leaf 139103322218701)) (.fork (leaf 42334217707533) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 119311441666201)) (leaf 67626341195803)) (.fork (leaf 119307280507029) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 72018481422339)) (leaf 58383297)) (.fork (leaf 66526426865689) (leaf 24740957921293))) (.fork (.fork (leaf 58384741) (leaf 172)) (.fork (leaf 69826572574767) (leaf 99517816152117))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 53331750395921)) (leaf 955748349207967563039883952259)) (.fork (leaf 57662313) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4325695) (leaf 55089711)) (leaf 56351433)) (.fork (leaf 101716973494325) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53762445)) (leaf 123709890928845)) (.fork (leaf 29138736029701) (leaf 4505987))) (.fork (.fork (leaf 53017886822) (leaf 4424141)) (.fork (leaf 70925010313305) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 625)) (leaf 4440573)) (.fork (leaf 124802288099427) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 657)) (leaf 4268551)) (.fork (leaf 48856629288) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 68726792429613)) (leaf 52231030431771)) (.fork (leaf 127007083520135) (leaf 125906229502117))) (.fork (.fork (leaf 112706183635021) (leaf 26941189365777)) (.fork (leaf 1064700371365736244199323451438) (leaf 95110776004621))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 139104664461493)) (leaf 629)) (.fork (leaf 1247920940039705221736103870584) (leaf 136904298930389))) (.fork (.fork (leaf 53926305) (leaf 136905641074869)) (.fork (leaf 473846227747) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 137997098901595)) (leaf 473980461859)) (.fork (leaf 4506031) (leaf 70926889607277))) (.fork (.fork (leaf 130307497500845) (leaf 54729219)) (.fork (leaf 54876693) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d7e4048ae896bb14545744b5b83d22ba25acc38d15d12d5e575865b15d12d56575833515d12d4e3d18ae896a32ba42c38aea969f2ba436e8aea969b2bac1f88ae896972ba448e8aea96932ba412b8284968f2ba43678284937326e45744b4595d209bc5754b4387fa2ba25a0c0c115d12cfe47a8ae8967b17d45744b3b85be2ba259cc75715d12cde46d85d901952cd62eb84ad09e208ec40b814096671cf41494b31868e124256ccad915aa24cc01c84ff05660b0c126816b0c762b7a595cb0b160a12dc3ca80af15c92cbe40185f3098a2c845478a8d1512146c1f68b2f15aa24cc56c8a8f151a09340b58b1f0c760bc456f83fb05860cdc27f842904be04845954b2f856600e41bf825f05860484596c9e115fb0e1c57e81de965712240ef4b218faa2a345904b2984aa1b2453b8a7b0fb52c9e2b5843c964b08b40ef4b238faa2c8642481de963f2b544998a07140609340b5863b15b92c7646f8b1b8a2e244a58cc985041d2c5e58280af0c9e164258ac5530a360fb44f0803906fe097c1618121151612240ef4b139106161413b4b11915e2c444b5896d104611a403c842296232b4c3e880e50e2601e4411897108d12c3e56a8933049a05ac31d8ae2961b2c1425b80af161a265c1394b0d8bba1e542c84b0b8bba2c160f68b098ee608a44578b07161225b44b88b0496132c2414c86a70ee60be411488f700f2289c2344b0981ca108c3e88ad312d6208c5108a2308d223dc2d882f90d4d2c1e4b78973160b24a4569882316071c4c3e84b01937623f257fc2b306fe0fb257ec4890e2d2bd657a83e295f7200c57cc5f3098a2bdc01c825f0242146c57783ed066e0dfc1fd82c315820bc257bc7d50aa6212438b8aec95eb250c019857d15e716444cb827295e30edc2344aef82a610a42db848915db0e1c54281de95d722ac5734ae98b562b9e35b83ca95cb16444cb827295c72ae455e8ae187b227fc3614adf9402281456ec3d915b72adc3614ad991a22b5e4318ad592660c3a569c62f0a592b4618984d0959f12942684acd8ade1342565c3d709a12b2601e84d0958f24142684ac58c121342561c21709a12b0626888a103412afe268828903412af6268840d03412aee26887bd03412ae626881a703412ade268835303412ad626883eb0df12ace26880b30df12ac626888e50df12abe26885e50df12ab6292859e955707fc2cf4aa98d0a167a553c8050df12a9628686f89547078c37c4aa180821be254fc90b0df12a7630786f895370bcc37c4a998ed61be254bc47b0df12a5638386f89527035c37c4a918cca1be2547c6f90f5e102a546c6f904ea102a545c6f90dda102a544c6f911f2102a543c6f90bfa102a542c6f90eb6102a541c4d1037a033a540c4d106ce033a53fc4d10036033a53ec4d112a2033a53dc6f90e060d3253cc6f908260d3253bc6f901aa0d3253ac6f90f820d32539c8c50b3d29c6168859e94df11642cf4a6d9026167a535c51d0b3d29a633d859e94cf0e5c2cf4a6580a6167a531c3810b3d29862cf803b0509297e2cf8903050929762cf86070509296e2cf82e7050929662cf87670509295e2cf8473050929562cf81390509294e2cf882f050929462cf82150509293e2cf8693050929361fc80ce9497033c47887ba9493033c16d87ba948f033c384834c948b033c20a834c9487033c06c834c9483033c3e3834c947f0c942cf4a3d869a12d40674a3b869a05f40674a39869a21e40674a37869a15ec0674a3581c60d32519c7cf069928c6270834c945f00741a64a2d8cba0d32515c34d10320002514c34d03ee0002513c34d07360002512c34d00ae0002511c34d0c4a0002510c34d0606000250fc3850341287648481a0943718340d04a1985de068250bc0690341285614681a094271bfc0d04a1188220682507c1a112c61342506c1a10cd61342505c345034128260d0889709a1281e0d0827d09a128160d0840309a1280e0d088ff09a128060d082e309a127fe0d0875f09a127f60d08775081527ee0d08485081527e60d08151081527de0d08847081527d61e2828493e7021414249f1917e0a124f7c5c1050927b6391828493d7224420549e984e2102a4f3c40b08ce1be24f2c40b0a561be24f1c20708152786205823f0df1277e0d081230f7527760d088150f75276e0d0851f0f7527660d081f30f75275e4a0828493ab055c14249d390960a124e8c5590509273e11a8284939b0f0c14249cb917a0a124e4c5bf0509271e1518284938b1c6c14249c3850a019c2cf49c18b420a124dfc2850f7e167a4dec28512c2167a4ddc285018e167a4dcc3e5050926de25f87ba936b06243dd49b384d21eea4d8c6e10f7526be1fa87ba935b17bc3dd49ab92421eea4d4c7bb0d62033a4d3c7bb0e3e033a4d2c7bb01e2033a4d1c7bb09d6033a4d0c7bb06ea033a4cfc7bb004a033a4cec7bb1272033a4cdc7bb0632033a4ccc7bb0f0e033a4cbc7bb0956033a4cac7bb0a5200024c9c1470509264641d8284931f151c142498d843e0a124c5c69f050926261d88284930f0ef4000498580fe00024c1c8b9000126062dc800092ff18f4000497d862200024bdc783000125e600087f5069925de0008501069925d60008765069925ce000882d069925c60008539069925be00083a9069925b60008065069925ae000889f0699) (q (ReplayFast.packedGroup 6 0x2b5c0514b9994f629d402285d7095a2e642784cbd90a605041488cb29977151441c870b0e0a132c1ff859102622fec031843510b60cfc5c18ba5050132e64ad87511492292c5be89311521325e3f185830e6e22244b689bb11fa1bc446986510b2e093c269896b177e265c3c783dd17861a5c3a5896f0e020a3c0358bdb0db223ac4eb899d0bce25f45a38c97059e1f8c2c1873712da26ec47e86f111a6165c12784d312d62efc4cb878f07ba2f0c34b874b12de1c041478401056a16d4321894f137a275c4ce84f30bce25f45a388a911c6282c4f089f713fa2d4c5af8c8f18fd325e43e8c9700b6282a65bc4bd0c4d32d64308931067e2c446588228973308ec5cc814105b223b40ee8cb3920e2ba43054cb1963a1f0c15685a709320d0c1d38caf8dde1d72656cb0919570cfc654c8df096e10d442d8ca780c632963e1813119471c2c26583fe9943265c2c887c317f6327e38584350996216c64ec3ff0262018a64dc37102a9326655d83d915ff200c56a8aff0a3531366268246973301142eb84ad09e21ad411d87e102821e34053850f05260a4453b839c9567291c53d8a81156606a25cacb951732298a64bcbe30de2234c04d8401056a0c044a789f713f627f45a9873316be32565f286ae992703a44464c919492292c55d8abf0f860f6436188030b4e2ff41a1856b0dde10f43ae8655074e0fb428d884903be2184498833f1622126411482ad1639323e5f6886c991b265c2c887c317f6036c21a8c8b912a322635c80c50a6624b2643c7170989321609088029907265c2c88c750f8531c6037892318e21a6263ccc7909b61f0a640ca850d5a03a41c34c7f97e2109a63ec51313ae206c34a8c7b83f222d44e04c798b2a23ec1068635079a2c2a63bc929104531d65fd84350d7224b429980c5112a036c34e81e50a1e151438584cb07fe04c40318563055a193c46f85171872210c58388f7122608a461a829298e712f40d14c718e6a0b62637cb730f5931b65c1819c98d7067419f4c69951a077a633ca41148a291c5cd87690d4204bc0864c65847a318e3e181b10e161eca630c5f3098a1f54356867711ce252421e8c610d862ff4601856b0aa60f642148abb066e0fec1784c61956e2afc1ec82f115aa0fec159833706fe10a41f6851b0aa5317e5c28a890676198416b88ed0ea2140c5be8a371476298a62ec669036128b62678a2d0501316e4eb8b3f11d607e262ccb0d086a1ae44968533018a225406d87c298af303447b4c5591be12dc21a8c538d721f0c49680db0a6622540624c51944211a2627c5170d9a09ca626c92d0a66031444a8c4b81b61f0a60ccc1912d131265f3841f04e600fc4eb8b3f0d5207e2623cbe10522205c5bf813e988b0cfc5c18ba502e20a02621c34f1866065a620cb85177a0b3c19f8a6b174a009c2d1828100de19bc39a8698987f0dc41a44c3d86ae04bc4124c3b97561eda578cba50b1d2c1e4ba8af1160d30e619386170a2e237c366864f15c930de2b487b6986b28945148b10986722140db4c31947e2ab420f82e10e8d30be1a38968985b1cd44704c2b97620ee435487050b1e123401f4c2986e20f3a613c88506ad3096470873512b9308e25e84d898431c3c5734c1f85b2307639a81dc983717c460cc3470021305e2c78c1592d2304e1a38954962f28ac51488f712ea267c5838469162e0edc57288430c9e304430b4b2b808a1a740ca8b2b086a1ae44968533018a225406d87c2963b265c4cc859111ee193c58e4c1191be145a607cb05096e10d40ca4c0d922608a2585c1950fd205fc5854c0b95122a341c381df109203a2604c3d905862b54603c2b306fd30165fe86c295fb2a245468afc98070934159837f07da146c4014c01887a15ac1ec4bff83ca029c3c687e10d6a249447984c50aa62c84214833707f60e842af842d0c8e1b1408a829297fb24cc31d4ad595aa05aa56bcad701312fee3ca8b0a960b02bc5824b09901a2c225fcc62f10b12b9e1208ae697ef023c4644bf58b920aa25f9c72708612fc607b87e497df13dc0e74bed86f200ba5f5c93f0c952fa6191879297cf12c40bc4be590ee15e25f1c2550d912f861f080aa97bf236c2ec4bdd858a1d0a5edc44f02312f661c5804697af243c3094bd585ea1dba5e9c47f02912f4641f8548979f088c3514bcd876a01d25e5c0e10f992f2626e81ba978f0d8c00b4bc5929a19625e1c3330f412f064418584977f099436d4bbd87de02e2575c4b915d52eee0c08aea977321fc5754bb78afe2baa5dac25b15d52ece3698aea97632bac1e4859e94e729cc5754baf89ea2baa5d6c1cb15d52eae1bb8aea975300b45754ba7927a2baa5d2c64915d52e8e1908aea97431e445754b9f895e2baa5cec17515d52e6e14a8aea95d32bac3868ae897332bac20c8ae8972f2bac06e8ae8972b2bac3e58ae897272bac0dc8ae897232bac1af8ae8971f2bac0098ae8971b2bac4a58ae897172bac32b8ae897132bac1978ae8970f2bac3cf8ae8970b2bac35f859e97072bac1e8859e970318bc0384b7f8b4a2baa5bec62f08be0d325bdc67515d12de61ca8ae896ef013c5744b75922e2ba25b9c61b15d12dc617e8ae896df2ba4018828493af275c5744b6d95d219341424b6b91ba2ba25b4c5db15d12d9e1638ae896cb1d145744b6388a22ba25b0c11b15d1) (ReplayFast.packedGroup 6 0x4c4031885b067e3104125870516b206c25ccccf10e6e25f40e4897b13ae25b44dd88fd08020ad429181f911121b642c18c5b17323214167819518b21a74149850f014e1e343f086b5124a25f40e4897b13ae25b44dd873711fa100415a852303f22f9c4ce874b0bce2ef466e89e1140a2bbc19b80bf04020574153802b0aee1cf40a28c9f014e1e343f086b5124a1d544468a8119221f5407484c50f5233dc1c34c9f85e223cc1fd84c50cbe0e8401f855f10a610b40a086470d8a04542a28827052207ec16c88ed03ba1a6464f81df09121c5c1c38b8515562bac6564cdd99a20b3c0ca8c590d3a0a4c287896b177e265c4b68737137623f437888d30f1e0f744be81c912f6275c20082b50a4607e45f38597049e134c13d83d50bee166404d865111ae16d419e8301133a1f8c279874b0bce25bc59b8a0b13c6279466e82f104da08040ae82a7005615dc39e805b143227940ca8bdb137a25fc5de8b4712d6287443e81e117c632e40838bed18de1aba677cbdb00b633ba67fc8ed05b2248a67eccfd104233443734cfd9492292c5408ac116fa2c443a8858904520b5c442834907060eb426b8a910b4627945c28aab196605043bd82a7005615dc39e814519620cfc532802705022e4c0374cfb86e20a9262ec7c30b4e292c5248c5d067e15a41258b11036208a43348b1d07fe33e6156813100c6158a62ec7c30b4e265c2c88bfb086a292c5248cb110b608a40318b1102620c3462e83fe995b311c03786eb004e32b264fc861067e2c3464f87c299ef17cc01f83a110a632f40a081dd00da23b416c8cf5904e07ea679c13100c6216a66ecac119ba0b0a678c96b177e265c4b68737137623f437888d30f1e0f744be81c912f6275c20082b50a4607e444486d90b062f9c62d8597049e134c13d83d50b32026c32888d70b6a0c044de87e309e61d2c2f38a77173232145de819519d22a345448a7717b626744b7896b03be122438b838713c22cdc5058cf1190a2a2454681df09122ef40ca8ce90e2e0e1c4f0899d00b6282a678cc7f1002287450c86af10fa33b40f04cef943a21f2676cbe3020d33ae479892499d328ac5148c83198313142f983a114f629dc53a80a7197a1e340ee87e111da1ad416c892503f61d544138cc099cf158c1564ce597c607625ccc96b177e265c4b68737137623f437888d30f1e0f744be81c912f6275c20082b50a4607e434b87e309e61d2c4b78bc30e02325c17485e319c133464a98af1853a2b660a98c85990a097c01c8ad9161e0aca65acb590a5d32e64de8cdf0852200c58a82b315ae2b541ec8c7f17622ab44008bf70f0a028c5d987fb087e23b426680cd17522eb45d78705067e1bac23e8aa599522c22669c9d714ca299c19f8ca108fa1c145ac84f90a5d323e5258a490ea21c442108b7c99c325ac4b689bb11fa1bc446986970e962f0c4cb896f051e100415a85b50c86253c4de89d7059e179c4be8b4719c227844fb89fd16a62d7c6478c7e99c30b3c0ca8c590d3a01144b5896d137623f437888d30d2e1d2c5e1899712de0a3c380806b17c6165c12784d304f60f542fb8401056a16d436c88eb0b062f9c4de899d0bce2f0450589e313ca33846698ad90586097c6428153053a254c66382930a1e2a9462c8a491496326465c855305ae10a40ea833b066e02fc100815d054e00ac2bb873d028a2fdc3c28cb50d3a143c053878d0fc2157c429842d0282191c36281150a8a20e41cc881719421c144a3833f14e6299c5784aa585e209b466782010852057424482a703be00ac4308aa50aee200c19f8b33162a0acc56b8b0d15aa10d41ec8c7f10b62ec4556880117ee1e1403187c3014604c45d983ff0ff6132c21f870b11da11f4266870517522a742cd4ce192da26ec47e827b07aa17dc4f18597049e134c4ce8a0b141e06545e68401056a16d44de8bbd19c22fb463f4ce198b21a744ce8ce1151e2b04587880305260bc4159850f19a2337a670c9e518b21a744de899d15b20b0c12f8c8519c20b0c4de899d151a2e64401892518fe20045fb8ce514f629d45158a29190632640538b210f1a13143f085f30742214c0a08cb303ba23b416c839c99cb0bc447984c51642146c1f6837f05662b5c56a80a307b22ecc5d88aad0ff6042421f82d711da127426686bd11313386149850f19ba0bc466f84290912077c5528803162a0acc56b8ad507b231fc5d88aad10022fdc0518bb3113233843fd4ce385b207ea663c99d14562a3461a8cc711ee077c11482f10912244c2148ccf03ca151466a84530dd62cd449288f30cbe1d3c01f4ce1899a1cd421f4cdf814e1e343f086b5124a23cc19b865f07f600fc1d0882700b21d4c16c82d711da03440ee8ab31979337662c869d0a1e29245258a81193232e42a982d708520e0c19b80bf04020574153802b0aee1cf40a28cbd196b0e842f984c5196a2c8a65ec0a70f1a32f43f04ccd8be61ea46664cdb8abe336608a842d19af191c3624cd587c60c9c1568ca7994e158a669ca8f15822c3c401829305e20acc2878ccf19a32c542144ccf814e1e343f086b5124a23cc19b865f07f6333601f83a110a60e640a04ccb8c8e0e84664c55f0859331e5158a29190632640538b21198b1e3426287e10be61ad41d0892510a61d540a087a9073200fa661cb2319831ea401f4cbf86fe))) (q (q (ReplayFast.packedGroup 6 0x26744cb8d0919320bc4667826d085208044018195162a31641598ad715aa0f645d88aad0f8631fc5f6880117ee1e140518bb30ff610fc476866f197604543628647085a148467a4d09933a3404053878d0fc20a4c4cb85530852333c1788abb0b221f0c1ec8ad51a1226742a98429199e0bc43e18293066e02fc100815d054e00ac2bb873d028a169c1a186ef0eba0e9c56082c31006265c2c888a917c62f944b7896b098a197c3ea803f0d5a21240ca867711ce25242e5874f08ba1bac0518b090bc2237c083864f17860ab40ef8c8f051e126416b8cd3067e0d245c1817118d534262f983a10abe214c21681410c8e1b1408a8545102e1c2c37584cb16120ffc46f813119ce065267ac493028132ee41c870514ce32ea568c73712fa07244bd89d712da26ec47e8401056a148c0fc888912d62efc4cb86f111a61e3c1ee809b0ca21f8c50f4ce78c9e018c6734c97855a193a680caf1014e1e343f086b51a0210a42a98c9905e233dc6688af104da0e8429383fb08f2008464b4d01814e1e343f086b518820cdc05f83a10a4e17cc23c865f192f123c01f4a1f992e287a683c2f119332b0464c82c299ef214c0a0855b073211e401f868700420fea620c8530282156c1cc8479007e1a1c65cc65f0be52cb6249842c99e3321439b897d039225ec4eb896d137623f420082b50a4607e444486d90b062f9c4b58bbf132e1bc4469878f07ba316c3f184f30e960b3c2f38bbd19e22a24546819519d22cb40ca8ce9164225bc5158a8f14ee28a44b689bb11fa165c12784d304f60f542fb85990de2234c32888d708020ad42da899d132e2cdc50582c319320bc459783a10f8632e463a859099e33214678896d13761cdc47e896b177e265c37888d30f1e0f745ed897d039225ec4eb8401056a148c0fc88890db2160c5f38c5b0b2e093c269809b0ca216d43218301129e26f44ce87e309e61d2c16785e717822ef45a3829318822f5464b8d03014e1e343f086b5124a33dc4f089f713f227ec4fe8a0515de2d4c19b8b551a0e0bc447983fb098a0e84343855f085a191c36281150a8a2fc468087170912077c22184790ff221743574d0193c2265c1c38b85032a1f0c38584cb07fe04c40318d0114ca1edc61f8ad09a030cfc42d843517f6164267bc99d14162f546774c41990a0a4c678896d13761cdc47e896b177e265c37888d30f1e0f745ed897d039225ec4eb8401056a148c0fc88890db2160c5f38c5b0b6a190c4de899d0fc613cc16785e7177a2fc462080a719ee1e344f08a050fc22bbc35a8337124a34041788cf507f623cc3a982d90742197c16b88ed10a600fc44388e102820a444138ad114aa295c3a38a3d0dc533de668896d13761cdc47e8401056a25ec0e4852318b625f44eb81f917ce160c36c888919e226742f382cf0e9613cc3f18293177a33dc4b689bb0e6e23f413d83d50bee278c2cb824f09a62674505896f0b322cdc149896b177e265c37888d30f1e0f7404d865111ae100415a85b506022aec56083d905862b5464c855308520cdc05f820102ba0a9c01585770e7a34245328a67067e0654650847d0f0a1c12684c05b10062a0453f89bd1a120b5c5ca8bed18fd2e564de89bb03ae0e0c1d2819b197a0e842f984c50cbe1f5401f86ad0cee239c4a485cb18fe20045fb80a300c221140a78b95019a2e345c78a629a132efc4b58c8f178625ac6778c7f03c20b2c4008a1917c61abc0834cf785e209b4100815d054e00ac2bb873d133a25b44dd873711fa165c12784d312fa07244bd89d708020ad429181f90b06282c4b58bbf132e1bc4469878f07ba016c4ce82f112da26ec39b88fd04f60f542fb89e30b2e093c269897d039225ec4eb8401056a148c0fc8583141625bc36c8599166e22245f3896b177e265c37888d30f1e0f7462d865111ae16d44de87e309e61d2c16785e7177a33bc63f819503c22fb467b4cb98abe10b432386c5100e25ac02d8cef03c2278c5f18cb89a0f029c3c687e10d6a24943aa8a49149629fc5408abb157e0f64361880317fa15ac21e865507da146c57b84c50f5217cc01f83a110a632f40a0838303ba0b5c476875102b613f4345882700c224ac1be803716fe021c5198b7c9a07143c6814d058e6a1a2a50fcbdb17c622a40ec8a1f10f9340e34e8c59032928d613388ee95a305541df822f17de2b4451a8c7f152e0c6c4364d0195022aec55f8c9107b21b0c4018af718df2ff428d8cad8ad60fb421e8654997326f463f8bed1972065267bcbe3197133d6053878d0fc21ad449288f3066e197c1fd803f0742214c67a81409923029c3c687e10d6a24943aa84c50f5217cc01f83a110a632f40a081dd11da0b6467ac29119e9327e33b86ac99bb0fb428d4c418a1e1a7462c819499fb29245258c83032928d60aa81c106d60efa625cc4b11292e665d887fa98772e0c61d4cf1990a25ac5df899712da1cdc4dd88fd0de2234c3c783dd12fa07244bd89d708020ad429181f911121b642c18be70b2e093c2698651129e26743f182cf177a2d1c0ca8c590d3a33c4149850f014e1e343f086b5124a2e645ea8aa7146a2c3421a86b9125a14cc0628cfd05e223cc26281df091210a438b833707f60e842af8853085a050432386c5022a151441c8cef141627844fb89fd070e2d4c5558aeb0f861c2c26587b307fe) (ReplayFast.packedGroup 6 0x346e5d88aad17761fec62382b71a330d1c2834d178ef2345622b80029a072fac50e81cc990705bc3824ce799ea04542a2874f0e161bac2658b0907fe237c0988ce699eb1b14323842d073233d2686c7ff00b1344e1618c7b90060dfc66e4ccd87ee31cc44d4afb8abe2bec1d04c9195762b041ec82c3100615ac33b8d01887a341e4a488e699b70e8466d4d0f9a1e341c5f28b4712f625f427981c91a0232444eb899d0e9625fc0ca8c79075e33344fb8c7b15da24946898be10db22cd2666cb4712f625f466682b50eb22f944eb897f1a1a2d1c4bd897d199a0ad43ac8c8313e6278a641cb4712f626740ca8c8305e231e41d78d13124a23cc26289d7138211c424f8c031a060a4a688cceb1a252cd64b281f9050e14d40934c7b93ae31ea601ca8f1642300c1614d1383ca151466a896f1a26143c1c4869d166a3442689c293145630d462c88f704521a74489804508a62cd43754d1198aa2c243754c839492292c6414cc5998a029a687c0a70f1a1f8435a89251a0e2d1c4bd897d09e607246808c9113ae26746878aed18f714dc2388c7a9a1f2d1c4bd897d199a0ad43ac8be513ae25fc6868b4712f625f466682b50eb232444eb8d0f133a25ec29e8471049e127c230824d18b60acc4f18d11014e1e343f086b5124a1d5455d8ac107b20b0c401856b087a252447386770d5a1f5426287a90be600fc1d0885307320502688c2f1199e10a458a88029a1f27044f989e29a1b2f8436c81f9024e0f54143896516f6278a685c6c3172b1e043604d07968e25ec4be84f3039234044eb897f1a0e2f8436c81f90a46049c23082b507aa093c3ac82870a7a27044f989e318d727dc4fd800499a702f465dc12f069d338625e83f69a0f341c6818293145228ac64181949a1330a43a94ce38bae12b427880890c520b7426287a911e600fc49286b5047603d40a0821b19c632ca593c3fb07412c2e5ef8ab2989b31345854cc1883a15840f34d07968e25ec4be84f30392340464889d7133a029c3c687e10d6a24946838aed0a6e11c40fc88b51381341e5a3897b12fa13cc0e48d011922341c54782c31982200c053878d0fc21ad44928755111a2a244f9838701d21ab433b88e7129210f454689d7133a22d40fc8537093e15ac59383d915760bc2568c3470be131be5028abb157e0f643618c6f10052bb63aa888d13c22bb45028cef098a23cc1788abb157e0f6436188030f0219dc67bc6c111ce1fcc3cd4aed83861ab411680e915d933be66f843d0caa0fb44f08af7198f146c4014cdf893e0f4c2b5878115bd338e0ee88ed125e338a660c97d039225ec4eb8b4709e6270429e824f08c207e45f38c5b08e2127c2f38bbd18062c846604c9193ae27d42c18cf1938207e429e86ab08c1341e68089d7039213cc4bd8b471a0e316c2918461056a093c3ac853d138227cc4f14d079a0e10742b081e69a0f34044ce899703921f8c27985e7177e25f44bd8b4712da25ac3878ae718fa234c3c783dd199a0ad40048a0b168e25ec4be89d71a0e2d1c4bd897d0e1e2b9c63e88d31166194446b89d7133a2ef44b78be7116a22244e083ab08e20ad424f86f3166e33c45f188a9195a154c2148c9119be0bc2678c99d177a33c41788cc7014e1e343f086b5124a23cc26287d512d6154c214833707f61a1c23c884903be110c0f08cee9a0f07e42918461056a093c3ac853d138227cc4f14c41887a2b761e9856b0f022b7250fc2670b9931c65c28c7099ff009c67f4afb933a2bea666c9d70a460eac63d4b27998e029c3c687e10d6a24944798b23098932b660182c3157232b44014cdf99be2f6c5ea805b10f9337e66f8bed00b631fa648cbdb15022aec56083d90586200c2b5843d1292239c33b86ad0faa32445ea805b10f9331e60182c310062ae4656c51b195a0f62678c0a70f1a1f8435a8a4914962a0455d8ac107b20b0c401856b087a252447386770d5a1f542628c910be60e843438cbd08f20e0c16b87510e722df2680cd01145228ac0ca8c83190a34044018a8d151233c44be81c912f6275c4b689bb0e6e23f420082b50a4607e436c858318b62674053878d0fc21ad44928755111a331c4f08a05070e2bbc0ef80e9199e2124178851b15762afc1f683d90d8619545fe8b26998f3214680819518b21a740228a8f19e225f40e4897b13ae25b44dd873711fa100415a852303f21b642c18c5b0e9625bc66382c29a033214678897d039225ec4eb896d13761cdc47e8401056a148c0fc86d90b06316c4ce82931a06029c3c687e10d6a24943aa8d0113c228145778ccf05e22aec55f83d90d86200c5fe856b087a19541f6851b15ee13146664d01977e0b3c3a584f3039226ec39b896d11fa100415a812d0526340c6788be512d6265c37888d30f1e0f744be897b13ae148c0fc86d90b062f9c62d8597049e134c13d83d50bee166404d86970b6a26f44ce87e312de2cdc5058d0112da26ec39b88fd0b2e093c269899d12fa07244bd89d708020ad429181f90b06282c4b786d904f60f542cc8b3719e222244b58bbf132e1bc4469878f07ba316c04d86510fc62f5450f8c410852154c6838af1014e1e343f086b519ee334413685270f1211e2620c0a70f1a1f8435a8c41066e02fc293878908f134066808be311522b442f18d0919c228640834d0999a2278c5de82931a06)) (q (ReplayFast.packedGroup 6 0x1ffc43081110fd6016415d86ca9aef14dc0fc4d75832a1a7462c4d739656175c25680f504362c5c19f8cd50dd62eac2898ae714ca2e0c387849b1ae629d453b8a7915de177c47082d711da0f3c33784370fae1eda6b9c2930a1e1a7462c4d7194ea29dc3404d6f91021c126b6cae307da146c4014d6b8be60fec26282f10faa34d43564d6997c20d4256fc24d15aa2ff456f4d678ff6042421f82d711da256c26680cd0c8a15d45484d43814e1e342af87250436126c3f08853028235141f98d429acb168c6384d6393c2321419b85f307f613141788c6f15ed35864f080a70f1a1f8435a89250eaa22344ce8c0b15ee0a4c26285f311e60e84178855f085a1c94323821b0d8a04542a28c3e99b32f844b24d01995a2aec5608c3f07b20b0c40185450ad6340466c4d5f897a06b26aec55f07420fec64283369ab711f43824d3b8c8e1b1408a829314ea29dc53c8aef1a7610da57cc5c70e4a191c2af86c50742045459782929ab32c842624d57814e1e343f086b5124a26746ab899d14fe2a0c55d8c3f07b2200c2a28ad513da35641598af89ab30e842af842d0c8e1b1469e4d5785e223cc26289ed15ed35562a984290cbe1ea42f98b2119b7336c1494cd98cee2c8c35684c501d217cc1c383a11512157c66c82929aa7154c214815d132e171c39286470abe124c36283a10be6131432f8b21052616443e181150a8a1c2c26583ff0262018c2b182ad0c9e237c58486eb102e1d3c0a082d3007d354605f8cd1066e0bc42148c990aa5353e053878d0e4a157c1d083fb104e2bc401f4d4d8abe1c9410d4c7b95ae172c5878c7b0585337666e88029a97125c61e858e9a931f0c38584ca9a8f028c1ec8ad50b95331e32a83ed198d3476030837d12552b6e2a28bf70a262b9c38789550162082c5778673092e018452a8a5914ba202c3cb86c303f61e1405e8885069e316441c870511021bac5848ca9067e2e94264836f0f6d2a1e6568bfd150e31c440182c30a360fb41bf82b315ae2b5405183d90ae22b6a638cbb50c8a31c269fc99d05e2029c3c68d3f0936086c392855f07420fec19b89ed190934fe4f680a70f1a1f8435a8925133a0bc447984c5167e263c4eb853703f22f9c48089c31a7e3344100815d0b8e1c94323855f09261b141d08141165e0fec1498337022a2b6468985451a3a0acc19f8ad519520f6458486eb17ee346a69fc21b1a7e35041d0855f10a610b40a0864705221b146a283f301622bbc53c8293022a15146a38291150e2bac40182c318e2146c01383ed067e2fdc1bf8ca905662c2456a86eb1a360f626a3c3870e2e34a46a382b315aa350c1ec4d479a8e2a2c0ef4d4785860dfc1f6851b10053516053878d0fc2214c0a082910be21bf428381fb197a14245854d4397762ec415b8bf70ff535061fd833715b2344c1c382b315ae2a1c2d18ad510060b0c1ec8c61177231c43228571014534fe35a892511e613143ea89d70aa62ffc590884908521c5c2a28337070e0fec5c285a30742214c0a08d2d15d60cfc6268ca910722c243758c470706077428382d711da0fcc3a882d9016207ec5778673021e28f452e8b7d18ce2d545d3852f0e0934f608a829314ea29dc577872b1a7730a42ef4c3f8f86265c2c88a8314fe292c5248ca10e160cfc2658a6507fe30fa69cc0a70f1a1f844298cbd0282141c14883f301622bba61fc13100c6158c1568b1d0c9e08a446f8b111612043c2b486eb0e5630ec61f83ce9a130afc02c4cff99422bbc19f8cff11c1328e0318115026215146514d3797ce0cc40a0852110d6028a695ca15093e029c3c687e10d6a24944ce8aed133a34bc1d0855f014e1e34392821b195a2f9c12687e10d6a24945a38d2b093634dc053878d133a34bc1d0855f0e4a086c24d87e10d6a24943aa888d03862d1c53f8a83192208b44f189e516f6077c3d684c10ffe2fb41578d0900b134de17888f3098a1f54356884913c627945bd81df0f5a2a2c3ff8bed10060b0c02c867705b2239c4768949087e10f42e5856b07b22ec45568bf70ff62ecc40080a29a5732b42a98429066e029c3c687e10d6a24944ce8d2b05e223cc5ff83fb098a15141d087d50abe214c35688490e4a050410d8291093634b419f8ca916121bac0ef8a8b0ffe200c16181fb0cee0b6447388ed1292077421e8c470ad62eec1ec4d31885234c46894d35957e2b0436182c310061e0433b83d31a0134ce21e86c30f020f4a571c49f049a0acc32a837f087a0b0c1e9856b0f022b8a689c42915b2154c1c38a871a2534c658a88029a5f32b42a98429066e17cc1fd84c505e21f5464886ac9a5b126c5c18a6503be1ffc0b8886100b2334c0ce4d1d85220e1c5558aeb1a3934ae053878d0fc22a045418c910d5a1f5426285f30742157c4298cbd0e4a0504283821b07e602c4148849b15df1154530811e98d72f846354af195e20082642cc8515dd3346668826c95b32b642db4d29990a122266ac1e50a8a33544b78b0908a6315434e850f052628ac62b8c3495bb127c56e4d278a36200a685cd0b0fe5302e4f08c0a95fb32144f08afc9a4b239c4a482c29a472a24547838710060b0c07489490d5a239c33b4b1783ca151420b83430dde1d741d38499189a32a4156869d0a2e143c1498c35181a2c5a666cccd124534861498d1f8a1e1a7268ec02718e1) (ReplayFast.packedGroup 6 0x1eaa687cd0f0a262b9c3878737094e1cfc0e487e309e62efc3a582cf0bce2ef44c78b3f13ae26745a38cfd1a1e144c573870f10d21cfc0e484f3177e1d2c16785e712fe2ef44c78b3f13ae34ac59b8a0113e2285c0fc8523056a1d644f14b3793862cdc0ca8adf014e1e344ce8d630742157c392821b085a191c24d86c50fc2214c35a8b3f13ee2d1c4eb89fd124a2bb41728b53131e14dc0fc828313c228144fd89e71ac231bc17888f3098a2bf46638293087a04542a287c30e16132c1ff813100c6158c15685cb15b62f946b489970282205c3758b0911be193c2c84adb814e1e343f0855f0e4a086c24d885316aa2f9c56d82d30282351414883f30b1602c45778673147a296452e87dd01462edc6338a4c95b7029c3c687e10d6a24944ce82f111e6321432f8b5517ce00fc56d8bfd0ad60f645d88d4317c20d4442e80a3176608cc6b34adb814e1e342af87250436126c5f386c30f4e202c56d8be106a2217405182a100c20e9416b83cf12b61fac3ff8d6515212b6e053878d0abe1c9410d849b0fc2214c5f381411a8a0a441f98ada966f0654053878d0fc21ad44928755111a267459b899d014e1e344c78b3f13ae14dc0fc8d3f1aae354464c82f113da3574392849b043535464ce8d510402029c3c68d530936086a6abc0a70f1a1f844ce8d5719320bc46638c7b13da1ad449288f3190a0cdc32f83fb0742214c69e899d08ba028c4f185f707aa06ac2b88a0a9a7b00fc16981410a421f740514d5797ce26746a88201014e1e346a98d57043534fe69f8b3f131e275c29b81f917ce029c3c68a7f150634f464c8553167e263c4eb853703f22f9c590871705262aec1ec8ad5056627b454180a70f1a0e1c57d842d0e4a191c10d86c5022a15142d1849b19fd34f626285f30742157c21687250c8e086c362849b187e34f42a24d3f933a0bc459f898f13ae14dc0fc8d3f05a634046a7849b043534064f6899d13860bc468080a70f1a1c942af8d410741340610d8b3f131e275c29b81f91a7e0b4c053878d0fc21ad449288f3098a2f9c6a083a10abe10b432386c51a02320453a85a305260e1c08a8ad90e2e197c694803f154a278c0ef85f7151615d41ea8803058606ac28d8a0b07da15c465f4aa58a8a2cfc4c789d70a6e07e45f3899d18b220e45fb89e303be17dc3ff83d500b206ac2f880bd14160fcc442878504160d3c382849714ce22046228aa50dd532064ce82f111e632046568bfd133a0bc447984c5150e0e1c38b8d29198a0fcc2f881fb0ffe077a662c0b115b62bbc08a8a790525320601f8c850cbd340657b84c4966f127c6568d2f0742157c392821b093627b459b8c911902340259bc2f111e62bdc2624d2b832a263c5a389d709e6343c2898ae70e1e1cdc4e08471093e09341598b3f039214f4127846103f208641ea895707560ad43ac873f0e960b3c2f3897f177a26746958b3713fe280405b8263198a1f543568d3505e234c46674b37977a25fc2f382cf0e9613cc0e48d0f0a262b9c387873f131e2d1c4eb8737138211c41d582b50eb208641ea8957167e14f4127846103f234ac24f824d0012029c3c687e10d6a24943aa899d15da32b45058d2f0aa60e84343842910a62cdc4ce8471093e34bc1d0855f085a191c3628807028a0eac15a800914162cfc4c789d70a7a093c23081f906c222340e1807d132e25bc5248abb158232442c888f70f860f6416188030d5a169c2b580510faa0d0c16687a90dde0cb43ae8731074e05844658af51a6e0b4c01f874f0dd62c2422988df1226193c11482ad186a158c6518292966f0bc447984c50cbe1f543568849166e0b4c01f845d17aa27945bd87ad03be2a2c40182c30cee239c4a485cb1002028a5eac3ab056a1d644f14b378bce2f9459f81c9131e275c29e824f08c207e45f3836107560ad446a86f30ba2343c2898ae70e1e1cfc4ce896f12d60cc459b81410ab611e406f8a190e662f542854cfd99fa0bc45078a0118f228044c78b3f13ae27c450b81f90a460ad43ac89e298f3270429e8471049e35b423081f917ce02dc131819518f20ebc5958d270a1e0a4c53a8a7714f62c8467184c51a21349e34e8c58941f267467e82f1131e2cfc4eb8a0f1a4e065459585d7095a13c4044862905ba22346ba850f05262bf46058803098a146c47983ed124a195435a843d1ae6337c5f38d769a4f27b40ca8d27133a33f4178819513da263c59f89d70a6e07e45f38d230a1e0a4c54483871ae61ad449288f3098a2a3438b8d2903bd348e0ca869d18b1349e693849f133a33f41788b2b0bae12b427880890c520b744468d23180610f426287a915ba15ac47983d9124a1ad46b9841f095200fa693c2930a1e1a7462c4a0f933a33f4178898f167e275c5a389c107561a5429e8471056a234c1278009116611840fc8a0f19be10f432a83ed1a4e065459585d7095a13c4044862905ba223460582930a1e1a7462c4a0f933a282c0ca8a0f093e32b45f3899d19fa0bc40f28c79162e335419f86eb16562e0c5328bab0bae12b427880890c520b7463f8bed17ee2874254878505020d244b4834f05ae0fcc44283cf02f6111c4aa820b017a35e42a98429098a197c590803f0526143c10e870514e622042c74d7991e6249435a80f50436126c6bc874f18b2125c41c8d6e9af300fc3d48b230982)))) (q (q (ReplayFast.packedGroup 6 0x263c5f5832b09fa23b447081dd1a7e148c40d8537056a234c24f8aed0012249c63789ff0d861e041e9843d18ce0a4c08a854510721c144e88d43187e215452a8a5717ba1462680cd010a4614dc15a849f15da002463789ff0d861e041e9843d18ce0a4c08a854510721c144e88a65187d34065f584c50be60e84053878d0fc2214c4c78b3f13ae07e469f82d303ba0504476815b1aa135062f38cf1098a17cc1d0855f085a191c36280a7133a1e343f086b5124a23cc1788a7d0eaa1ea40ca888d177a263c59f89d7007e1d3c6a089ff1402340408a8293151a33a45924d01933a33c4053878d0fc21ad449284c511e60bc46a08a0113fe179c2f983a10abe10b432387550f5200fc3a782cf032a1b14658833f193235dc4cb859117f610d435c892d0a66031444687c3191a29fc53e8a4b1492343c5de898f0a8a20e4385870509961ecc4e883ff18fa04c40318563055a2c741148b111a0234d44138a650e9e32026a0c5e719e213142f983a10abe10b432380a70f1a1f8435a89250eaa1ea401f874f059e06544ce88f305e21b14658833f193235dc5c18807028a1f0c55f8abb149222346878bbd1782263c4eb83d915aa350408a829314ea2a3461a8c6718162c9411485cb19222c7424f8bfd055a1a4448086c30ac6018c09883ff09961c2c23e870513a231f442a8cb517ba320c0518c5d0fbe33326a0c99d19e2029c3c687e10d6a249426288f305e22aec1ec85f30742157c21686470eaa1ea401f874f059e06543628cb1067e32646bb89970b222fec21a86b9125a14cc062888d038601f44018051059a1f0c6468ac1157e29fc53e8a4b1492343c5de898f0a8a20e4385870509961ecc4e883ff18fa04c40318563055a2c741148b111a022bb4161832d0fe61b043c08d410d8532065c185690f6e0d3c44280bd1a122c926a0c7850e0934260b88d089a031c144e88b831782275c348890110aa32d45ee81b102d229943db896907e6082c5fb806098df33c4053878d0fc21ad44928755111a26741ec8a0b0ad610f46338293022a20e418b87049933200c560851b19320fb2658c807028a29246508cb10a8a08a408a8c35052535de2f38cf1098a35dc3a7888117d6029c4ce878d0fc21ad449288f305e229f40ca8755111a2ef44c78b3f13ae29ac6378a6b19e213142f983a10abe10b432388810d8a2674053878d0fc21ad449288f305e21f0c53f8a7d149629240ca82cf177a04542a2870b09960ffc09880630ac60ab458e822916221d3c5f585691876209c0d1892b097a11b2637c293151a319c6058b2518de27fc6744c6f933a33c4053878d0fc21ad449284c511e60bc45c18abf15760b3c5de83d919222b5424f8bfd0b9614dc3618c6f05021f7c2b880a29aef13144ce8cf1014e1e343f086b5124a23cc17887550f5222344c78b3f13ae00fc6bb84c50be60e842af842d0c8e1b140ca82cf022a1514650833f14d6275461f4d7785262a346058b2519fe27fc05b8d771a6933a669a853703f2098c6744cff933a33c4053878d0fc21ad449288f305e232446a9849e95db28045764c3f933a33c4053878d0fc21ad449284c511e60bc45258a49032a1f0c38584cb07fe04c40318563055a2c741148b11059e328419f87550f5200fc2f983a10abe1c94687874b177a2f044c78569187619bc47681dd1a7e206c469892710aa2f74467821b048a30fa679c3ff19e60cfa57dc3710151326655f8c989a7b19040514d538a6e1a446878bc1131e316c2898ae70e1e272431b88549abb11e4002840512c935465bf88170b89326664c89ff14021b0c1618bfd1aaf0dfc12682b298df1314053899d0f1a1f8435a892511e60bc453f8a7d12d20fcc105866f11da077469f8beb0e9e209c4954c9998de326269fcb3f131e275c0fc8be7014e1e343f086b5124a1d544ce84c50f5217cc479803f07420bc4169885315020504677c81719792b365668ac29a0f1f5442486ad03be2a2c40182c31a0e19da635ccc71006146c1f68c6b050633bc5714c6b98d6259463d89f196ea028a6b3cb7912c9350e5e0898f10be316c42a881b0a7e249a601cbd11756127c2b58add07b2320c0518bf7176617ac3ef80cc98eb175c25684f1011218a416e888d1006319c21e895507e617c453b8a7518ea29945d28b8312aa0fcc4b4828117da17c45468a8914ee29d423887b91806350c6b389f1070e1c5c69481de9acf270415c8c7e98071ee43b1847110062e945328b83151e29dc53a895507e625a42f882810f6e2fb45e4824b1a862bf45908c030586146c3e18bfd07da1c2c1bf87b3056606c456a83d9156e1b0c1558d67137a0e7c0e24d6793820ae463f4c7599be2b8c1f6851b1642350e2eb84ad09e2022431482dd0f5200fc3a7882703f533c60ca8cf11a8631d43e14b25964a070a63ac99718ea1642678ca2919e1350e5158cf19a423162695c43d07a615ac3c08ae098cf200c5478a8d038619541f6851b18cd2c065ec81fc98fb2f044c78b3f13ae2d1c4b6870f15ce144c63e8b0108020ad431585231a5531f62898bc113ae31f4469892710aa06fc2728cf098cf302c161894903be239c52ec677045932d665a870495b72bdc2624d61856a00245054a178faa131265ac37b19692cde2898bc113ae1a4429b8d2b90aa06fc0fc4c218a26308267ecbd11102) (q (ReplayFast.packedGroup 6 0x2cfc4c78d0f03ce275459b4c3f933a0bc41678d41067e06544cb8bff0a8a34fc21a885b00c604c41ff84cb0e161f0a62ec98f1a1e316c5594b27902e1d3c0a0803f10a62bc45934ca599e2029c3c687e10d6a24944ce82f1059e350419f8195132e32946bb82cf1a820cfc62e851315ce1c3c4e48d0f1782263c59f89d70d2214dc42a81f917ba299c4ce82f119e2029c3c687e10d6a24944798195132e30fc3e18cbd0f8633c4053878d0fc21ad4492899d05e223cc0ca89970e9e00fc578865f07f60e842af842d0c8e1b146348293022a151438584cb07fe04c4031885b086a2fec2c84cbd9a7e10d442d806302620ffc265870b0a8a200c28d83ed19d200fc4408d4b142a311261fc99d05e2265c5ff85450b222fec21a885b00c604c41ff84cb0e161f0a652cd6d17fe151469f843510b632940314b3594f229ec59783a11a71311640183d915aa0acc1bf8d4f052604543628647085a157c1d083fb1ac60cdc58a84289a9f2a3c57e82c299d32bc432f83fb18d2336a69fcbfb0b2131a62148d2918d12c8e5458b2298bb267417882cf1a820cfc0ca8cf1014e1e343f086b5124a31746878bc1131e1a4429b8c5b0a262b9c38789c90c6e215262ecd6d17fe15144cb87c30e16132c1ff813100c6216c54d4ab39782144c573870f139218dc42a4a9b886a2fec2c84bdf966225526a2c0a70f1a1f842a98b2108520cdc1fd83a10abe214c392814104360a4440b8d4507e602c45778a3d17be248c0fd8a9b16452f7e5bf875305b223bc16b88ed04ce1d4406881dd0ef232cc0438a4717be2df44868ab29a8335dc3ea86ad19e2029c3c687e10d6a249468782cf0bce2ef44c78b3f13ae26746a08a49149629f45408c991a6a1a4429b8c5d03f22a940538a6b199935066bb8cf1014e1e343f086b5124a343c3a582cf0bce2ef44c78b3f133a0bc46a08d3f1ada35dc59f898f177a179c167874b1a1e33c44ce82f11a8234fc3e18cc7014e275c29b81f919d21e343f086b5124a267417888f30e9e17ac40b803f15e2197c1fd83a110a605041318c85085232b463d8bfd014615c43618ab707b2200c56a82b3162933a659f898f13ae14dc0fc8be7033e1a444ce82f119a208040ae8cf1014e1e343f086b5124a23cc53581951a1e1d2c16785e712fe2ef44cb8b4719d2275459b4ce995ce33a457c87251a9e15142af84930e160e8426583fb07fe0cdc578813108522b6401f859100c634a45fd843510b631144408a6b14e60d244b48003069e2cd416b83f304ce22140bd895504161de405e8cfd1a3a35444608c81092a2fa40a0838713da02b45bd87ad062a2fb402c4ce994d62f0438789c910aa33a401f865f085234a464180bd110a0d3c61f4aa58aa610a45908a6b17062f046248281069219bc1a782d711da22143a881dd017a2df45528bdd10aa27243878ae70a261b644138cbd007e32e41d04aa59a122c8a666c99d0f1a1f8435a89250faa1ab469a86911932154c38b8429157e2aec5418a7d17062f0462485eb102e1d3c140803f0cde197c47685f311c20e84429814104c61b641ec851315aa2b9c38789c910aa2f7457785a3070e27846838c910b962ff405185710d8534d624f8aed1a6a27fc6484c5d9a1e2f044c786910a6e316c2898ae70e1e272431b88549adb2bb46b64c45988a077a641cbdd03be343404b821a9903009c2d189229a1b05c46864ce997ba29ac539888119d230ec1b78569049633f419d895506ae025c16b83f3110a086c1ed8491104a230468e8a4317860e3c0894ce997ba2cd452ac097043530fe61d8c6f90c2077a642c9e119092c5658a8d129a7f029c3c687e10d6a24944ce82f111e629ac5c18bd114e6154c21483370cbe0fec01f83a11102214c69f88810faa21245358b8313ae14dc0fc8c6f13921c3c57385130db205046a8877903be099c0b88003050131be4eb853703f22f9c348874f110229ac5e88a73178221545ee8d01069225a4001834f166a0b5c1f98267110a05ec4aa820b0ef202f43d58d1d118212545f480ad062a312402c4d3f893e2bb4683843d07a615ac3c08c49050225a41f989550b1e0f042468ae09a972f44539848d083e352a624c1711645340661d886116452cd64408bd114e60d244b4800305ae0fcc13383db0dca255410587790f563474460823d071e290c5e18a4d1442044a6a0ccf1014e1e343f086b5124a26746a08aed1ada35dc6a0849f049a267467880a70f1a1f8435a892515da23cc3ea897f131e2cfc2a98bff1092341c2148545087a172c19b865f07f60e844298b3513aa127c2b589970b22343c4c78b3f1a0206545fd84351a1e2f044c783d90f861c2c26583ff0262018c2b1885b055a193c5828c491036234c493863710a9312653582cf177a263c59f89d703f23124169814116fe0a445dd813f03ba077c476866f188934065e089d7016e07e440d88d3124e18dc42a4b3593ae2f942f58817014605045ba82d3166935066878bc1131e1a4429b8c5b0a262b9c38789c90c6e21526bbc19519e2029c3c687e10d6a24943aa888d0e960b3c5de899d098a17cc47983a105e2157c55d8abf191a10b432386c519620cfc64c8d771a822fac68084c50be60e842af842d0c8e1b1467880a7032a26743c687e10d6a249447982f1191a2afc55d8a8314fa1d544468d0f1782) (ReplayFast.packedGroup 6 0x1d2c6bb86eb1612237c0ca82cf1782263c59f89d7132e32446b687c30d2214dc59b885503f22f745f38adf131e343c4ce8cf1014e1e343f086b5124a32446b68bc10d2218dc42a4adf95be2f9c0f38b8314ce2f7467880a70f1a1f8435a8925133a0bc447984c50f863344100815d032a0b3c2f38bbd1a7633c4053878d0fc21ad4492899d05e223cc3e18b0911be06544cb8ce90a8a1c2c26583ff0262018c2b182ad0c9e164269dc03f1a8215144018af90a360fb46228ab9012e086c69d8aad091a2ae45338bd114e60d24337896915da0b5c47683f3079e256c21f89550ff613242c78bb90e3210ac21980fd0fd629e43ff8a909a771edc140836f09ce1f5c0138d451a760cec21682d70abe256c1d08b2f10c22a4256fc33f03ce2b7c149873d028a169c1a186ef0eba0e9c24c82ad0c9e164256fca29145629d453c8aef0bbe0b5c3728a4c9a832c2446f89970e16132c1ff813100c6158c156864f0b2132463a58d770dd62c240ca899d05e22ffc2a288df132e1f0c38584cb07fe04c40318563055a193c2c84d4597a229cc3d5837d099135de6bb8d45167e263c4eb899d19e2029c3c687e10d6a24943ea86ad1a6a14dc0fc8a1513aa267467880a70f1a1f8435a89251aee351464c8abf0faa1ab457b8c9117fa1b0c59082930aa610a419b80bf04020574153802b0aee1cf459f898f13ae34d429b81f9032a32346a08d0f059e179c5de8adf196a26743c687e10d6a24943ea86ad1a6a1a4464c8abf15ee32445fe86c30aa610a419b80bf040205745328c5b199a20e467081150b8e335a65ac33f194211f462d4adf931e343c4ce8cf1014e1e343f086b5124a35dc3ea86ad1a6a2f04348863710a92ace1a387b49a8b275459f898f13ae267467880a70f1a1f8435a89251a8a35b429b81f9142a0b3c0ca8d411a8a35dc4ce8ab3067e1f0c1788adf196a2ccc23e4cb5832a265c38584cb07fe04c4031885b086a2fec2c84adf8f86267456f870b0a8a200c28d83ed188a32d46b18afd19b52cce1788cd104020574153802b0aee201c59986c5165e332a65acab7195a2ff462d86c295bf265c26583ff0262018c42d843517f61642559cb3f131e267467880a70f1a1f8435a89251aee35146b689d70a6e07e45598d41032a2b7c4c78d0f133a33c4053878d0fc21ad44928d451ada29945c18bc10d22215463e8cc715660bc44798d41032a0b3c2f38bbd15e2197c1fd8429074234a42af8725196a320c05e8885069e31bc3db4adf807e1d3c62c8a1518f72cfc4c78d0f133a33c4053878d0fc21ad44928d6d166e29945c18bc10d2221545ee81e713ae14dc0fc8be705ca331c16785e7177a2d1c63d89e113ee27f46b18adf15fa2d4c1d085cb0526157c21687250c8e1b1408a88390e0a2d9405187df05020d3c44280bd19020e1c38b8d2903be343452a4c7b94ca2e0c5ee899d0f1a331c1788cd10402057463d8cad17fa2bfc3618c5b1072200c57c851b07da311455c809704362bb414087df0ae2028a576c3490cde0d3c16b88ed110a256c47080bd190234345488a7514f22bba57fcab7157a0f6457f82c298b71e143824cb58d6a24944ce82f111e6197c6428ce9167e263c4eb853703f217ac593826318f6028c5ba8cb51072316265ac90105ca2cfc4eb899d168e25bc3828cb516ca14bc5a980f91696282c31081ab0a6a19f26a2cab319e2029c3c687e10d6a24944ce82f111e6154c5ff8429066e197c1fd83a10abe1c946a28be71aee2bdc683843d19e2029c3c687e1133a0bc42a98429066e0fec1d0885317fe35040ca8d0f131e2cfc62d85830db2079c0a08aed166e127c2b583d917ee346a62dcab319e2029c3c687e10d6a24944ce82f111e6154c214865f007e209c6bb8af71a0e10f419b83fb0742214c3a78bff0a8a35040ca82cf0bce2ef462d851315ce1c3c4e48ab319e2029c3c687e10d6a24944ce82f111e6154c214865f007e35dc19b83fb0742157c392874f17fe15140ca8d0f059e179c5de8bc1131e1a4442a8c030faa2124680834f110a02f46414c03867e265c3e1870b09960ffc098806310b62a6a62dc49f049a172c62d8c491a02000c1a78267110a19b405e89230522050462c82631072300c3824c5b98b60cfa6a2cd77167e263c4eb81f91036234c493803f0e9e151468782cf0bce2ef46708c5b067d33865e08ce113aa2152670c7d5109234040d18ce119052bb64e887051072316262dc195132e1f0c38584cb07fe04c4031885b086a2fec2c84af793c22bda680ca651a012ace4ce82f119e2029c3c687e10d6a24946878bc1131e2acc6b686910a6e316c2898ae70e1e272431b8854956735040ca8d0f131e2cfc4eb8bff156633c4053855308520cdc1fd83a10f1a1f844298d7717d6350435a89250e962ef45e0899d17ce02dc169814115da23ac2898ae70e1e27241698be719e2343c3a585e7177a2f044c7869110aa2f744678d4495db127c5768d07087a15ac1ec8bbb188e0774476815b09fa0cac6a84ab383f2206c46989271566350c4e88705107231626a0cd770faa1ab40ca8cf1014e1e343f086b5124a1d54167899d1a820cfc6528c991a6a328434885370a8a355462e803f0e9e220453f8a7d17a229cc413892b14ce2094442835717ee163a652ccf1014e1e343f086b5124a26746528c3f1ada))) (q (q (ReplayFast.packedGroup 6 0xffc0988063032a265c532833f10b610d45fd859099fb179c678899d05e233f46bb86a9014e1e343f086b5124a23cc674803f098a2ffc401851b07da31143e18b330772352c382847d0e16132c1ff813100c62cfc4bf89ab18d62f1c0ca82cf177a2b9c21a885b16560cfa69acc8d0a8a20e4650870514d60cfa57bcc8d158229fc53e8545164a328419f4b2590721c1468ecb83104e34741d2820b05ae0fcc4ad89690be22c926aacc990aa610a43e189970b2232345258a49014e1e343f086b5124a1d544ce87a90cbe35543ea8af70be6151441c86ad1a0e0e84650870b0e0a34d42e58853067e132c1418b8314d60ffc09880630ac631241568281163a193c001834f0452237c133888516222c243bc80bd0dd635440a08b37118228cc02c883507392cde5f285eb13e327c44b24b25990235066a0889b1ae201645538a909a8305c46a04ae7932e2fec2c84b2b883e2ae459583a504160b5c1f9895b12d217c45c18281004e05c45488a7514ee209c0fd4b2b904e2fdc24b4d4b967e25fc6788d7713561aa44ce82f119fa31ac053878d0fc21ad449288f3098a2ffc401851b07da3114674803f178e299c6a54d4195222b3653a8a7703f5352e4138d4a98d7029c3c687e10d6a24944798ce9007e2ffc2628cd104022f9422e839918d62cd66678cf518d204541494c759762107c55687fa99fb151416781950f861c2c26583ff0262018c4cb8cfd133a33c4053878d0fc21ad449282f111e62ef416781951aee1aa41dc8bc718ea29940ca8d7707722cd40ca854519e2029c3c687e10d6a24944ce8bbd0bce0b3c3a58d0f1aee230c0458acd0f8635b43dc84710d520ee45e38d4114e6263c4eb8b470e9e2cac5738513164a2fdc2c74d419a821baa59ac7051072316263ac03f0cbe10a45328d291706077c0b8828112d20fcc4aa8c7514e62fdc2c74c758e0a20e462c4cfd867e216c21a8d3e964b209c5c1866106ae23b44428503104a27bc4e089bb17ee125c026839314c52cae3a78a731706267417881951656263c4eb8997168e1c3c69f84350d7224b429980c5164a0fcc05d849112d2230414087b714862fb4276836f0ad215b467e866118ea23b45be8503146e298c4e189c10572109a592ca7312aa2fdc2c74acd8a8a029c3c687e10d6a24944ce82f111e613142a984290cbe2b345918c49185620e462c4acd959a0cfa572c9970f861c2c26583ff0262018c42d843517f61642566c9971a7e10d442d806302620ffc265870b0f8530ae5c186a9007e0ee45e3870514e629ac140834912d20b5c1f9853b12aa30ac6a28acd0b1d35de4ea874b1aee1bac58488df032a263c59f89d7133a265c4b78ae513fe28045928a491932164447b87c30aa6193c21482ad066e158c031813107fe132c385854515ea1b14323842d0abe0e846b58537142a07e2592cae519e2029c3c687e10d6a24944ce82f1164a35b43e1899d05e23344100815d054e00ac2bb8cf11a1e2f044c7869110aa2f7459f89d70a6e07e45f380b70b06098c59a82930e7a05142d383430dde1d741d3874b1aee1bac58488df032a0b3c4cb8b370bce33c44ce82f117ba2cd41498cd104020574053878d0fc21ad449288f30e9635dc37582cf177a2bb457c8ce9022a00fc66882010d8a33d4323842d0abe0e841fd8337085234a4696809704352cde19f8499055a193c2c84b258e9635dc3758bff15da1f0a59acc69199e2cd2572c2cf032a1d2c6bb86eb15ca25bc52488f70f862c2446f89970b22193c1568c990aa610a419b80bf04020574153802b0aee2c9419f8b3f131e343c4ce856300c604c41ff84cb0e16151457a86c50c8e10b42af83a11ac634bc24f8b37149617cc2628b21177a2e0c2f38c4914ca0a041a482d70ea22df42b4896907e6255433788ed11c20f6c149873d08fa275c29b81f919e2029c3c687e10d6a2494348880315820b0c63087551aaa2a0c5408a7d18fa25ac62d8ae50f8606543a58d770dd62c2446f89970b22193c156856300c604c41ff84cb0e16151464c8cf1014e1e343f086b5124a267460584c50faa1ab46a98d3498b700fc41381e718b62a942478aef1a8a03cc11e842b191e2f0c39d4af5900e04540a282930b4e30d41a182290dde244c3ae8453074e2bd467fc16111952c96224876d114a257c13c85ff0d1a0c2424c88cb074e2bd43ae84530dde244c1a182290b4e30d40a2873d0525302e67880a70f1a1f8435a89250eaa22342f983a10abe10b432386c5022a0a4c5468c0b19fe2c92572c99d0f861d2c6bb86eb1612237c0ca82cf15ca34ec59f899d19e2029c3c687e10d6a249417888f3098a2b7c6b682830f8632440ca874b1aee1bac5848c5511be25fc4cb8aed100633a428d8b33007e0fb463d8c4507322adc65a8cad17fa1b0c62d847d0e16132c1ff813100c6158c156864f0b212b9619f8b33028a169c1a186ef0eba0e9c24c82ad064e193c3668ae4996b2f944fb89fb190a0d446674aed832a2c2446f89970a8a1c2c26583ff0262018c2b182ad0c9e164269dc98f1a1e267467880a70f1a1f8435a892515be35b45e086910c6e215256fc99d05e206543a58d770dd62c245ff854511be265c3e1870b09960ffc09880630ac60ab43278590992326741788cd104020574153802b0aee33c4053878d0fc21ad44928d0f18fa) (ReplayFast.packedGroup 6 0x35de6bb86a913560ee45e3819519e21d2c16785e712fe2ef459f896f1a9627fc6748a49157e326447b86c30aa62ff4214824d066e355405f803f04022bdc5008ac10586029c3c687e10d6a24943aa888d038601f44018051059a0cb464c855308520cdc4ff8abf0d8632344ce82831ad61e041d083d30abe10f4398842d18ce191c14986c51962045419f8d3510722e0c5878705050229cc5fb8c1695ef2bdc3e18a4919ce0ab42b1806302620ffc265870b0a8a2f943a783990dd6359c67a8af499cf2f944cb8591163a193c11488df186a2c2414986eb19ce07d46b34af795ee32642a98429066e02fc100815d054e00ac2bb8a7f14fa292c524882712560e94105882505ae0fcc44287510be20d5c566829316fa1cf408a86c50c8e10b42af83a10be613143ea88491952312419f8ca108fa1c145398bf714ce163a674cd770d522ef44bf85e7059e1d2c6788195178e0ee44d58d4b19d200fc4ce82f119a20804053878d0fc21ad44928a0113fe2cfc4cb8cab15ca32ac6bb86a9177a25fc2f382cf19e206545e383b91356352c674803f133a0bc4053878d0fc21ad449288f3098a2cfc5918bff1ada0a0c4138a6517fe200c28d83ed198e2e0c6688201141a28046a083f302762c945c18a7514ee353c0fd837f017a2b5c4428b0f069e0a02592c293022a1b14323842d0abe124c1d0852707f60cdc2148ad91a522c9455e82c306fe2b5c587828106920d3c16b888512b602f4491805919020a441c38a910282359c5bb8443000a101423c4b23995635dc3548bbd0bce0b3c6788195178e0ee46a58ce9007e029c5918cc714ca06544138d4107e62cd4382883918b12c8e3c687e10d6a24944ce82f111e61314591883918b12b9619f8ae51ada1f0c1418ccf189a200c28d8b33104e0fb40a285a706861bbc3ae83a709320ab469e8c6919fa0a4c161811506fe1b141598ad70c8e09342168bfd0abe124c361852716f22fdc6ae820b104a0fcc44284910f6a0d5c5b88a530326164456786410c9e028c46f827f16122ba42e286ea9a7b2674178833707f60e842af842d0c8e1b1408a8293159a17c41f98d3c989b313441c8a670e09333e4ce878d0fc21ad449282f115ca35b414187c319a2080450089ff167e265c66788030a362ccc41383ed18e20fcc2f88acd052604543628647085a157c24983a10a4e0fec19b8b7917ee33f4161837f056609345fe86c31aba209444283571a0e2dc2638c99d0f862ccc4cb8b350e0a11f438584cb07fe04c4031885b086a2fec2c84d1390721c125b8c70508fa1c2c26583ff0262018c42d843517f616426aec4970efa137c0f58d5c99fb10a46948cfc96f32b645008b7916ee2dc40a08d13070e0a4456b8aab18e2028a6aecd5d028132a602c82bf03bd333e4cb85450e16132c1ff813100c6216c21a8bfb0b21315612685ca95cb26741788bff0a8a2b9269ec58b133a0bc419b83fb0742157c21686470d8a04541498a2914562932587c7df0c82028a6a0cb8312d217c41ad828119021f7c6a08b0f0b9634f259aca7312aa2fdc2c74cab9aee1aa45de897f059e1d2c6788195178e0ee44d58d4b19d200fc4ce82f1167e1d3c1cc86eb161232ac5f280a70f1a1f8435a892519a208045ff8d6d0506359c59a4cab8a8a32ac0ca874b1aee1aa45de897f059e33c45e383b91356352c674803f0e9e1bac5848c5507322f94053878d0fc21ad4492899d05e223cc2628b3f10722c8c6b682831ace333c2148d2919512c8e5918c49185533a6053878d0fc21ad4492899d05e223cc4cb865f19d215143e1870b09960ffc09880631a7e347419f885b086a2fec2c84d3f8a8a1f0c38584cb07fe04c40318a0d132e34fc2148d29170627c42148d2912aa04ec5928d07164d34fe19f885b086a34fa67eca8b03bd347653587051072316259bc1710efe226a593c70510723162654c545141a28046548be5164e205c6b34ca98dd62c2462a8ca910720cfc3828a6b170627c409d89551006146c1f68b25157a0b0c1bf8ad71a0e1c1441c8c5516121bac5938817166d27c61f98969050205c40ef4d0794e6163c09587aa964b2b0c54581de9a9735dc35489ab07722f1c0ca8cf10e960b3c2f3897f177a2cfc6a58abb07b22b546aa803f164a1f0c4b78a4911ee265c2c88b3f133a2f9464c855308520cdc05f820115760f6456a874f08ba0e643758b0911be193c156856300c604c41ff84cb0e16151457a86c519ea191c216855f074217cc6b18d2f098a341c24f85cb050627c2592cc990aa610a419b80bf04020574153802b0aee2c94532833f194232c43628647085a157c1d085f3098a2c84149873d08fa299c3824b259932154c2148337017e08040ae82a7005615dc55d83d915aa1f0c4cb859114fe29f45258a49133a2c94216855f09260e8429385f31ac634bc2628d07093e2c842e5828305261cf40a285a706861bbc3ae83a7104e24ac1d2820b104a0b5c1f988850ea212444b4835716fa34745c18c490501347619f8ca1093211f415687050c9e29cc2c7861f11be028c58486eb1aa223040a0890d16ea11e42518964964b1f0c6468ac114fe29f452486470d8a201c658833f164a04541498c3504522c74156856300c604c41ff84cb0e1611f468e87049a9735dc1dc82cf133a2ccc6a5870508fa33f43e1870b0996)) (q (ReplayFast.packedGroup 6 0x334429384789ba31a1c23c4a5d900629740ef4c9f993e200a6e7c80300a201f26e6c84903bd34a669481de9b9700fc214865e9a8300fc3ea87a89ab735046ad49e38a6a17dc4f14b538a6a0d945a94dc98a6a246a6e3c5350129371629a87c8952304bc26b8a909b8704bc4b34dc188ae174c0884dbf88ae06d45484b7d88ae1b7c5be4dbd88ae0bfa6ddc45707cd25de1a385af12ed36e61a380bb16f936de1a382369b6b0d1c12849c1818604f44e04db3818618026d8c0c3040536be4638833138136b646385fa973713541108b9a949b13542618a4c9b5713540c38b7c9b5313543974da789aa05ca6d2c4d510e9368e26a891895870dc429d8ac29b430dc422381109b3f0dc43728a4c9b3b0dc438889769b370dc424e4d9986e207026cbc371110d36561b884649b27173c1944d918b9e207a6c7c53f00322d4a59ac53f10362cd26c6c53f0df5362e37583e308a5362637588df1611314647b85f90722053267ac8f70bf233d46284d878e6a20c45614d858e6a003c5484d838e6a229c5cd4a638e6a140c5314d818e6a09ac5264d7f8e6a17b45be4d7d8e6a103a6bdc7350315282e0698a0a9adf0b945a94d798432270250ec4711381335641587a4962f049c59a4d238a462cd26b9c537166935d609d8ac29a230bac5614ce388ea2b0a693c0a5022131e63e28a90941f0ecc5cd4bd58fee298a651c18f149934de4458a4c9a6316245be4cc58f36239a543c1c3111932e63c680a6997b0f8c08e4c5d8906317261fc84318bb0edc5694c1b97ae306a6b3cbd70aea2fd416c84cd00b22a8c44c4c8197ae32026b2cbd713ca2aac6b24bcd979a2d8c0e884c70a9535465e28d5097c32f846b34be397c61fe2652cbe30a09350e5f080049a032fac0304c0397d60c1a5edcbdb055d29565ed872a9a1b2f1c3294c6f9782224a641cbc10b25332e5e087b095fb2fb42e14ce197ca08c2666cbc7006d32d65e6851098f72fd437a4c9197c21da256fcbe1027d34ee5f082ec991f2fac3184aa597d61df26a9cbc5078d302e5e2808698b72fac24b4c7d97d624aa630cbe30fb534b65f180ec95f32f5c1ce4aed97ae248a595cbd703f52b9e5eb805898d72f142e2497792ee1082622cbcd04492c9e5fa859a93e32fd40664d1d978e251a69fcbc7065530ae5e282bc98e32fac0e64acf97ea0c2a529cb570f312dc65ed83e89abb27943d64b799782215267ecbdb0da131a65c2806e9a7b2f5c3404c4d977a1e72667cbc1032d33e65b68cf8962b29cc58a4b3593ae07e258fcbe1163d34d65e58d349ae32f5c6b84acd97ae2b32683cbd11a0d30ee5e58c3a99672f846594d5597ea3552624cbc518912e065208b8095ef29b457b4d2f9ac634ba5ffcbff07452c965398ba71629287e0a088530fc131d65068a7914ea30c463a8a1f07cd33e65e882430a5d319e583851718ce0ab40ca4c39979a1d02538ca710c0628fc5894b23979a113256bcad706861bbc3ae83a702c206544658b070a2e266c4d0827316461642581cc8b0d3a1f0c0f2850f0a8a2c0c3858229099630e41ff8cf9032930de5c18bcb044e30da609cc130f6932c61a386c698ef1f9c4e38ce892e311e43f086870d6931462d88299084631444b8896d18ed31466288cb099ff1bbc3ae83a719fd2b560ae8c858402334666880bf066e32141598ad508522c942a94ad79642169c3e14d4f866e0fea645c7c31916303a4bcc9790c3a200a4bcc8b712f12cce31480891a3f13c425685d71a3d2c860a28d419a822c846568b32964b32b41784d4199322c824bcc36d0b1a04a4314808909e212b42eb8d1f808a1a7458e4c5998b21a742878a2b05252c36586819498b331640ca4cdf8caa337c21e4b03986a0a4a606cc0d1a3e2c0a606ca2905252c3621a8b0c960731640ca4ad396062b4a6b1ca011412358a663ccc7181a25e44b68d6c998f25d45ff88f69adb24a45884bff97fe35b40678851069935b66b687bb0f16033a6b6c00110de0d325ffcbff1ada00042b9834c9adb1eec18e80ce97ff033c0ac834c964700cc3664ae597ea09fa583cc35045228ac51486171226210c58388f6962b2f442c74c8d8e5215a46464c858852321458a8802991b2f2c5c18bc1191a1ec2655c5a7068532b65048a07140632b2582cb0504e52fee51c8a3b0aa92bce5e28238981f065421a8c0f17f62bca650c39f084d31263598b91118132a65e3804a99eb244c2a74af580be0e8c4948bf899cf2f342a54c178eaa2492587c6b50fc134d64dc820e997f32fc1614af797962bda590c55308520cdc05f820102ba0a9c0158577100e1cf436282930c8e2c8421684c50abe17cc1d04cb181ca108c3e8882312d62b4a56ec9e1195b32b4571caff1809337e66f8ae2963f10f44ec89dd1406281c58f8add0b960a0c0518b750349327664e856299ef0f64361878119ed319e19386cd04e52ff65398bd10f552b8653c8a75155a16b43a34c0794122c7c60382c2963707942a24b1d98b2065261cca4b14920c9c61c8b1d108609cc58386cd163623da56acabf1576093456a8bfd15c1322e06d8c8a9ad7115c1ae4c8d98321eda57bc771187535562038b93113126de5e88b6d135e26dc2974ce997a22db43e98b630a5d352e5c187b718322c4a60dcacd18362c4a619c35718662c4a4d5cbc513060af2682cd0503b9) (ReplayFast.packedGroup 6 0x32ac7368cff1d5a35245b1854503ca32e45878ceb15762afc695890113a6369a75fcb6313a633e26d3ca8f198a3a046d38d249d7b3adc64e85f30742332471b8a7d19d62c3c65c81e50a8a3522594cb39132635ca6d3ccf9180a071c6004d2d902223a41044eb99d72079465c8b0f1ab217cc1d08cc91c6e33ac6558cff157e29fc75a8a8f198a3a047238d2517ca2c1c53d8a75144a34b475c81e519723adc64e89ff19f6097438e8e6c9a5b30146968d5b04ba3ab407589350102287c6e88da718a934b655f8abb1d4933ee5878d590be60e846648e3719d632ac67f8abb14fe2a3c6628e811c8e34945f28b0714f629d45128ead01d624d40408a1f1ba2351c6d3ccb308820e0c6d38cfb1a5a2ca41588e069d773abc6ab4eb98a8a3ad2757ceaf18113ade5838eb318213ad65838c111a923274759cc97132e398a758cd4718aa3abe4ff8c049d5b250c6ed8d8b1d57265c6ea4ea988de2bba753c99311d635ca752c4e9062e3a8e6028c009d432a345448e909d3f307c5954e9d99a637ba56ecd59151a2a24274831715ba34a46434e9b993a377a74cc9a1133e28ac5128e89184226345bc874b1d2f260461f4e95945630d45128c5d98a225bc4b9897518b93a4e4f08d2915b13a464f08d29190d2dc65468e449d1732e44d0899f19ba337c37b8a2b144a3a2c4c68989184230fc08b849b1a9a261c14b868316e13a3e51a8bbd15993a2e66e8cdf0d22126c7458d4c9d1b327458dccb916363522745c44b13aa2de2744c9a1133e28ac5128e8513123a1e33c8c3e9d0b272408b8b789c8f33145468a891c8d3a0e6628a8d1b9a3502662cb1d182e2ccc5878cc49d032a1c5468a5c9cff092c6f64de7955601b46f34d2d94f629dc6964e7d950a321a718ce31134626746ea8b089ac7358c57f85529cf732b42a94e79939e274c7368cf29cbf2ecc2d6884d1732397a6d5c92900be2ffc6d54e77975a37b273ac4951bf139ce4308dec9ce32a2c6944e6f933a268c64b8b049cdb356c6a449bd96962ad41a38261016933863c281c715c538064c489d1084a1a44610811712fe2de45a78b6d142a380400a8ce1137a278c1b48e1299c32d1c00f8a1c9a8733646a1840519c139ae64b8b049cd3137c4138291165632cc39c8b0a9ccf377c5844e659a4a327a731cddf189d39864f78a1c9cbf13345724e5d884a0ee472dcdd5189d395e6ef8e569cb32a6c6ee89971609395e5848e4d1b1139565348bad186d394e65e89431baa265c4bc4e5192de25cc727c9291bd539364cb8c969667305c5998b0f19722c0a725c8011c2539265bd8e129a57127c6954e4793c237346494e459a52372a721cc4b1911331665c8e2698c31ce46304e259c4a28245038a03198a349455c8abd1a1539066ef899d161138fe4ec89db0ce231c271ec9df13b227bc2434e3b933a37745824e2783ca34842a28ca71c4d38e65838d849c6f26745828e31134637546278b0719ae325c2a28ca69c5f327466b8e2e9c6b29045218af29c67281c5018a2798aa351c55b8c0499eb33d451385f90c2e0532513ca23144e2c42718ccab19fd38be2a28d489c5b2e946f94e2b91b23822714cba514ca092c11e8df3182a2ff2713c99d18cd2fe66ef8c4e934b269c4d28bff04122fe2712ca071406127c6204e239c46268c64b4e23933a2c125e5ca6b19e62c325fcc92900be2fe26a5ca6d1796352a61fc05f08d2208c47b8391187d317602f8469104617e40248c5c9c432db45e8837b0a5d34262408bd71a11387e4dd86ab0b2e23f270ecb4b0a6a19f43104e1b9376030c0cc88fc9c3326ec2e7840111f935765a4853f0cc635725ccca0d0e6a10fc5cc4e17956a1cd436b80b49c2b2d240d78d5c9c272d240cf8d5c9c2326ec13d88fc9c1f283415b8b989c1b283404e8b989c1728342e68b9894a72abc0e98a5298872abc01a8a52978329b45e58bad147e2e0c5e0861508de1f7c6218280966f2e0c5e58481166d346e50685ad1a3538265218bc30225381e5218bc30ba92fce5588bf30acd38165588bf302cd2c664dc8bcb1631380e5f48a7f01592c064ef8b009c0327645f381849bff2f3c0484dfd96da2f442974dfb979203ea6fccbd114e613226fbcbd114e6223a6facbcf04092fbe5f7836a9be72e0c5e587b698db2f2c6364df197062f2c44d4a2d97962e0c5164def97962e0c1404ded97962e0c2674bd994f22f6454186e29bd7017c23488230c2e30fa5c0cb450e6a1a6c5c04de9968a150c5c04ad39252208c4578ad298d32794097883718d1379e4f284570a8231a26f2c9e50e6a1a646344de393ca0eb46344de193ca050c6344b218f8606c459085a70cd132ae3e18b21195532be19f8caf074e126264bc195192e164254dca9b032933fe67f81949bbf065415683269bbb065421a84b69bb709cc375857d08a52c2613986eb0d9a2c224bcc2730afa04725cac2c307b2028c3618b9512f2041425d49798e9225e26abcd5705853766161832d05992b661c3803f0e2e1ea26a7c38705e22b646a74dd7870e00fc56c865e990f321c1c34c9399260e1a578c2f1007e2bc41fd4c8585e210a46a74ceb99d60bc2599cb3305ba0bc268fcd1f04760502596c141190a2cb256acad50b8e086a66bc29319ae04526eac0330b21374e1ec80a30ad61cc2685cd0b07b1315662a80a299a3))))) (q (q (q (ReplayFast.packedGroup 6 0x7944ff8ead197230240758ae09d1f060c7368c9d1d6d3a367468b1b193a3ada746cef11d823a347478eb7193a265c4cc8edb145630d46ea8cbd18a22b340f285451a913af65878ebd0a892b3665c8b0f1d9e18dc7414e8f9d1a2a3c6628e811a4a32b47788997133226747608bdd17ca3b6c58e8b07145629ec53a8c351d6e375464e8cbd1da231444c58e8f159a356c75a4e8f83ca2c0c6898ceb11023ab459c8d7317ce3a3c77487fd1dca32cc36c8d1e9d7b32e40f24e8d9d822f946ac8da799322f745158a291d1e34da656ccad1636327475b4cad9d8232b46d381771d05369e6d38ecf161e3a3475b4cad9b4e32b45478cc51d023494778899d1d822f745f28ebd1d723adc64e8ed11a9224042a281e519722c3c6758a7f15762afc75f8c0518023b1c56b8bf71de9369e7628d589d733b6c75c8b06995b3bc46568ec11b4e07942a28eb71a92327277dc98b193a3b4469c8ee91dc934e65f384df1ae62d0468f4e9b997a352474d4da7932e26644ce8be51db628ac61a8cb9161e33ac53e8dd5197a314477ccbdd14ee29d40b28ad701622b445de8b2a995b356464c8ec117ba2f9453b8a2b145229d469b8a35177a2caa77bcbe709be35cc5a08a1e9dd329dc53a8ee89de32c1c7318c9d1de22c6c77b8cad1ab217cc1d08cc91c6e3b047788b071cc6327458d8ef7195a3be47788b071cc6327458d8ef70306356c6d34ef99d063be46568d590be60e845838bdd17ca3b6c4a18a7b14f23ad46758d5b14fa2c0c12e8ddb01d6159469c4ef9961e32e40f285451a9132b65838e63193a2c6c76d8943151e32b464c8cdd1a922cbc6ab8ec91cda15141d08c0504ba060c0f289ff1bb632e46048b0f19d62dc40758ae195c2287a77bcec51ab217cc1d08cc91c6e3bdc7628d59160e398c64e8ceb161e32e40f285451a91369e5838e631a92327277bcec51d823bdc76d8b07151e2afc55d8e63193a33147408d251da224044a18ef10b02376c5b189d31b4d3bde0bb8e829deb3404779cc2d0d152c6e7238ea11d9e2c3c58d4acd99722c3c2f983a119922f741be8e3719d629f453f8d011d1e14c2774cee901613bae0758d389de33b6c4a18979160e398c7788eeb1ab217cc1d08cc91d2a3b045ee8be519722c3c71b8ceb177a29f456682d9185a059456b4ef183ca15146a48c9c9ddf1e14776c1c71d453bae7608bdd17ca28ac5148c991a6e28d45de8acc9dd32b445de8b2a9dcb29e453a8aee95af29e453a8aee9d833b0456b8ee51dce3b944cb8edb1baa32f2773ca8f198a3a047658d251d2a274474b86911da2327475b4ee5960e398c64e8ee515ae3b047658edb128625e474a8cb9161e2f946558ec315ae2f946ac8edf15ba2dc2772c1e50a8a3522771cc0b15d227c2770c74b0cf20822761c5f3074233245de89d11db6250c4bc8a8f198a3a046928b071cc6327476889010d22313c71b8dd519d63a6455d8abf1bb63b646578bab14ca3b0a76cc9a1133e28ac51281f1059e30fa761ca8f198a3a046928ec30fbe369c5b28eb09d9f32b464c8cea9dbf32645de8a77145628a453a8d37146a209c5954edb995633fa56bceb7193a2b5c0f285451a912b5e56b8a8f198a3a047608ecb1a4a3adc64e8ed10d2239b476d8e951dbe275474b4edf977a3b0474a8d59195633fc5f28b07189e3b7476f8b7095af17cc56b83a1199238da56bccb9161e2a3c6628e811d823b2c6928eb7193a3b443488be5160e3ad46758d5b19322b5c6558cff12863b3c6558cff151e33147408ec11d96349464e8ed10d22265c6ea8cbd1d2a275474b4ecf989e25e46ea8e95133e3b3c74a8691160e220475689d51d313b3e7418ecf1d5a2e9c769820914ce2ef41678ed9195d3b7e6558cff19322cbc1d08a77145628a453a8d371baa28d47458b2a9dbb2c1c5158a2511023754756899f13423a1e3a58e869db732ac67f8943197a25e44cb8dd49db33b0c3ef8ed789520dcc76ac7dd144d3b4e65c8b0f19d632ac55d8bbd03e232bc5358ec30fbe0dcc3ee8d469d8729dc53a8e9d15f13b3e7608e9513aa3a62768ccc51d02337c7128cdd1a9235642a281e519722c3c6758abb157e34aa765ca091c8e3a8464c8ceb161e32e40f285451a92327475b4e979316266c4cc8a2b144a2de46878e969d833b046568c991d963a846758b0f197207942a28d49193a3ada765cec119ba32ac67f8c99165e0e846568b07151e3b2c6048eb7193a35242a281e519722c3c6758ed11d8232b464c8ecb1d6e32746a4854503ca32e45878ceb195633fc5838ecf1d863b046568c991d6e32746a4854503ca32e45878add19d53b46736825d03063ab45b880eb15c2287a4dfc9bf1ae52b8651f8be514f629d42d68cb30ffa36ec2378ae09d9f33745478d5715fe301466f890116c6274c67c4ecd945628a453c8a75186236ec69b4ecb951e3b0466e8d57193232b44ff8c051d8a3b2464e8eb69d9332ac67f8b2f07422f945838a8f145628a46a48e6d0a8a09740c181e519463ab465c8dc3161e33ac5b880eb126a020450f8dd1197e2edc3f78ba90b7a2b92763c58316513b165478cdd19c2355a761cb711d7316047564ec1998a3a045838a8f1ab2391c2f98d25074233247608d590be60e846648eb914fa38dc75b8ceb193a2c3c65c81e50a8a3522760ce830b02060c71b8eb7193a) (q (ReplayFast.packedGroup 6 0x3ab24d9cb071cc632744d98e89160e398c64e8a8f198a3a0458d8d250be60e846648e371d7a27fc7418cb9161e33ac55d8abf1c7d26ce0f285451a9133a625483731d4538fe1b98e3e93ff3b4c0c18eb513a63a242f983a11da627fc5838e63193a2a3c6628e811636349476882131d72060c75a8edb189e375448089a1133e2d8c67481d1136630ac59e8bbd1a5a327453d8a75195635245908caf0a8a092c5cf8a6903ca37cc65c866f143e3074778c39909be32ca764cddf1b153a267698edb12862c1c6ac8cdd19be24047448ec9189e376c77885651ab23a847698b711d8a3a3a778cc211de23b6c7478c771ba93bc64148b709d933a2476d8943160e3b246278ddb1da630846ac8cdd19be24045478ea11aae3b6c6ea8c771d1e2dc41b984a915c53b266ac8cdd19be22747508a8f1aae3b4c4ff8ec903062dc47788d03180a0dcc57f4ec99ab233745478ea11aae2c1c7318c9d19c239b2778cd59151e3a8466e8d570bd22bfc2548c049d133b4c2c0825d1d6e2dc464e8add1cd93a763ef8e9c9da73b4c4cd899713323b6c5838dd5197a3a547448ef118423b6c76989971baa32f474a89c9160e304464b8c9d151e33147408b1b1a4a3b443488e971d9232944408acd03ca15146a44ca59de2308476d8ed3132e375465e8e9513922c1c6088c97193a2a3c6628e811636349476886911d2e3b245158a29194a3bc46108edb1da6265c6ea8cbd1d2a27245838c11192e32745478cc51d022c6c6928ed10d223a5c5ee899d1d92157477d899d161e33ac77c8b029df732e45818ceb1df5329669f8acd09fa2c0c6c04e89944a3ab2765cd451a393b4e6668e951db62c1c6278dd5133e26847698b071cc632747648ebd1db6313c6ea85f30742332471b8ecb1de2333474a89ff11023a0c7448acd03ca15146a44ed3944a3ab2744cc9d1d12308464e8a8f198a3a0458d8d251da21a444cf89a11d0a2624104898713062e9c44e859d0be633ac5818ed3123e17ac6e8841b194a31c450c8a151da93a265878cb903ca15146a44ecb9d963b2475a8ccd1d2a3bc461085f30742332476d8943198a3a045838a8f145628a47318c4f1c6e32746ea8b1b1a4a3b444808c771bb63a247788c9d17ee2f74764855d15ae33ac5878cb903ca15146a44e899a7e2b3427e8b031b012b5e53e8a7f1a023bcc56b4ecb9d923ad47788c21199a3a5476d8943198a3a045838a8f1cc6313c7658c9d1baa349475e8ed10d223a246ed8ee7193a3b246668e951ae232ac7614d71961e32e40f285451a913b9e38e8e829b4f2d0436c8d729de33bc44cd899713323b2476d8b071822375464b8cbd193a3a5475e8da71de2265c5838c11192e3b6c6ea8cbd1d2a266c4cc8ec91dce35c464e8ebd10be3a0c2ae8ef903ca15146a44d71944a3ab26d3ceb51b4e217c7418881144a3ab26d3c997160e304464b8c9d151e33147408b1b1a4a3b443488edb1baa32f44ea8e969df3267465c8b0f19d629f477c4c6788b63362778cec9199a3a5477880ff10be2f742f983a119923b6c4a18b0714ee28ac5148a7518ce3af47418c4f1c6e37544cf89a1177a28946ed855d16560fdc3a98c291b4e32e45818a4c98cf32746334da78be60e8453b8a79161e35346758a7f14aa18cc5ed4ef19de232e40f285451a922c1c64e8e629de33b246668e951de2369c4c689ff1db633147408b07151e2c3c7678d711c8e32746928ed10d22227476e8ceb15762afc6278dd513aa2de44da8c710bd238fe2548ea29dbb276c4ec8c709b4f369c6668edb160e3b3c7418edd189d369e5878cb903ca15145838d49193a398a778cec913fe3ad47788da7198a3a045478ecf1c8e34946b88c9d1da2227471f8ceb15762afc7524da7961e32e40f2854518ce352464e4ef19d9233147408a8f19563bc464e8b1b1a4a3b443488ebd1d06369c7648ccd1d2a274476d8b071d86313c7568e991ba9369e5878cb903ca15146a44ef19cc62c1a6b8ce63160d3ad66ad8eb49d8715747614ebd9d9e3af46a44ccd9db6250c4bc4ec99d9233346b88ef11d2a262c5ee89971ab2326459783a119ba337c5838c11145628a464b8d371b3e32746dd81d51a9215140f28cb915ae2f9c77b8d731a3a369c5a08817143d3bc64cb8edb1baa32f2764cd71199a3b240b28e949d93265c76d8dd519793a1e59c8ea69ae333346b88ccd132e3b6c74a8dd5197935c64cb8d5919ba337c3488edb1baa32f44ea8e969d1737e460a8e7e999b33345b88edb12862c1c62789791d2a18dc6ac8eb7193a35242a281e51db6375464c8a29145634dc51a8b2f074232ac5de8ed91d1635c47438cae9d3b3a746b84cad99a634f2743cd5919ba3a8454787df0fba32fa512ca2b144a3a1a666cccd1db6250c5838eb7189e25e464e8e951dba39b2666cbd11ab232645158a29199a367c0ea8d3e999b2f446ac8c99145628a46cf81d5199a157476f8d589d1b2d9467c8c0500462bfa4ffceb713fe2c6c64e49ff93fe3a346568e8e93ff2a3c6628e811a4a3adc64e8ed113fe3b242f983a11d1a32b4778899d1d822f745f28edb160e29ec53c8cb9161e3ad46758ecf1ab629f4741825d19f63ab47638eea93ff07942a28d489d933a346568ef1133a3b6c5838a8f1ab23a8464c8cdd165e355c1d08e8f16e23adc64e8d491d9239b42a28c0504ba) (ReplayFast.packedGroup 6 0x28a45de8ead149a0fdc5954b7196e21c543548dd5189d3b4676d89431d2a32f46ea899712f12c6e4f98e129d733ae458d8c9d1d6d3a263b88dee9c9327cc7244a8f94de2c9417b8c329d733ae45478cc51d02349474485f30742332471b8eb71a5a3272750cb9d1d413a2675c8eb7193a3af47418e891da229bc4d98a3f05c22e4c0058d6b177a2c4a5c9ceb91d6e17cc1d08cc91c6e2fdc64e8eb91d123b445378a8f198a3a0469289b31bee2c5424a8b93175231d475885710c8227fa768ced1151e33147408d251d7217cc1d08cc91c6e3adc6968c9c9d3312a41b98d609da32a3c6628e811a4a3b4474c8bdd1d723aac74a8bf70be60e8466489b31db62c1c71b8eb7193a3af474181651dc2375462789991336262c69c4ed19da2327475b4d399a723bcc3a78a251d593b867448a6713663b6c4a18b07132e3b845de8b2f1bb53a6675c8e9917ee2a3c6628e811a4a3b347688c9d1d6d3a667418ebd193a3ada766ceab1d2a3a244d98edb12862c1c34889d51d9a313c6ea8e9914ce2ef46ed8b2f964a2cbc5954eab9db632f47558ccc965f28d40054e899d122c6c64e8eb69d133ae475a8e89151e33147408d251d6e32744ce8b2e9d132a3c6628e811a4a2c1c7318e8919393a6e53e8a7f18053a2675c8eb50be60e846648e37165d29ee5b18dfc965f071c3c289fe966b1b645a08b3495bb30646f94d3994fa33ac69c4c41893e071c3c28c40965729dc53a88270e9e2caa750c23d17f93ae675c8d5919ba3a845478add1aad3a364bc8e949d5f2ecc5cc4eb99ab2337466f8901151e3a846ab8b711d723a3c7578cbf1d1a39b464e8eb69d5f3abc6ab4eb99d722dc46ac8c99165e0e8466e8cdf14f63a246108da71d36264c6ac8cdd1d422a3c33f8cbf0c8230245dd8c749327287c65c81e50a8a352464e8eb69d373a246108d591d72337466f86911d36356466e8cdf1d723a246108da7132629ec5b88c99165e0e847508a8f1dee287c33f8cbf185619046048aad1c193a266ac8b711d12341466e8a8f1d4229e453a8ce11ab23a845b88a7b19ba2a3c320845d197d3386604841f15de30ac12c4e8994f6356475c8b7119322cbc1d08a8f1d4233746ab8cdf13662c1c53c8a751b4e3a246708b1d14de3a7465f8ba90cfe0b5458a8a1f001632e46dd81e5186215146048d491d8e32747644e9d951e3a846ac8cdd1d3a355a53dca7b16e23a5c1708a3f136629a45718eb7193a3b7c7364a7b984229ec65c81e50a8a352464e8eb69653308c2364e979ab23ae466e8cdf0d223a5c5948aff1ab23ae44cb8b7119322cbc1d08cdd19be26cc76d8d051de63bdc4c58e951baa32f2594ccb903ca15146a48c9d1d6d3a5e6108a7b1d3732e40f285451d363a544ea81651d2d29ee6ac8cdd19be3ae46d3899316e2326459783a1145629ec5148a751dee287c6598a4d08813bce53c8a751de62bba682c82716e12bfe6ac8eb916e2337466f869115fe3a6c2a281e51972209c6824e899ab2337466f8eb91b4e2dc43488c99165e0e845838e8907322dc2744ca1f197207942a28e9b1a923a2464e81bf0e9e377c5948d8a9a0b337466f8da71326326459783a1136629ec53a8ef71a0a287a757c2a104663aba706cbbb1c192c765b88d5919322cbc1d08b1d1a26079465c8399143d341662d8d0519652bfe74a81651d11369e4c98da69d133a544e48ecd9d2e3a5275ccb711d4235645478cdd160e3ae47318c9d1d9a3a3c7448e6c9d9b35645838e63193a32644d98a8f145628a453c8a7514d23a247368c2b04b230c468884951bee36043304e899ab233747508a8f19c2355a571cd59193228ac5148d37194635ac6138c6f085637da76fcd5919ba2a3c7508ce11aad3b165598ae49d732dc46ac8cdd151e3a8475c8ec516e23ae46ac8cdd151e3a846ab8edb12862c1c76f8e6312f22b8c6708e891cd92b8e74a8d591d42337466f87b919562a3c6ab89b313de33844ea81651cda2ef436a8ae29dbf2dc476d8943160e376c6ac874f1dbd3b167628e8f1d9a39b2762cd5919323a8466e8a8f1aae26cc5158a2914f229d44138ce11cda299c615825915de107c68884951bee36043304e8f9d12355a615cd59193228ac5148a4c9d9b356466e8ea1151e33846ab4e89878212347574ae3995e2e945358b15001634546f78bed0fbe31fc65f8a1b15c53b864cf89a11dc13a762b88ae38c822b8a746c9d31d193ae664e8e63160d3bce7798c5a9da72e9458a49ff9a9215140f28cb9161e33ac55d8abf1d4526ce4d98eb7193a2a3c6628e81163634944ce89ff1d7a3b4c75c8eb503063a0c696cd490a8a079465c8b0f19d62aec55f8ce89d7333147408a8f136627fc75b8c9d1636349476889011d7a32ac4cd89991da6274c75c8b631a5a1c7467c8bbd195e3a0c07781c714da0d0474e8a269d7327fc75b8c9d1d7a3b4c75c871d1d053a765d68e9c984b309466749ff9366266c4cb89991da62c1c6088a8f145628a46ac8ea1193233746ab8cab13fe30845348e891a5a33847668e6d192e34dc6578d6b1a2a28fc5de8e2d09ce38fe2378cce9d9b327475b4add89520dcc5714e899da63adc75c8e89193a2dc456e8e6c93ff356466e8cdf151e3a8464c89b31da627fc59c8ec71d4e30247668b7093ff3adc64e8ed31d723a245b8871d1cd93a2676d8b0704ba))) (q (q (ReplayFast.packedGroup 6 0x29245258a7d15062afc5608c0f19123bdc4b68cd70a8a2cbc6a48e51162227245c68bab174e2e846798d1318c627141678cf514d228fc35287291aba24047108bc7199611bc333895d002236546168ad11bea14645288b8e9abb332466b8545181e32245608abf15762a0c53e8cb9161e305c6958cf71a4a327c6ae49c995b2292c5248c7519722c3c2f983a11992335c2a28b2f1ca22c446a48ef712da303c5608abf15762a0c53e8ecd1316272467a8a690e5236746468729147e29a45de825d199606dc6138bf7162932366898c8d1842271c5b68901026e39445888729147e29a44bd8bbd168e2d842378ccf0cce257400881b71ad6326c6ca8d97185a2bbc28c85a31386294452f8d85143a3a340ed810b0c2234d46fe8df5137a2fb45e38b92991b33cc2b48adc9b3b31d465c8b0f15b217cc1d08cc919ae15145978ef712da272467a8a4b14923944588872914d235246078c8915822afc55d8a8314fa3b344c58c171a5633dc6928c9f1b3a308465c8b0f182e33dc5608abb157e34ac5de87291396349464f8a3f14d225fc6a48c0f150629f412e8c8d19963a84679895d00222d6c43d8c2d166211bc6a88aef0a32287c2d189c319262dec2228d351b6638526cecd131aba33cc2b48adc97e72d6c5f94e8585ee29a46328a309abb30844e58729147e29a44bf8bbd19722c3c60b8b6108de333c333895d185a2bbc28c85a30522270c6c28c93143e3a345bd84450c223574631813317e721ec69a49c998ea32e458785f30742332456c8ef712fa25fc4bd8bbd1496292466b8545165e39445888d49193a303c5608a8314fa3b344c58c21139235dc1678b0519e6325c53285691876045c3378c73185a0fdc5f9869112020a0c7428a65149629247288b110ad230ec6178955184227246ce8bdd16f22f1c5fb8b149d0b344c5ef87e71d0a37f45ee8b4f15de34e41488be5143e35a466c89fb04a638025f9cad918ea32e458785f30742332466b85451a92303c77b82cf19e629945de8ecd149629245978e51162215a461d8c7307ee19bc64e8d77160a325c4bd896d1582262c5f98b0f104e364438a8ece9b232c3c6108117139217cc1d08bdd104e126c5bc8ecf1a9a18ac34182971b22364c5808cfc97e734e46ce874f1a261c747674d9d94ca292c5248e51162215a461d8c2f12aa31cc1fb83491b3619bc6168ac1157e2a0c53e8c2115de34e42d1884f01e6247c2f58d851b3a10ac5fb8df89b3b3674308802917e62ff438c8da0971308ac14d8e6a97bf10941dc8e6a99ef2afc55d8ef39402281467b8ef29d43299c6078c8918c631947508bdf12aa2e246588eaa9de72a1c4f08a5d193e3bca670c7150d5239aa56ccc7519722c3c2f983a11992264c6754ecd98ea32e45878ef70be60e846648ecd19ae2b6253cc0e700f6396a682caad14c52b662a28ca71cad3b3e55f8abb1a56350660b8d4115823b3c64f8d2513c22b62706cb0b1a752e565ba8b94985715a46f94ef78be60e84664899319d629245258d6d1ca22cbc66b85449ca339444ba8c569327388c64e8d4919ae1512766cc7519722c3c2f983a1199225b466b8545177a1d2c4748b2f19ea29a451f846f1d9a33ac5248a4b14fa2a0c5608c0f1ca235245888cf30e5215a4667895d002230b46178ccd95a22bbc636884f1a713b362a28d49193a39ba597cc11165e265c6a48c9d192d296e5348a5a965f352464e8bf8944b15a44bb4ef3950a324a69cc4811902342471c498b98a6303a770c2270e5228fc5348c37191a30bc00887f1199e0b846864ecb8fe225547654e2d82e23612765cecb17f9363e4fb89fd1b1d2b7651f846f0c2a2b746674977974a25da746c9311d1925de4bb8e2c93ff37cc4bbc2c91bd939a61cc8e6894b7089c5d28c8c98eb3af46908e42988728fc1708581162528c651f825d169635ac5d3800b17f931a6600802318a92d2e2378b12971f326c5c78a63155638e449882bf0aaa367454b8b4a97272cc45688b931aa231a42f58c2d146228cc18f85551a7a168c6218e39141e130452d8c7498d32bcc5748c691c7224c415f897698eb2f6428c4b9398d631245cb8a311466298c2aa8ae715562a5c71c4c699556168c6344b4b89de28cc5734ebd932e348475e4eab8c223aaa5efca67174e08f43088bfd17be2bca70bcb4b1c2d26ce5578ab5141d293608782451b39390e7218b0696e3314c5834b2b9822390c6ee4ed994ca21042b48c3a9d07210461d4ebd98a62a6a61fc929187d38865ac8e209d570c3461c4ad99a82154c6e68a8515b13a3615f8d9c9adf27dc4fe8d6e9d2b05bc6024b079bba2c1276dc6a514d22eac6464e9394d22d545b08c3719e539467288c5699eb394467a4e3b98a638ea662ccc5151a2a247494ed19da23ae476d8b071d2a3ae476d8943132e138c7464e959baa32f462785b31d293b4675c8edb160e30447688eab1d2a3af47558e951d722f1c76d8b0718223a0c7558e951d722f1c76d8b07084a32ac75a8eb71d5a2e9c5de8ed9165632bc1fb8a6b1abe2fdc58a4e839baa325c6c58c4f195626644cd83b91d6a2e9c5de8d77165608241fb81f11abe32bc5358bf716493af675e8eb90e2a3a0c7678b0f197207942a28d49193a3ada75ecdd5192e327475e8e830d52313a768ceb91db62c1c7688b711ab2326476d8b071456) (ReplayFast.packedGroup 6 0x15a44208a6518760d246148a8314fe2eac65c89910d2235dc6378a4d1a9a03fc22589c90be60e846648cd70a8a2f145978daf1d9a31d460c898b1a42363c67b8bab108235242b48a65187630bc4aa8c9d17be344c5fb8b14939327545bc4a4d821e091424d8a549be717cc1d08cc91c6e33aa67bcc0f1a920b3c6794d8f9b1e33dc5328bab0a8a2cbc6d788410ad237cc3378c1d15822a0453e8bc71972264434885f3074229346778d4d1b4e31bc4ea89c89b1f17cc1d08cc91c6e33aa67bc545181e35241678cf29d9b17cc1d08cc919ae2f147668a3f0a8a2cbc6d78cf714da089c71b8ceb15821ca42b48d8d88de363267bc545181e352464e8cf311d2395a766c96d0a8a2cbc67a8d49193a1d2c72b4b659d622d9467c8ecc98df2c146538c96962f330463a4d3b8a422edc69d4bc5961e32e475e8d211c85306660c85f30742332466b8545178a2c5c6378cf7161e32e475e4c6f98de363c5a98bc5132e2a6c644899d16662a1c2f983a11992335c75e8c4b19722c3c5348ceb14fa29fc55d8ac11b9e37646468a690d4a28fc3948ccb036e309c5fb8b24991b344c6468b291d9d2c5e75e8cb9161e2cbc6d74c199dee2c3c65c8c0d18b22e846d6ce511ad931be5a98d8f0b0209745e28997153632244ce8b33150e17cc1d08cc919ae3af46258cb91a262c3c6758abb15823b3c6e78c8d1bb12d4e5e2899d0be60e846648cd70a8a265c54d8d8f18ea2d4c5978ceb1d7a352453e8a831582327472b8c6f0be60e84664899d166633ac66b85451a9236b45608a87157634ac5348c1914d217cc1d08cc918ea26745998ceb19ae15146a48dad15822a1c6e78dd9157634ac65c8a8114fa262c5978b3f13222d1c4b78bc7162e3b3c0c183411a2623a46858cf308d615a459a8a1f14ba0e64636866f18e630741fb8cb31a12228c71c4c19983201ec58b4c199d9e23a467985690192297460c4c6f947e29a43948c6f133a2cfc63a899100f623ac74c8d2298df3b3c1708c6f05c21ca45348a3f030623a467982270ad23b846678b8d173e199c4ae8011193636546168c2f1bea31b46ce88bb152e294471c8a950e8d31be6378c2308da2fdc74d4b53978a2c3c65c8ebc9833320c60c8c6c962f31d44ce8b3f132223ac74c8d229a17271c5b189d719f23884685858314222c5c70e8b52978b17cc1d08cc91c6e363c5e28cb9161e36c42f983a11992335c2a28b2f1b5e33ac53e8a7f14d2350c5948db11b1e2f1465c8b0f0be60e846648cd70a8a2cbc6d78ceb19ee1ca451f8a691a861a9466581b7184e2b0460b8a871b9e376455d898b1d9e27d46898bf7164935962f58d65189231e4519857515cd350e6c78bc519722c3c2f983a11992335c2a28b2f1b5e33ac6a4872914d2327453f8a7d147e36c472b8d43161e33ac2f983a11992335c67b898b0a8a2b045878c17150e373c6ec8abb18c228fc6a48c0f14b623a46794c6193ea344a6a1cecf05c231bc611846d17ee300a67bcc17141233dc6754b298d4a1d3c0648c7d1652320a6d6c22711d233ca6d8cbc519722c3c2f983a11992335c4c58c17150e363c6d8825d1c6e16046898ceb1d9e2aec5608cf71b9e27d46ec4db1978a32e458785f30742332466b8545165e363c71b8ceb1a92327472b8ac1161e36bc60785451a921ca45348a3f0a9a11bc667895d002230bc4748cf30ad231b40b88db093eb13a418b8d0a9b63009c71c4daf8be60e846648e3719d629245258e51162136366678b958022308c6178c6d02e22e5252ecd2502e229725e2cd211c8536763948a69147e2e0c1138569045e122c64d8a630cce21146674c8d862e13a46854e838e52333a641c7291905363e6c78e831b1e266c4cb85f30742332454d8cd70a8a2cbc6a48cf5191a15146a48b2f193a266c67a874b1cad3a0e75e8cb91dee2c3a646c2cf1aee2eac6794d8f9b1e32e45878ef70be60e846648e3712da363c65c8b0f0be60e846648cd70a8a2cbc67a8c7513222d1c4c58ceb1492292c53e8a7f15022a0c5608c0f160a39446a48b11193a325c64682cf0bce25fc4be8cf317563a0c6608c749d0715a45328e83166e19bc1a48c730ffa020c2988c2907ee33bc6ce8bc50a8a33ac6a48c9d14962cbc5248e511622305c67b8ac115762a0453f898b0be618ac344892700ba38646c68dc91b5e2aec60b8cf715822a0453f8a7d0be605946818ecf0e2a36c26d7cd1316da2f7c4e88daf13ea139445a8dad1b622d3c5b28d429b3b36745608b0f182e33dc5438dcf1bb2292c5248e5116222aec53f8a7d093e17cc1d081651a063b3c38a845b18c234e45f2891f0bd63744638842f1b1a33645f08b751ba536766898bdf13a231844e48d9d1a9932362a28d49193a2cbc4b68cf50e96395a6cec10f048a2952630c49b1a9a27544e44d03904e1d3c4408c7c9b6336c4046845b1a0631c46e8890d18c131c620d886718e135863a78c7c99df32e46778a1e9b1f34847214b95804e31e259bcd15166e28b40138dbe9a0736c404689271b1a2f942f58cd91a062f845ca4a4d94ca15a47418c7307ee0d24337849b149a00a469c4dad96da18ac34489271b5a363c67c8d60971f29946f94d5d884a37f25d0cd21165526ce6178d15136635d24e4c0ff15b3112c5bc4ecd80463a8a63acc7519722c3c766898b184217cc1d08cc915b2)) (q (ReplayFast.packedGroup 6 0x2b6a5f9c23d1bf1293e5b982c106b2384a567cb7305822b3a69dccb316592fc664c8ecd142e2fc42ba8dcc97e32fc464c8ecd1a762b6a5f8cc8319fe2fc44748eac9a7732647668a171b9a320c5408a7d1a7632645278ecc9a772fc46138c9d1a92151466b8acf16f62cb45bf8d3b0ffa28d44b78b33149629245de82cf18a22c4415f829115f127164e28bf2959f3bcc4f68e129317262c4f84cef9d0232645608ecd165234942a98abf157633a44138dca94331cb42ba8d5495233a0467f8abf15762b0464c8ecd165234945488eb1190628645f88cef159e317250cce8119562afc55d8ac119323b345948d2515223ac46418a4b149232bc613897318ae33d46b685eb14312fc65258a4912e6315c67a82cf1ad92b3e47485eb1d5931765998a4b149224a462e8d6c99df33fc5258a490daa0b3c6b685eb1d5a3942548ce81195633fc6418ac119323b345948d250aa62ccc5258a49152232ac6778e8119322f945608ecd165234945678ada99df32bc7408c9915823b345948d250aa6284c6338dca952324a46b68e5118ba309c65786d51d5a1d3c6e58b91957e2aec43589371d45284e6418c2719ea1d3c50cc74b1cad2b3e5b48ef306962afc55d8b7305822b3c50c8c051802284c4bf8e1299073a045258c83193a309c4b98a4918ae35b45608c991d9a2ca46928ef30aa62afc55d8b911db63ac45488ce91b952e4664c8adb1d993b6e4bf8e4a952311745484a4f888a2b6a612c1831629368e22e8eb0990732647668adb1d0232646a4854519ae11bc6418b2d15823b345948a9117ca349450b8ef30506154c55f8abb13da2dec6e68da3149629246124da39c96384c4ba8eb1088a11746e58da312522d0c66c874d180212a46024da39956292c5248d7f162219bc7288da3184d320e64c8ecd1522154c6418e81158232647668b291a4a2afc55d8ce899070e646e54e9f8c823a7a611c3591686116c5bd8cd89d532eac6f74b75968600345ba4c67957e2aec43589371d452dd65ba87d918cd30960d98c25125236e40584a91952232647668a171b9a15d42378ea90a6237aa6d1ccaf14da2eb430a8dee984b2a0c53e8bd312b22bba6f5ce81158232645948d250aa62afc55d8a7f14fa2fdc6748dea9d53292c5248a3516fa153415f8ae69ddf2afc55d8eee95233a0455f8abb158232647668b291a4a3ac45488ef3150629f45258a491d523a0455f8abb158232647668b291a4a3ac456d8929147e3bcc5418a7d1c962f4c1ac846f18493aa65888db91ca202c46138c9d1a92151466b8b2d15b6392c5e989591d51328640089ed13963bcc3dc8abf157632843208ea29bd734046e54e9f980215c46024c258a9a29a43948c2515dd2a665728a9913e1389e2b48c6c95232a4464c8ecd142e37340648e270a9a0afc1488e9e952311bc7668c990aa6285c7798ac1157e2aec5408a7d14962924548854d1d9a32642a98a1715822afc55d8deb17a6228c6438a690e5239946e682bf126225d457383f705b202f46d18c231b5230746e18c83199e293c76d8a8114fa2edc69d8b9116fe27c463d8d0d0dd23a4a76dce4b1d612a466bf8b7d1a620b6426687fd19662f4c4518c87152239944ba8edb1d622edc69d8b9118f62a8c5de8ae69653278456d4edb9c963bca613ceb318213bce60b8e8115822afc55d8d2b1de63492749ca9f0aa9392e4f68b731c9525d655f8abb17da15d47588b7313da384a6f5cecd142e326474f82bf1b99389e5408a7d149629245be87fd052232ca74fca8114fa3a7c6594e3b9752187c58a4e7594ce39d267accc719e9327e6428cdd0aa531666e58a8b1a513af675e8d211c8530366068c59162239446908b2a998b27846628cf71d993a0660b8e811d9a327c50b4b3399fe394a587c94319ff32ac67f4c17982e2c3c65c8b331c4e38ea4b9c97312de24a44ba8dea9be7331c67a8df3198e1d2c67a4df38cf2393a6d6cc0d18b236b24c5cde5099930666e180bc995b0afc240897702e232b2732c9e11cc938be4cd8e2f17f131d66258cd71a252c5e57c883515cd33de6eb8dcb19d72a146944d6194fe29f46b04e5b853608ac72d4daf943a076c69a4eed93a633e47764ecd8be60e846648ecd157e36bc6758cd70a8a352464e8e6e98a7314c6c44daf961e32e475e8d211c8538b65c1866f18e6298c1fb8aab1c5a34f2597cbcf1bf92e865858c9098a7314c6ee4ef7946a34e2766cecd1dee2c3c65c8c0d18b235b45d08e50978b27cc50e4e21938e3882518ca6f14613b36766896d178a17cc1d08cc919ae15145978daf19ee33d43528b1718ea30644c58d211be6303c6a48729147e29a47498ccb036e309c0088ad11662257460e86671852308c76d8cf3193a32245608abb15062a0453f8a7d08de2ca45268cef17e235945fb8b251a2627345b08da7171235040778eb09b4f24046d38dfd1b3231ba749c5f30742332466b8bc513163b342a28b2f12da33dc67a825d1a262f1c6d78b1718ea30646908df3181e35243948a6919122a0c5408a7f14fa28fc352890108de333c333895d002230a460e8c2f17e229346778e931b4e31bc6cc8dfd139a33cc2b48af69b33366464d8bcf03a2318c308830d1d1a2fbc45d4df38be60e846648e3719d533de63a8c190be60e846648cd70a8a2f144c58d211d9a33dc5978daf1be6) (ReplayFast.packedGroup 6 0x31744b78c511622303c7138ecd142e373467a8c27193a3bcc7368a6b15022dd46f4877f057e31cc1fb8d150016040c5de8ac1165234942a98abf157632b457c881d1b9634746338ed30ec23ac26f4ce81181e320c6778cf5184e32747798e6d14d62e947138c2f15022dd47658a731932292c5998a4918ba25bc6288b111d9a285c6e682bf18e60fdc3378c1d1afa34545de8b8315822ca46928553157e2aec11e8e171b0637a473482911b962be463385211d613bce67f8e811932292c5998a49190633bc62e896f18a22c447668a171b9a0afc56d8e2718e60fdc67a8a8116ea3ab44bf8bbd1cba335c6078ac11652349477982830aa62afc55d8eed106a0a446848b2d17ca308c7258da31b953bb67408cff16c62b0464c8b291a4a3bcc4808553157e2aec57c8d3d103a372c53c8eec94c3298452f8a5714a232645258b331492320c6778c5d12de31445888ecd142e373415f8e27177a39746078ac10c3221147164e27990633bc5408bbd14962ccc5248c5d12de31445888c0f14ca389a540cc99181e3b3450b81711b992dd66778c0f190631745d58bbd14962ccc524896f18a22c445ba8e8119322afc55d8ac11d9a2ca46928a811d6217ac6778c8318ba31cc1fb8a4b166629244b78c511622285c6598c99057e37325bac5691be12a066778c8318ba32647668e5d1de60a0c66b8a81165a31cc1fb8a4b166629244b78c511622285c2a98b751b961d3c65982bf1b9932ce5de8e5d15f20eec5734a818cde30745408a7d102e0a446594aeb95d6379a72ece8114962ccc5248c8319de31744b78c511622303c2b48a65193233d46138c9d15823b345948d250aa62afc55d8e5d181e320c6778a65193233d46138c9d1d9a154c5e38e9b19fe2f1c6078a4b166629246418c5d12de31445888a6519ea309c64e8ac11cb639b45d28b3700162fdc7694e9b9b96209c74d4e5d9cba3a046078ac119323b345948d251de6240455f8abb16aa2e947768e6c9cbb27fc3378c7307ee39747408c2d181e2b0464c8ecd165234947798553157e2aec5418a7d104e2bbc5e985a3190e36147258da31a1139766748dca99df3a0464c8ac11d9a2ca46928553157e2aec6778ce91b9533be4ea8c0f1492292c6778db91cba12046178bf71a1e327453f8a7d104e28946408d00944b3a046078a65158232647668b291a4a3bcc4808abf1576289422e8b651cd933be1058bf71d022b0464c8ecd1652349455f8abb14fe29f474f8eb108ba33bc6804e9f957e2aec74f4e5d99fe343c64e8c0f149629245e38e5d178e3a044138c9915823b345948d251de62afc55d8a7f14fa2ef44bf8d6518fa11746708eb09cbb24a46b68d7f1ca2198472e8e6d14d62fdc7694d659d022b0464c8ecd165234947798abf1576320422e8eb119c3392c56d4c819492292c2988b7d146a1a2c6078ac1190234246c24e9b9d02303c5608c991d9a2ca46928a4b14922fdc7778e9b1cda14c45d28b3716f9343e5258c2712e6292462b8b1119ae303c5608a8314fe29f46878ecd1932154c6708827184e359472b8bc7149625cc5248c571622303c560874f1ac214c477b868a9a1f343c5ee8165012e2b542408a650ad229340b186bb049231cc6168ccc9a1f3a044ea8a4b184e25cc5248c571ada26245888c9919ae303c5608ecd1652349477986910aa62afc55d8a8314fe2de45df8d0f160a325c2258ad5021e126c52a86bb04922b4469c8a1319d2372a670cce11b95359627185b31cd5303e6558e8119062b0464c8ecd1652349477986910aa6303c55f8abb149629246b28cf3195e3524613854512e6315c67a8cd71ada26246f58eb113aa2a445ee874b1cae2ebc6bb8b05192e126c4138ad51b96112c38a8b78987b30f471d4a9199563a045608c991d9a2ca455f8abb1a4a37ac7588a4b1aca32bc61389731492315c6b68c0f19e635242a28cd7190633d45488a171de625fc56d8dcd12ea3a0454f8e811932292c61389731492315c6b6874b1cae2ebc6bb8b05192e25fc5de89d513122c445608b291a4a285c77986910aa62a0c53f8ae9176a321c6e682bf17e20fdc3a98cb7185231ac6058bc7145e295456a809715b12a7e64c8a4b184e25cc5248c571ada1d2c72b8baf1aee2c1464b897f13aa26245888ac11652349450b8ef30d22154c5418a7f14fa2b6c6e682bf17e202f43a98a351b8630a42988c7b153e2f6c56a809708962de45e3871518fa372a6f5cc991d9a2b6c7408ac119323b345948d250aa637ac4138b911b9537ae7408cab19323b3450b8dcd149635946578c2712e6292462b8d6d181e33cc6a4854519ae320c67a8a9115822ca46928a8114fa37ac0588ad11a322fc45e981b31a7537ae6558a4b1aca32bc61389731492315c6b68ef31bd6392a5f8ca4b184e25cc5248c5716220afc6b68ef312ea1d2c573814b1cad37ae5418a7d17a60d645774d659d022a445608c991d9a2ca46928abf15762a0c53e8a4b149235945488deb12fe2fc26f5ca911d0229245258c99125235fc3458ac11d9a2ca46928553157e2aec6f58ce9104e372a6b2ceb11aca24a46b68b7d1b7239443fe80b1184e32746a4854519ae2b6c5b982c1159e3bcc5408a7d16362f4c4ac8d3a959f30845678e81158234945ee813519412b3e5778bd319323b345678ada9acb32647668ef31db6)))) (q (q (ReplayFast.packedGroup 6 0x12545338ba51a8a002c68a8e731b992b465688c1a970b3b4474083a11992335c2a28d49170a337c7328ad3148a34ac1e08495164a299c6758a3f03060b846fb800b1ad62ef45894b8595fa306a522ced1164a321474083a11992335c2a28d49193a29d45228ad11835317e5c28c5e99d73b446428e810742332466b85451a92327453a8ddf197a3374675874b102230fa522ccdf148a37345d281711ce529167688ba517063a041d08cc9155a2c946428a6714e6308466b85451a9232743378d15001630446f98a3f14c628ec2508d371bf229045228ac5141d2f665ec880e964b3b44592825d19d6337c5d38e651d020e846648cd70a8a352464e8a7515a6127c6cf8c55172e3b345928cdf1c0a22046e58e65095234ca5cbcd2b0b7a39d40058d151d76306c5798e731b992bce66f88711b99367e7668b2519be38144408dcb1cca2b4c24f8d9f1d9a337c5928e05110221ac6e54d9f9a6624dc6004c5f8cc2317c5c3ca41148a360a592ca67164a2e9c4aa833b16622e1c51b8d9f1482290c5de8af2970f25545988ba7170e29045218bbd15e52c965fb8b24970f3b440058dbd0cc2337c5338a731d020e846648e6519ae15146a48ad316fa28ec51c8dcd170e2e5c5318aad1a5612540c6855510c2389460d4b879da2337c74083a11992299c0058b7d1476373451c8dbd19ae15146a48b87092a06342aa886118363b4474083a11992335c2a28a3115e92e1e7688cdf14e6299c0058b7d1476373451c8661174e39945698d2b155a298c5c38e9312aa2cc463589551b6a2cc46578e2b1c0d32be5de8af298d72ef46354e259da2125474083a11992335c2a28a3115e93a4e4aa8cb1001636f4533823d0c723a4c5914c9f888a2a1275dced11d020e846648cd70a8a352464e8ddf197a337416781f1187d32167688e810742332466b85451a92327472b4ad19da23a041d08cc919ae15146a48c9d1bbe32f466e881115a12bf666f8d3d82e2373266dccdf1cca31045694ceb9da23a041d08cc919ae15146a48c9d140d280e5018cea9cfb39f47664a039d9a280c73e4a859d9a337c5428e05190d28267688a0913c235246758cda92f325e45848c4f102223a46638c3e9b6f2044568c8e9187d3a0666f8e8119fd306e6798a9b160d2a262c0874f05ee03245378a8f164a28dc33089551b022cc45218c489c9b377c6c48e4d161129d64cc899f1609336e66d85449453060c72c8c89141a39b464e8e6f180e332469783a09a4b19547328d24980f3b4463a4e459c8a3b326a7ca031456353a748ce911d99281e6088cf4940719545018a07180e2ae455e8ea2945719546948c99180e2ae455e8c16994f329c6084eb999be34ac5694b05992e2c12759ccf3160d35e67088d78950b337c5428dcc99bb3b4466f8e8119fe0e846648e2f198d2fe65fc89729ccb3b344f08e7d9c0a39f46e64ad395a63492699cab7157234cc6924ad395163732753c07b1d4d277e4ec89df090d305e60b8a03140e3a8a741c54d1d05285e50b8a8b15a639944f08cbf1c6633fa51ec6d916823362569cecd15162a146438d4f180e3812538c99d134629c2728ccf51ca20b3c0f88ad295eb3b446a48c9d182225cc6638cf5059e07c457a4e89975629b47444c3f97fe30fa70bca451c2d2f6651e8bd89b9b285c66e8dcc9c0b33742a94e5f955a397a56eca6d15b92d2e51f8b4a951f09745474c2594de3092518c2f7146139ce5328e72986f29b461b4ed394d63b4a4bbca6b12ed393e6638e4e9b372ac46cd8ac317663812608ceb3182130e65218a45187133ae64c8ceb1a9d39c664c85531ce2302466e4a7795362c1c6a48cf29537265c6a48cf31535285e50b8ecd9da23b3273fca65173e39fa768ced1147e29dc5328eb9178e18545a58667145628a46cf4a8d92223aa25e2cb49178929de768846f14ed29c66ea8c4e94ef29dc5de8a70949f27cc5274a719d722f1c5388a2b145235ac69b4a7794d22ef475c8bc714ee2a3453a8a89147e2d2c60d801115a236dc69e846315f9305e60b89e1190a39c475d8c9e99ff305c64f49b3982e26ca729ccff1ca53ab667f8eac95e3305c2f98af11cf6372a6a7cc171a9d3a067128e809a6f305c69b4d9f982e367a6eaccff1ba932ae6558cae99c7305c6714d75982e35d2688cc171a212b0e60b8ac29b0f305c6c34ca3982e328a4bccb0f12f1360660b8d809933305c6424ddb961e376a692cd251d012cce5008a05144d39264ac8e48982f3a0460b8b33151a326455f8cc31d6e32745608e471a4a35644d48d2c957f3a045998ac11932391c6928eb9178e3b4455f8abb14fe29f475a8e8116662b0464c8e471dde349275aceb514de0b845fb8e9f180630f47584b339d022ccc64c8ac11d9a2ca46928c8b19063bbc6894c27910238ea641cc83166615146a48c9d184e33d452589731492315c6b68cef1d0232645608c0f174a29ac5258b330a8a352464e8c2712e6292462b8b11166e14c47668b291a4a154c55f8abb14fe29f46818ce91b9533be3a58e569667303c5c18c831d9a285c64c8b331576292c5248cef19ea3174613896f193a31445888e5d15022dd47138c73185e0fdc56d8dcd13ca0afc3bf8a611de639b45398a6b174a3b2c6f48cad106a24541488d0917aa294c0b682111a4d32b67408c9914962ccc5248c8319de) (q (ReplayFast.packedGroup 6 0x2c144d08c3f1cb232244f08a030742332466b854516fe39345e58c63174639446628a85042626ac5f2881118363a4c6da4bcb83222784542860513fa27e45ae8ea693732dfc5048c9d1c9a29d46ef8cbd13c2280c1d08cc919ae15145428605042627f44fc899b187e396464489b9141232747288cc516fe39346b98ba91412327453a8ddf197a266c61f8e591912278450183a11992335c2a28a850c0a27f44fc88110cf22a6c5e58a311d2630940058d151bda2f247458c6316ba2a724dcc9b918ea2d8c45889ab17ca2fdc5e68e93175a304473f4bcd98c60ce4753c98518893a2e11e8e8a9463282464e8a069ca32dfc5048c9d1c9a29d46ef8cbd13c2280c1d08cc919ae1514542860513fa27e47288a311d4e278450183a11d7a32e45bf8a09193a393451880eb143e39445f58e59179a2ea45d689b8979b32244cb8bb7180e278450183a11992335c2a28a850c0a27f44fc8bcd180e282464e8a7516fe377c4f08a030742332466b85451ae627c433680071a2a357c6d48d1d12f229da5e6c9b918ea2f346318bbd05222be473f4ea79cd6266c7538c3f184239644088c8915362eb454989e1150a275c04f8b631ade0f7c4df4a9398ea338c6318b5d128a2a7619c8c449a3b29ac7698def0c2a3472518ce5116fe282464e8e4d14ea377c65e89e114060e846648cd70a8a2a141098a311ca22dfc5048c9d1c9a29d46ef8cbd13c2280c1d08cc919ae15145428213133601ec61f89ab1cb22d545b18b5d191231d46718c6294632c144d080e7187e26ac72c8b5516c62d9c5ae8c8919e6301c5de8c7518c62f2c6b98b5b9bde304668a8c73182139465bf8a09193a393453a8ebd1bbe32f44f08a030742332466b8545150a084c5f28be31cd6266c03d8c3f1356204472c8b5516c62d7454d8c891d26299463a8c631ae631947454be397ca32e45048c9d1bbe32f44f08a03150a16744fc89fb134230fc0c88623130e2f8c4b84b7f8bd62dfa658c9a1083630fc1aa8cec982319b46354b7f941232746088b7e937328244f08a03074233246448cf3137231d2603c6450aea3a425bfcb7f175e278450183a11992335c2a28e5914ee32244dc8c071ae632c45108a231b0219846958e5099632dfc4f08a030742332466b854514ee39646448cb1153233d2695c25d1a5526e64dc89e1150a2db45b08d6e953339440f882cf17fd32c66b98baf13c2280c1d08cc919ae15144f3825d14de2c544aa8d5f19622cc45598a9904ba2d6c5e78a3096b72d6c4f08a850c0a27f44fc8ce717860bdc6244a9998c631ac54c8bb3153a215c6884a9992aa2acc6b98a7315323a445498c5e951f11bc5474ce394ce35cc539823d1bf225546af8cb1156631ac54e8a991d222aac62f4a9d97162ed43478e91153a2c8a635c9e713e235545d981011a212dfe7498a65151a278450183a11d7a32e45bf8a1f1a2a19b43378a651d262e0c5d789e7150a0a0c4fd89f718d619b474989e717662ed46718e9109f62fdc6aa4c6b98d627c463d8acb19ee361c5d88ac714c6378c39682b11d2225c45648de49bc7385c5208d369593219c5e98d6896ff3454336866f1d262e0c5d789e7176e2dfc4f88c7b1596361c5d88ac91c2e0ac47064adf976e3a4c5d789e71ce63a445558aeb00da2b7c6f1866d0b5a2b2c5614af993ce19bc68a8c730cda0fdc4f88c7b15962be45518d871d222b1c6f04a1989f60a846aa4db59b6a19bc68a8c6b0cda2ecc5da8d871d220a8450c4db59d2639fa635c9e70cde345433689f1159608cc6c34e9390e224ec7484d7393ce34945028a010b7a155c7514d9b8c3e30944aa833b156635544f881010e5a0ac46cd4c779d9a240463b4a159d9a22c450a8d7295eb2e8c0808b2694c728ec51b8a62963f2fd44ce89a3163e375414f8b089c4b0dbc6fc4b979442288c69b4a8b9516367e5018a2b9456373258fcb1f167a38c26b1cc991a5e358c6024d4f8aea19146a78dcc958b35247668137191233cc4e28c629c433b344808e209abb2d640e88d5c941f34540058df8982b2e9473a8c151ce52c4e6aa84fb1b9937de6908c4a9a5729bc58a4acb93e22b2c63d4bf99d020e846648cd70a8a352464e899917f1399666f8e6515a60a841198d2a99d716045034d45975a39ca5cacba91ce938366be8c1d1c192e665cc866e970b3a041d08cc918ea2e12766ccc119b5316662c8ecc9da33b445ca4d8d9da23632717ced11c5d3af67688ebc981b3b446064cf799ee3b3263aced118e9264e76889929b573b446d54dd79bae3b326dcced11b71372e6e58ecc99af3b4466b4c799da231e26c2ced11b0936fe7688dbe9a633b446984c87990e3b325beced116f935fe7688d7e9a433b446904adf96fe2bac03687fd15bd2e166448e5895a32ab45cc4e179c2e360a642c48118d929161198eae99b73b4466d8a2314423a041d08cc919ae15146a48c9d182234dc6b58a45190a336c5108a231a6e34542b48a65177a31b2522ca4514ed32167688cdb1442288c69b8d6b1d020e846648cd70a8a352464e8c11148a2bf453b4a4594462ef47288a690e5228fc71f4cdb9da23a041d08cc919b6291463a8b2599123962522cecd093e337c7328ad3148a30047028b2506e6372a592ced1164a321474083a11992335c2a28d49193a29d45688b8519be39945698a451a56) (ReplayFast.packedGroup 6 0x2d745048c9d0306281a683cb5d14d62e945af8cc51a0e3a446f7861513613a8e2468ea29a0f0d2468a800b16ba29ac5d289e71da6341c2468ac29363278450183a11992335c2a28d69194e33d25afc9e71a4a2d3476b49fd9ade2da46794d6993c235a45ae89fd110233dc5a689e71dae34924fec9e71a4a282472c8c8913c2280c1d08cc919ae15145a68b3313fa2d7c63189b1135a306a4fecb5d1412278450183a11992335c2a289b11836327453a89fd168a39646448bbd1d4e38a463149ad96ba35a44888e289363282464e8a7513fa07c45a249fd96ba35a45d389e71a4a2d3459989e114060e846648cd70a8a28244fe8b6916be306c5de8d77160e32246318e2916ba35a44f38d2513c22d3459988810fba33da4feca09193a35bc58289fd136226b45e189891ad22d744f08a030742332466b8545150a1a444ea8b79177a0b3c31b8c1b198a29ac74888810e9e3aa468b8c4893fb28246b78b071ad22d744f08a030742332466b8545177a0b3c60d8a6b1d223aa468a800b16ba29ac5fb8c8916ba35a45d389e114060e846648cd70a8a2a1430289fd13f237e45e78ce718c935be5a389e11ade2a126b4cd691412327453a86790e962d125aec9e114060e846648b5d18ea322472c4e9182e2009c748499598e60fdc5764b5d93ce34945a680ef166535be4eb8b3f1add25f65d7812513e12d365a6897d16b92d365ae8b4d132a2d146fb89e114060e846648cd70a8a39646448c631d4f2784542860513fa27e44c18ea6968b282464e8ddf197a278450183a11992393a6fbcb5d132a282464e8ddf197a278450183a1199237dc7498b449bef2fdc6fb8be3174627c46aa8bb519612d164be8e4f987e38bc7274df79bee2f8c5d18b5d168a001c65b8c07177a302a603cb5d180e19b468a80071bee278450183a11992335c2a28a090c22303465c8a1f168636ac7498d7d000e2d744f08a030742301c6fb8611181a32e450f8b431b56010c4b88b41141232745828bc31b8620945f18b4d150a167448089f913f6273c4c38ce517d2106c03989b7198a3534721892f1ae62a926bece7f18352a964408aa49d272d745a689e114060e846648cd70a8a2824542813717da3a4c60d89cf1631301e6038b5d168a2f8c0038cb71bee2e8c2668bb71afa010c6a98bc71b5a19b45758e910e5a369468a8b4d13c2280c1d08cc919ae15145048a8512022c346448adf18ea18e460d89cd165e32d26becc1d1afa38345858477192136b60038d5f174635cc5f94df797462d745a28995141232746ef8cbd13c2280c1d08cc919ae15146fb8bb71b5a393459c8e6b134230fc595881118ee2cf460d8e430cda001c5c18e9314d629cc6b98d151abe2e6c6fc883d1ced2cae4f38dad16ba26545048c9d1bbe32f47268b391cd6268461f8e591912312c0c88929165632e46fb8be317462d344f08a030742332466b8545150a167448089f913f6338c68987d313ee2dfc3368007099a34546de8aeb1b4a39fc7488c1b0e5a18e44e6898717ee29ec4db8ce5179e25c461c8e5f1b02361c51d8a39031a16ea5bfcdad141232747268b5d132a377c65e8b391cd6268461f89f71bee2dfc5ae8ba317c637dc5db8b4505161ff46038291174231ea4fbc9e114060e846648cd70a8a2824749881118352dfe5db8be3174631ec5758cb18e5a3a4259ecdad16ba26545048c9d1bbe32f47268b391cd6268461f8df7176e2f8c5d189e114060e846648cd70a8a204463b8c1b1c863a4c6b989f09b5b25f45ae4b2b9a422cac6298b3b1b5937de4f08a03074237da5f1cb5d13c2280c1d08be3168237dc4f082d519ee01545f18be516ba26545048c9d1bbe32f450183a1150a16744fc89fb167a25c450f8b43196239aa59ecb5d19723484595897d1b5937de6fb8b3b167a24a450f8cb9181937de5048c9d1c992d064f08a0307422d0450f8e59197237dc6444be396ba2f8c4be892897c704945ae8995141232746b48b3b16722c145f18c0c97430ac45d04b5d96ba24a45a38b7f13c2280c1d08cc91412327472b8e59172e27dc6448d1518ea28b44748cf2945b2ea47498a6b14592d7672c8b7f1ad22d747288b4713c2280c1d08cc919ae15145428ebd13ee31ac4eb8d6f16ce2a6c6228e93177a2d6a622cc75164931ae7288b4713ee3af45d18c071c8635cc6358bf296bb39445a389f713c2280c1d08cc919ae15145048c9d150a18144fe89f9191231d46318ba91ae62d746b789d7160a131c6738c45177a23a45e78bc918362e3c5358a0e9ad3282464e8e5695a316b45684bf394ce2fca635cba312aa357c5598c6a93ef27845428b6d16c635ba721c9e114060e846648cd71a26390a5adcba31ae629ac5ad4ebd9ca23af465c89e114060e84542828313f627dc5f28521143e25fc6b44e519412327453a8b7f1d7a32e46ef8cbd13c2280c1d08cc919ae1514542859d13f227ec7268e51198a26e458289a1187e064472c8c891796318c4d587d3135e138c63a8c1117ca1ddc67689709823278450183a11992335c2a28a0918222e8c7498d9b146130464088c1a9357282464e8a751bbe32f44dc8b05134230fc72c8c8913c2280c1d08cc919ae15145bf8e4d1796318c7288cc513562d8c5b38c75183635cc5358e9317462ef46f7845d182126ae4f38a09193a29d46ef8cbd1372))) (q (q (ReplayFast.packedGroup 6 0x2ef44c28ed116fa2c645b08e6d17ee32746a4854519ae2cfc6108a031c922cb44e78edb16322da468d88171c662ae45db8d4f15953b6e5be8edb1c662edc0928d4f1a362b2c55c4e7799562994430817112ee39dc73680ef1c6526165018c9d1a92151466b8c211ad62ef47688b7d102226147568e31153233fc534846f147e355c667809315aa35242a28cd71c922cb44f989cf0fda34d457e8b6916c230145fb8e331cda2edc6a7852115953b4664e8d490a8a335c6108a031c922cb451a896d13220d645278e331a9e14841488aed104e273c4ef8af096fb24a402f8bff16f9337e336845d1aa92d765158e0b09f62ae2647c1c70f0a275a6aecc8f1ab934ce5ae8d329d0f3a1c6994a3d99be28f25e2cbc51a652c6e58d8d32949f293c6994e499c9234ca76dcedb1a65392e7258d32974f2e9c7684d8d974e3632732ce6513893a3e5d38e8e98132e9c6044e139c2634ca65cca1f197133e66478cf89aeb2e9c6ba4d11974e34426c3cba71b0d31e65d38c789b0b2e9c6c24dbf974e36fa66accd51a65355e5d38d569c7b2bcc71e4cbf974e32fa69ace651a693ae675c8cec9633399458c4dfd991e37f266cccdf19b1393e7278b789bb725ec5014a2b9456280a59fc44514052cee59d8b3f1bb525ee69989ed1842272c5a3844512fe384c4bd8b4f16a227aa57ecafd143631fa65cccb919e139866998b6d13a639824ebcba713ae38124f5cd331cca27ac4f48dae99e333c46908b0718963222692cba7197e381250ec8011405275e6ab8b1f963e30124f0cc4b0a8a2e945cf8d1313c2318a5b8c9d716e1277e6998c2113e615944ef8b4916362d445bb8a1c9c3732646a48c9d1cdd28766998a1d1c3612a469249df95e6277a591c72d1645306e5d9823313e12c4e7118e31134a204465549c197662c9a57ec7b91a653ae62ce8d3299bf0a0c6994af3881234ca647c9011a65399609b8d329c9f1a44699c49f1a6631547278e65191e2bcc66f845d1d72393c24f8d3318aa323c5d68afd13813ae675c8b13093e34cc62a8c8f15e62eb466f8d151ce63732589c66d1625393e66f8e051c9e372a605ca411486302a647ccdf1c0a323c60d8c41093e34cc62a8e810742332466b85451a9232746ef8cbd17f233747328b851836127c60088e918823a041d08cc919ae15146a48c9d1bbe2fe424f8ebb1c1e28a46758c5a9c1f2ef424f8d3318aa3994556841f1d5e1a2c25986611766383c5598b31156e310474083a11992335c2a28d49193a377c5728c531b16344c54c8a6f1c7530066008a1119be273c5b78ecd19b627bc64f897f1c2a39f25c2cc3f170a204475d8e4d1512281a647ce4f1b95316e6c58a9895cb2ebc16a8ae518b6312464788cd0c7e380a60dce810742332466b85451a92306a4e0c49f1a6631547328e0a9d0711bc7414ecd99b626445a389ef1d9a337470d89c09a67127c2b886411a65393e24f84a906e634ce6998c009d0728fc7414c858ad2321257ecafd19be34547398dcc9573305c5014a179a2a002c3378bb3142e08f470b4ba7974e2ae47278a21144631a45928e5498d331a454583a11992335c2a28d49193a29dc53a8e569c9f31a454583a11992335c2a28d49193a393c5588ab914de2ea45398bbd156a2abc5c187df1bde19bc6c18a4119d130ce5378183184a28fc1708c3295732ae455e8b331d612c9665d8ca295632a2c1d08cc919ae2ac45928e951a252ac66348a8b0742332466b85451a9232747278ba7177a31a45588aaf175a29b43ef8def1a2a30bc081866d002231ec5a5845d1a19393e7278e5714eb23a44088a7499d329b45d687df178237bc51c8d7f0cdd306660c8aec974f2e9c54583a11992335c2a28d49193a281a5d3cc69174e2a2c1d08cc919ae15146a48c9d1c992e9e3a5867914eb2a2c1d08cc914e935764e88d5c98d331a472c4d2b974e34aa634cab9157a31a45998eb098d32a2c1d08cc9191217ac5d78abd157231a46748c7518b2299c4408ec495332a6467a4c69957a2ae43c28c6896672af455c85710c822cca592cc4b1649393e54583a11992335c2a28d49183529d666b85451a9232746ef8cbd14ea393a665ca371472332a762cab1155e38ec30f8ec512a931a60e38b329d2b2ae455e8eb11d2a31a2504cc6318ea27861dc8e20966730146004a4595e238cc5228e70969b335c2a24b1f956e2af46044a0b965a335a5aecb5d12022db461089ef13a633e450e81c71c36282a569cb1f15a5305e60b8ad29a672d746994c6998d22b4a758ceb115a531066208ad29daf3b5c5694e8f96ba3a3a674cce915a530265ae8c089a8f351c5694c0198022b4a4f1cb5d13c5355e5ae8d569a4b2d745054a27944e2b4a62acc5515a532fe5ae8cbe9d0f01ec74349e78aa23882705cbb3155a107c7054a178aae299c6fc4b9d973a2fca565cb95175225545598aca9c672b4c7198a171a5232625eacb8314d62f52738cb5d1ce12b4e5ae865515a53ae675c8b5d96ba279c6928b4d1666278450183a11992335c2a28a09193a2a1409b8b5f198a35a468389b1140a29d460d8b69139e028458c8b45151227f45af8cc51ad2341c4f38d25169a2ccc5048b6b11d235bc75949fd96be33146b48d0713ce34945a68b33141232746ef8d89161227f46ee4a0596ba279c6928a0514020f047514d699ad2) (ReplayFast.packedGroup 6 0x2e0c5d48a73151a17ac488866f1a2a32ec58b87790016302c6138a63155a38cc5568aab122206dc51c8a2108760c144398d851b0e110c0b88aa1154e2a341a48c9b17f612543168d3f1c123122719c66f151a05c43ef8e451b9a302449b8cbe9be7332466b85451cae28f66a48c9c97cb28645f285eb0a4228f4584497d976e25f251eca3d19712e5e5cb8e331be52e5e5338b971ad63a0a719ccc919ae15146538a98986f32fc73e4df39cb2332466b85451be630dc6a48cf29be7332466b85451be62e5c68a8ed91cae352464e4e8f9cfa3a3c67b4df39992396466b85451a9233ca72bccc919ae15146538df31cad267e664899e9c5f38bc664ccc914330e8450c8e331a6e28744e58bbb1cde32ac5b489cf134a2dcc5014bbb977632624e5ca191c66287469b8c21139628ac7378cab16d2376c4d24a2b99322eee50c8e330c8215c44eb4ad197762b4250cca19145639b464e8b5515e2388c76d8c989457280c5fb8ba9145619845ca84cd1b7214842f58be51a9e2d545788c1717662c9c4b689d91da232624b6cb5515e234dc4b68b131da23262515cdb90bd62d545788a0314562ecc4c88e711a6e2c4c737897b195539c61b98e709457353c5158c2d1af639dc6dc85210bd62f945d48bf714e62d545788d371982304c5f98ab9155a3abc5f38b811c2e296471e8dc10e4203cc5ec4dc19b8225b45898ed1193137065338ba9164e001c6af8df90e320dbc6e04e3d9b7214842f58be51a9e2ea45fb8b5515e234dc3368b2712da2c4c7688c98932334dc768856519322c4c4c883591c792f663ff8bd89cef36e45018c210a4234dc73b8c9d1956352459f85451c92282a73bcb5515e239bc7688c989b73353c5fb8ba91b7239dc7378cff1aae001c6af8b5515e22e542548c049cef353c5fb8ba91b7219b40038d5f1a6e32746558e77173a2b2c5904b559cb2286469b8b5519e639b45338e59143234dc5aa8cf31cda2ea45fb845d1a9e36e40038d5f184a28ac6558c27140e395c3a5867917fd2d565de88271a9e2d5422e8beb17ea28ac5018bf712fe2cfc4bd8b1b1c922d5c5bb8d6715da02f451a8dc31aa92bb6576861905220bec5968e3714892d565018bf7177a11746a7882716aa36ac5be80071aab2d746aa4b559a9e273c59f89ed16322d3c5aa8e131b722f4c60c497992f2313c4b94a19943234dc59f8cab191e39bc64c4a199a6e28645e88cab191e388c64c4bd19cb22f4469b8e7916c2376c3c289a5038e358a50ccd4f1a6e323c64c8a19167e32ac7114a19991e326469b8a1916c232ac7114a199cb228642a2871d191e32644f78e2f19920e844d38c9893df1e1466b8cc113de2f4469b8e7916da26945a389911cc235e470c8e1f1b8e37240f7815f1a6a34dc4d2896b1bf634dc4d289a3133a27744ed8af1104e33245fb8bf517ae0b3c4748bbd195237f45158a031bfe392473388ad00ee2cb464a8b571d72137c6238cd11c82261421c8cde9a6b34d46558e6e9433352464e8c8f1cde3262621c3b9160934de69b8c4301de38ca69bcc891a6e28645328c75177a310c7198c211946209c6cf8a2b140621846368c7307ee28747258e4917a62cb41cc8aec98872fdc65188271b3e2eb422e8c431b7228ac3368a35177a37c45538ae69a6f299469b8d9f145621845de8c6c9a6f34dc60e8a1914e233d46bf8e7b134626746cf8ca3143224447378dd51c3632745848d5b0aa2388459080ef173e27847194d7f9afe265c7364d7f993a39ba69bcd371887367c6518bad13c1265e5328ca3132e03bc7194c1d985e00443378c1d14ca328c5d38615188628e44cb8d7f1c66291c69b8e3715a62cb41488ef09a6f38cc64c85710c82275a651ca19194639b464e8e6f19323b445784ca38e3a2bc250cca1919462e945358b831a6e2fdc539866f1a2a002c5ca8d87155a2ecc5c34d379a8a28aa5c3ca63170e3602651c871145528665d28a6b1432328c5118a211a6d286650c8aad141a2adc5158e33174a29ac5fb8a73170627fc3378d1514c635fc0058b87162a2eec4c98b2d0ae230146978ad311021f745784993932632642b889d694332ae45158bf71b3e3052609cba9172a13ec60949e188ba27824cbcd9f175a11744cb4db9945635544f884fb17662ae25ffc9291b56017c5ff80071b72286460d8d7492db28ac501872d12da2d0c5a6496d9cb23524679897f12da273c59f897b158a26444ef499991622c125f9cba90e5a2fcc609cc13164d2d365968b4c9897312c644499f933e335c2a2499f933e352464e499f933e26647354e2f9c5e331a623c291188e205c60f8aec932f27846f74d899bbe2c246c48997192d2e8e31c8af5174618b45c58b2296872d0c0d98b7b19b1328e68a8bbd185536de22e8a189337394c4cd89991b6d38fe5b188b119f127fe5338ba510c227fa51bcca719e928e651c8a371c7d302e6058ca2962f24445468cd3162d26564ca8dee97ab2ab45ea49b394e6285c4d94c8999123962768c4a91da12b2e59f8e6496e72dcc7334ba7844e15a45328ba71d0526964d28e23163232aa76dc4a91da30dcc4eb4c37944628845d28c371976328a62fcbb518bd278668a866d18e6306c6888a191455399e1ac8b1a9bbb36246ee8c8913c2399a6cfc1711b3d2dc65b68d1316e139de5158c9d1a2a39dc64e89cf167e)) (q (ReplayFast.packedGroup 6 0x7c4167899e9abf357c0778c369abf357c4f28c5518ea29ac5fb861508de2e945c18c37147e30cc4ff87dd1c8929ae6538ba514d630dc61089f317ea394c4008e4b02ca275476b8bd30c822bf44eb8b1f1b9634f44138bbd176e26543a78a3c93cb357c62a8c7517ee27944bb8ed31be52c7e58f8d5692ef2e945358b830c2a11bc51f89ff12ee36247124ed3986e27942b887dd1da6002c68a89ff1b113b4e5d28ed31cea22046028d571c09357e62a8bf719ae312c6898ba51706357c23786151bde321c51f89ff1a51357e6538e53176e28f44888def1abe394c6538bb7147a30dc44087dd1bad357e769800b1abe34544ff8c78947f28fc5398a670cde34546398c2f001600446fc8e75199e34444328d049bdf299c5d28a731706009c6f7866f1a2a002c73a8d8715522ee45c34c3797ee30dc5b08d4913a6394c66b8eb11896344c77184451c92351c4e64c37986e2d866a48e5313a6335c7588c4b1a263b8c5b0898b088a2ef472489cd14322ddc2378d1b12fa30242ba8dcc9317352466b8eb11896344c4c58c8f190d2d867298ee3194e0b3c0f8899e939b27345b08b191335352666b85451a9232746ef8ee312f228f24bec5eb12fa0a4460c49d39ca6335c7718eb11896344c4e68b6113a625ec4cf84451631274e4e98cbf1cf9274e7298ee319ae3ac46258d1313a623a44e08a3c93a7267c4088a3d1316323c6434d4794322ddc68d8d469383323c4c58c869dc72fdc7588cd71dc6312c62a8d131382274c3ef8cd7144e3ac46258d1319ae15146a48c9d175a29b471a8d15185e32ec3bc801115f6318c5ac8e0b178e266451e87711995274e65f8d3d18aa335c2a28d49193a32fc53689d3147a2eac3b88e891a2a30bc65d87790022332c2c08ed71c09274e4e98b63133233e476c4afb9a2a19b41a48afb0cde2eb45328ba29c17274c6ab8cf91c1538d65368bbd1bdd26663e989989997332c71a8d309c17071c58f4a278fbe3ac45138dcd1a2a19b40818779147e2eb44308e0b0c2a11bc6748d4b14862ebc6864e0b9a2a19b43378e0b1b6e361a513cbad14da18546f749c19382335c7588c4b1a261e140e38a269383329c62a89c1184226343ef8cd70a8a352464e8c211d62312c68989d116e239845a489f3178a35e44dd8dc513ca30840b28e6e9cc3335c2a28d49193a30840b28e6094cb29945d68b831cfe19bc68a866d1769329e66b8545194e33d2737cb491cde335c2a28d5d169227447298e6f1bbe2f5c62a8a651842092c73f866f0692326c5ef8e4f1a662efc4c08bb7189a2d3c1df8a3d06b22f946c28aa1162d35766318b591aba310c6994e6193a2394c5ef8e4f130239845a3899e93833ac43ef8cd70a8a35244e08c9d140d263666b8545131a28da4e0ca65175a2e0c73f866f0692345457d866d176a2e8e6c2872d174627025dacbb515562bd45c38bb11b0d281e66b8c4b1a2615145038c63191235745824ee399ae15147718d4919e615a45328bed144628845de8c6d1b0219ba4e0c9c11b0d3b8e7718cd70a8a35245d38cf29dc7335c2a28ee31a92399c6794ed9838e289a733ca211446399c76c8d810cdd399e5328cbf1252399c66b85451a9232746ef89291d6231d44e38d7719e9399e6108c371c92399c6e68a1916ae2ddc0b88d47190a2ab42d68b989aef35dc5cf8ddd13ce318a4e3c9c719ae15146a48c9d1bbe2cec6c58e631c7e263c50a8a269dc7288c5108ee314ca2eb45de8c2b1b0219ba730cc211cc2278c7178e109dc7335c2a28d4919e52ebe5d785eb0fbe3b8a4c5caab176a2ebc2f58645131535de7298d77176e2c22758cbf719ae15146a48c9d1d6228246538a8f153128266ef897914792a3e51f8a8e9337399c4cf498b8b46262a4bcc99b12f1332640888e9133d32266448cc9141134ce7178d329af338bc6bc4c75999231d46444e859d0a322250cca191971335e6648cd699e733cc72c499f9c5e267c61f4c6398c632225dbc99f1c5e1d2c5db4c559992396466b85451a9233ca758ce591992335c2a28eb118aa39646648eb117da299c5cb8cd70a8a29dc6a485bd19e629046054a7799922fb466b854514ee2a345338ba914e6317c5ca8a40951b33247298cd70a8a329c67a899f1c5e299c5468a3d0e9619e461f4c559a9233cc5fb8c8919922e9466b85451a92327462a8cbf1a4a2fb45338e8b18c637344308e73182a3454602800b1da637e45e38bcf1cae34ac6128d8d147a372c7438b05098e16a456e8bbf19a9395e72b88811dae372a5dbc679187d302e5468df29d632fdc72c8cc9172e335c2a28eb11992335c2a28a770fbe286460589e514ce2ea45468bb7197239246108df31752299c5e086150856283c6f74eb1997e35246798eb102e23732702ce051b953ac66648a67174a335c2a28d49193a315465f8d2514e630dc6e68c151ce63ac4602866f1a2a30bc0058ed31bf227b44f88bd5143239245688cb897ab308451f84a117a9363630a8c21147e10ac6c649f19992335c2a28ca719ea275457e86371b96220472b4bb7976e14844f8866d1a2a35146df4c0b981626cc438893b1a52321a4d9ca67175229cc62f8b95148136266df800a947b332466b8545147a3622520cb831752299c30a8def19d229044d94c5f8016317c68a8d451b7d317e5558c5e9817299c6f98a8d8fbe) (ReplayFast.packedGroup 2 0x19ae03bc61b4cd799ae329c6258d131ca630844cf8c371abe2da466489cf163130866108c371abe2fd45278ed711d233dc51e8e8f151130866108cc99abe028461b4c219842357c7298cd70a8a33247328e851479329e6538d5f1ca6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000002200040080045000000200020440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000002200040080045000000200020440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,113,129,156,158,162,175,186,201,205,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b56,b64,b78,b79,b81,b87,b93,b100,b102,b117]) rfl
