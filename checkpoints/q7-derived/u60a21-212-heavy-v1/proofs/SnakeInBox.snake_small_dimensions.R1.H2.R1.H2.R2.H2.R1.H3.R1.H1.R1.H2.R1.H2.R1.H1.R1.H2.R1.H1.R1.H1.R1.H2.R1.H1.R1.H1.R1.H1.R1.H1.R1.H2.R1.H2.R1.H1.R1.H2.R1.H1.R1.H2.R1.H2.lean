import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4211019)) (leaf 140204578857083)) (.fork (leaf 1252872095844639916863203786938) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1129071441495734758279226654792)) (leaf 31339772813337)) (.fork (leaf 4473335) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 138005018534011)) (leaf 469282267927)) (.fork (leaf 1079557465668652625655670014100) (leaf 24740957921293))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4538755)) (.fork (leaf 4538783) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 58219437)) (leaf 4530727)) (.fork (leaf 141304358985951) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 57285435) (leaf 841863304062557166928214392852)) (leaf 110510650499207)) (.fork (leaf 4555177) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 140202699514015)) (leaf 250)) (.fork (leaf 4456905) (leaf 22541666230281))) (.fork (.fork (leaf 96210421899303) (leaf 4522493)) (.fork (leaf 96217938911367) (leaf 131403384938543))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 92919001325703)) (leaf 123710025179297)) (.fork (leaf 141304224751841) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4563499) (leaf 53975463)) (leaf 792339655980340863884071403552)) (.fork (leaf 99517816021045) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 68726792429613)) (leaf 55958169)) (.fork (leaf 96214716899371) (leaf 54319569))) (.fork (.fork (leaf 4506083) (leaf 18143888220177)) (.fork (leaf 138004481663099) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 577)) (leaf 58384685)) (.fork (leaf 48051224604) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 118211661586583) (leaf 96218610196615)) (.fork (leaf 101716973658265) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 54843921)) (leaf 56138415)) (.fork (leaf 118208171548823) (leaf 70926889607277))) (.fork (.fork (leaf 22541129293831) (leaf 4276579)) (.fork (leaf 57645927) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 72019286745091)) (leaf 965653078595662189055595044870)) (.fork (leaf 92918464454791) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 470893077275) (leaf 7129)) (leaf 4227357)) (.fork (leaf 70926621089897) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 35736342732825)) (leaf 445254361817)) (.fork (leaf 45636067449) (leaf 87421577519247))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 172)) (.fork (leaf 56531679) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4571575)) (leaf 120407194820635)) (.fork (leaf 106113677861009) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 35737416605713)) (.fork (leaf 4325725) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4465183)) (leaf 599)) (.fork (leaf 137997098901619) (leaf 54893079))) (.fork (.fork (leaf 53332690051161) (leaf 4424141)) (.fork (leaf 668530540958600925356459376646) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4424089)) (leaf 127008023060679)) (.fork (leaf 70927023349823) (leaf 4260175))) (.fork (.fork (.fork (leaf 51809779796) (leaf 56924943)) (leaf 4309293)) (.fork (leaf 4227429) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 58039191)) (leaf 4596271)) (.fork (leaf 128106594902153) (leaf 55810695))) (.fork (.fork (leaf 57056031) (leaf 4456919)) (.fork (leaf 122606352326811) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 990414902064898750246649167888)) (leaf 454248047345)) (.fork (leaf 4276565) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 139104664330421) (leaf 43488321625)) (.fork (leaf 52883652708) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 118207768879239)) (leaf 4440493)) (.fork (leaf 123709622509721) (leaf 4972590))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 70927023825007)) (.fork (leaf 129208120270947) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4227369)) (leaf 98416693764227)) (.fork (leaf 453979579121) (leaf 4571545))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1188490447982663666200514658400)) (leaf 106113677910169)) (.fork (leaf 96218744217647) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 69825364418639)) (leaf 4473241)) (.fork (leaf 141304358969569) (leaf 84122371432583))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 55024167)) (.fork (leaf 80823433846787) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 96211495673871)) (leaf 136904298930377)) (.fork (leaf 55528894341157) (leaf 4522489))) (.fork (.fork (leaf 16079800114231795843) (leaf 122606218076311)) (.fork (leaf 55530505150469) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 138005287166179)) (leaf 4555235)) (.fork (leaf 29138736029701) (leaf 4505987))) (.fork (.fork (leaf 135805190037703) (leaf 55777923)) (.fork (leaf 58186665) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 67627817787491)) (leaf 58006419)) (.fork (leaf 461496689413) (leaf 55990941))) (.fork (.fork (.fork (leaf 4489723) (leaf 585)) (leaf 58384669)) (.fork (leaf 83022322917507) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4366867)) (leaf 111610833232003)) (.fork (leaf 53823291506) (leaf 476665144109))) (.fork (.fork (leaf 138003407790235) (leaf 8246941245443)) (.fork (leaf 615) (leaf 95110776004621))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 56875785)) (leaf 121510330736837)) (.fork (leaf 1247920940039705221736103870584) (leaf 463107498759))) (.fork (.fork (leaf 70925010280529) (leaf 70927023808625)) (.fork (leaf 473846227747) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 141304224768237)) (leaf 1143928535577245169356555534414)) (.fork (leaf 68727597867061) (leaf 116008879808643))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 58384695)) (.fork (leaf 4497955) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 454113813233)) (leaf 105015105675311)) (.fork (leaf 105014032031895) (leaf 478410187567))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 136904835899561)) (leaf 463241732871)) (.fork (leaf 112711552868493) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 12644987756547)) (leaf 66526426882133)) (.fork (leaf 136905775308983) (leaf 4587991))) (.fork (.fork (leaf 4571585) (leaf 452771472107)) (.fork (leaf 54532587) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 69826975031351)) (leaf 4260161)) (.fork (leaf 4530727) (leaf 97318524526737))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 5218911)) (.fork (leaf 1223161534459014884902752075886) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 29139004465157)) (leaf 96218475782191)) (.fork (leaf 1158785629363652716749034520660) (leaf 226))) (.fork (.fork (leaf 53565813) (leaf 136903761928345)) (.fork (leaf 53778831) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 445120127705)) (leaf 35737953542169)) (.fork (leaf 1242966761957119472988094644342) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4407779)) (leaf 24740957888517)) (.fork (leaf 4497955) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 135804250415303)) (leaf 990414901474535384244131266576)) (.fork (leaf 22541129293829) (leaf 29140078338053))) (.fork (.fork (leaf 136901614280873) (leaf 460288582399)) (.fork (leaf 68726792233005) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1049843277800703140339202981928)) (leaf 53330676293649)) (.fork (leaf 688339998553290462583100424198) (leaf 4260119))) (.fork (.fork (leaf 140203773452463) (leaf 123705863905425)) (.fork (leaf 35737953558581) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 66528305913909)) (leaf 135805190037671)) (.fork (leaf 53331750035473) (leaf 467671458581))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 110512261177481)) (.fork (leaf 48934106603603) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 46574649350)) (leaf 70926889607285)) (.fork (leaf 51407077454) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4260113)) (leaf 53582199)) (.fork (leaf 58399683) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 23641312026627)) (leaf 123709622509769)) (.fork (leaf 112707257344069) (leaf 41743278143))) (.fork (.fork (leaf 4374827) (leaf 57731139264581)) (.fork (leaf 106114751783085) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 53332287348821)) (leaf 106114751766673)) (.fork (leaf 647) (leaf 451160662759))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4473257)) (leaf 35736342700049)) (.fork (leaf 140204713140347) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4440525)) (leaf 4325755)) (.fork (leaf 120406926319643) (leaf 38521659407))) (.fork (.fork (leaf 53017886822) (leaf 4211015)) (.fork (leaf 4407759) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53328528744465)) (leaf 443509318355)) (.fork (leaf 4473321) (leaf 4227433))) (.fork (.fork (.fork (leaf 58384681) (leaf 473711993635)) (leaf 54680061)) (.fork (leaf 583) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 26940249612297)) (leaf 101717107974313)) (.fork (leaf 127007083520135) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 134702591025205) (leaf 88521357615255)) (.fork (leaf 4424165) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4407755)) (leaf 4522491)) (.fork (leaf 990414902064898750246514917392) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 128108608430249) (leaf 96218744414255)) (.fork (leaf 35738356211759) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 836910939368709853920291733522)) (leaf 136901614280857)) (.fork (leaf 110511187435657) (leaf 124808731320451))) (.fork (.fork (leaf 107211712913411) (leaf 4358465)) (.fork (leaf 569) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4440571)) (leaf 911196408632676376074215096368)) (.fork (leaf 53330676293661) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1262776220732490710621275799678)) (leaf 139104127393965)) (.fork (leaf 136901614297269) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 112707257475149)) (leaf 4407799)) (.fork (leaf 443643552467) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 125907840344261)) (.fork (leaf 80814775779332) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 85221748859011)) (leaf 133605897429091)) (.fork (leaf 68725718556701) (leaf 470624609051))) (.fork (.fork (leaf 4587983) (leaf 56351433)) (.fork (leaf 4276533) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 120406926254107)) (leaf 91819355463811)) (.fork (leaf 47834326425623) (leaf 4211027))) (.fork (.fork (leaf 31339772813353) (leaf 138005152948451)) (.fork (leaf 645) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 673482905652448238364382052364)) (leaf 1084509830362490931464203714614)) (.fork (leaf 444985893593) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4276581)) (leaf 4506085)) (.fork (leaf 55073325) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4211031)) (leaf 56892171)) (.fork (leaf 123709890896077) (leaf 43354087511))) (.fork (.fork (leaf 70926889525313) (leaf 1208304440598833875863278518376)) (.fork (leaf 141304358772929) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4358443)) (leaf 110512261111943)) (.fork (leaf 4522451) (leaf 95119232573485))) (.fork (.fork (leaf 4571523) (leaf 440690401997)) (.fork (leaf 455456154355) (leaf 135804653068487)))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 110512261243017)) (leaf 118211393167559)) (.fork (leaf 138004481728715) (leaf 432904823479))) (.fork (.fork (leaf 4489697) (leaf 100615582834823)) (.fork (leaf 4210987) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 70926084087889)) (leaf 40669405231)) (.fork (leaf 623) (leaf 4227345))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 123709085573321)) (leaf 106114751766697)) (.fork (leaf 70927023611969) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4505991)) (leaf 140200686117039)) (.fork (leaf 4407767) (leaf 53328528777233))) (.fork (.fork (leaf 122) (leaf 4276563)) (.fork (leaf 1129071441495703231432567619656) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 15971647750865510403)) (leaf 4325661)) (.fork (leaf 827006209980988204657079271438) (leaf 437737251523))) (.fork (.fork (leaf 56367819) (leaf 1064700371882249584611865968782)) (.fork (leaf 4506001) (leaf 4211039)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 22541666164741)) (leaf 452368769771)) (.fork (leaf 129207986053219) (leaf 47782756376))) (.fork (.fork (leaf 55614063) (leaf 66524279119913)) (.fork (leaf 141304358985975) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 62126769446957)) (leaf 4440573)) (.fork (leaf 124802288099427) (leaf 44025258081))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 138003542139035)) (leaf 97318390243373)) (.fork (leaf 30238247673863) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 443777786579)) (leaf 134705544077493)) (.fork (leaf 641) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 112706183635021) (leaf 141304358969537)) (.fork (leaf 434515632827) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 64328745918563)) (leaf 131407277777123)) (.fork (leaf 58384725) (leaf 4456929))) (.fork (.fork (leaf 94018647187587) (leaf 136904835915977)) (.fork (leaf 4424149) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 70927023824991)) (leaf 473980461859)) (.fork (leaf 4506031) (leaf 134702322327605))) (.fork (.fork (leaf 130307497500845) (leaf 141304224768245)) (.fork (leaf 464718308107) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 866625127531766708720460546078)) (leaf 56171187)) (.fork (leaf 1064685864255900868649226977326) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 657)) (leaf 125909315919971)) (.fork (leaf 4211023) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 62125695688749)) (leaf 70927023743073)) (.fork (leaf 4235779) (leaf 56335047))) (.fork (.fork (leaf 49796268086) (leaf 139103053717709)) (.fork (leaf 72019286728707) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 139104664461493)) (leaf 114912724066449)) (.fork (leaf 99515801968661) (leaf 136904298930389))) (.fork (.fork (leaf 476933612333) (leaf 54335955)) (.fork (leaf 4432411) (leaf 128107668971721)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 47380054034)) (leaf 70926889394241)) (.fork (leaf 52212482138) (leaf 140204578791547))) (.fork (.fork (leaf 88521357598865) (leaf 4473289)) (.fork (leaf 4506061) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53331750395921)) (leaf 439079592649)) (.fork (leaf 58203051) (leaf 466194883345))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 95115071037483)) (leaf 41877512257)) (.fork (leaf 58384761) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 643)) (leaf 4456953)) (.fork (leaf 136904298930329) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 44964896879) (leaf 96217938927759)) (.fork (leaf 139100905971885) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 72018481422339)) (leaf 822024830477183337389646970892)) (.fork (leaf 50601672770) (leaf 4440469))) (.fork (.fork (leaf 48453926946) (leaf 38655893521)) (.fork (leaf 121509793341517) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 119311441666201)) (leaf 1084509830362490931463398277174)) (.fork (leaf 1188499817268455153417153937504) (leaf 26941189365801))) (.fork (.fork (leaf 58384665) (leaf 130305886822477)) (.fork (leaf 58384717) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 87421577420827)) (leaf 4440531)) (.fork (leaf 4292909) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 56515293)) (leaf 123710025162911)) (.fork (leaf 100617059360903) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 97318389293101)) (leaf 141304224555201)) (.fork (leaf 53008689) (leaf 4555189))) (.fork (.fork (leaf 450892194535) (leaf 1109271653573446052925511303232)) (.fork (leaf 57449295) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4366867)) (leaf 123705863954577)) (.fork (leaf 70925010313297) (leaf 4424081))) (.fork (.fork (.fork (leaf 4407727) (leaf 4555257)) (leaf 435857973953)) (.fork (leaf 841863304062539150880236142612) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 53762445)) (leaf 139105067163771)) (.fork (leaf 4342091) (leaf 51132995575837))) (.fork (.fork (leaf 4440533) (leaf 4235779)) (.fork (leaf 54303183) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 53221707)) (leaf 87420906365063)) (.fork (leaf 62125695672361) (leaf 4407751))) (.fork (.fork (.fork (leaf 54696447) (leaf 30239724199943)) (leaf 4522465)) (.fork (leaf 861672762837928402911926845516) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1010224360840251973481320742936)) (leaf 4210959)) (.fork (leaf 693292364427837485998026178580) (leaf 4456911))) (.fork (.fork (leaf 4538769) (leaf 4227441)) (.fork (leaf 4227373) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4563499)) (leaf 130304007577645)) (.fork (leaf 127008828317795) (leaf 62129856700463))) (.fork (.fork (leaf 70927023808577) (leaf 476799378221)) (.fork (leaf 665) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 737863646672391243276268879882)) (leaf 26939175854089)) (.fork (leaf 631) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 123709622493337) (leaf 47245819920)) (.fork (leaf 40134925950981) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 103915728511021)) (leaf 52822711)) (.fork (leaf 53205321) (leaf 54483429))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53332287348761)) (leaf 1129071441495734758279361364040)) (.fork (leaf 16079734143533146123) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4260209)) (leaf 114912858317001)) (.fork (leaf 69823216672815) (leaf 57252663))) (.fork (.fork (leaf 139105067229307) (leaf 742796666782183246296282071052)) (.fork (leaf 4309265) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 649)) (leaf 45631544647683)) (.fork (leaf 57662313) (leaf 64328208916533))) (.fork (.fork (leaf 54352341) (leaf 119311441764553)) (.fork (leaf 593) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4506057)) (leaf 123709890928845)) (.fork (leaf 58384693) (leaf 4243755))) (.fork (.fork (leaf 42682916941) (leaf 61028197523471)) (.fork (leaf 70925010313305) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 461630923525)) (leaf 62129454227497)) (.fork (leaf 113811198697607) (leaf 57826173))) (.fork (.fork (.fork (leaf 55450203) (leaf 4489665)) (leaf 4268551)) (.fork (leaf 48856629288) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4268551)) (leaf 131407143362735)) (.fork (leaf 439213826761) (leaf 4473271))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 62129722466349)) (.fork (leaf 1064700371365736244199323451438) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 55040553)) (leaf 629)) (.fork (leaf 140204578660475) (leaf 58384657))) (.fork (.fork (leaf 123708011454609) (leaf 85221614641283)) (.fork (leaf 100615985488007) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 633)) (leaf 4473301)) (.fork (leaf 76425118900227) (leaf 4407687))) (.fork (.fork (leaf 7194383321030331514884) (leaf 128108608643239)) (.fork (leaf 54876693) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 123709085556937)) (leaf 55253571)) (.fork (leaf 42334217707533) (leaf 56498907))) (.fork (.fork (.fork (leaf 53598585) (leaf 54499815)) (leaf 470758843163)) (.fork (leaf 140204578824383) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 5021876)) (leaf 461765157637)) (.fork (leaf 35737416622125) (leaf 53188935))) (.fork (.fork (leaf 58384741) (leaf 4309291)) (.fork (leaf 51129237069845) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 891386950410702958152473182248)) (leaf 955748349207967563039883952259)) (.fork (leaf 4587981) (leaf 4456873))) (.fork (.fork (leaf 4456857) (leaf 57269049)) (.fork (leaf 4473315) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 57629541)) (leaf 4571537)) (.fork (leaf 4325697) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 118208171532423) (leaf 43085619283)) (.fork (leaf 4301323) (leaf 44531361898505))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 10 4 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 469148033815)) (leaf 4555181)) (.fork (leaf 106115691372719) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4374829) (leaf 4227381)) (leaf 72018749874179)) (.fork (leaf 56908557) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 46173003905)) (leaf 53942691)) (.fork (leaf 52232641437767) (leaf 141304358985967))) (.fork (.fork (leaf 112713566560397) (leaf 1064700371882245078263190896686)) (.fork (leaf 767577834835439090877182820374) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1109271653573455062323789299776)) (leaf 51944013910)) (.fork (leaf 1049843277800734667185862017064) (leaf 4342033))) (.fork (.fork (leaf 43756789853) (leaf 15976151900248694787)) (.fork (leaf 1059748007188411278803332268172) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 1158785629363652716749034913876)) (leaf 140204444672231)) (.fork (leaf 4407711) (leaf 452637237995))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 103915459813421)) (.fork (leaf 4587977) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 42334217674757)) (leaf 70926620958785)) (.fork (leaf 469013799703) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 106115288703129)) (leaf 14844816416771)) (.fork (leaf 53959077) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1064700371882249584611597336622)) (leaf 96214716899343)) (.fork (leaf 58022805) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4391269) (leaf 5021748)) (.fork (leaf 141303956300021) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 827006209981051255601953849414)) (leaf 4588001)) (.fork (leaf 464852542219) (leaf 4276531))) (.fork (.fork (leaf 100616656707719) (leaf 113811198828687)) (.fork (leaf 105015105871919) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4309347)) (leaf 4210991)) (.fork (leaf 70927023825015) (leaf 4243797))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4440451)) (.fork (leaf 29140078370853) (leaf 846815668756377456688769843222))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 70926620893241)) (leaf 140202833862815)) (.fork (leaf 100617059377319) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4456849)) (leaf 866625127531766708720460480542)) (.fork (leaf 4424105) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4260167)) (leaf 55056939)) (.fork (leaf 53332555767837) (leaf 4538829))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 681)) (.fork (leaf 1010224360840251973481320841240) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 58384737)) (leaf 67627683438675)) (.fork (leaf 117111747322053) (leaf 4440549))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 68725718491165)) (.fork (leaf 437603017411) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 99517815234611)) (leaf 455590388467)) (.fork (leaf 105015642808479) (leaf 131404458745903))) (.fork (.fork (leaf 136905775554777) (leaf 53401953)) (.fork (leaf 1247920940039705215139034103928) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4538849)) (leaf 124808194449539)) (.fork (leaf 4473317) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1105924)) (leaf 1138976170883411369896696709196)) (.fork (leaf 11545476112387) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440501)) (leaf 138004616012003)) (.fork (leaf 57105189) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4424185) (leaf 990414902064898750246649135120)) (.fork (leaf 123709622493385) (leaf 122609439695047))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 140204578889967)) (leaf 53332555767885)) (.fork (leaf 53795217) (leaf 139105066262651))) (.fork (.fork (leaf 62125695672337) (leaf 121510062301261)) (.fork (leaf 4555201) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 61029271330831)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 99513654517813))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4506087)) (.fork (leaf 99517413531813) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 130306155323469)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1010214688548219814063071363096) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 103916265447477)) (leaf 4301323)) (.fork (leaf 101716972740661) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 106115557138605)) (leaf 653)) (.fork (leaf 66527500738601) (leaf 125906229502117))) (.fork (.fork (leaf 40132468775) (leaf 467805692693)) (.fork (leaf 55401045) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 112706183602251)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4292907) (leaf 139104127590573))) (.fork (.fork (leaf 106115288719541) (leaf 141304358985919)) (.fork (leaf 141302345244833) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 58384705)) (leaf 671)) (.fork (leaf 437334549187) (leaf 50467438656))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 133606032564323)) (.fork (leaf 99509627953173) (leaf 127008828350631))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 114912724066501)) (leaf 57088803)) (.fork (leaf 4358513) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4292893) (leaf 70926889590881)) (leaf 87421577486363)) (.fork (leaf 655) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 88521357615247)) (leaf 58383297)) (.fork (leaf 1143928535577249675705230868558) (leaf 26941055115281))) (.fork (.fork (leaf 4292987) (leaf 117110136316053)) (.fork (leaf 4424161) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 30239724216359)) (leaf 46843117578)) (.fork (leaf 575) (leaf 13745036271623))) (.fork (.fork (leaf 62127843418129) (leaf 106115691372703)) (.fork (leaf 138003407855771) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 464584073995)) (leaf 112707257376845)) (.fork (leaf 4588027) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 140202833862871) (leaf 40133315338245)) (.fork (leaf 70926620696633) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 2163392811492445440261135065858036871672676356)) (leaf 639)) (.fork (leaf 4489679) (leaf 39192829977))) (.fork (.fork (.fork (leaf 42145980485) (leaf 55531042086981)) (leaf 55433817)) (.fork (leaf 935920755438411884356153589818) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4555261)) (leaf 1109271653573455062324326301760)) (.fork (leaf 57613155) (leaf 440556167885))) (.fork (.fork (leaf 18143082831881) (leaf 1010224360840251973481186525208)) (.fork (leaf 35737416605737) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 1247920940039705221737177874552)) (leaf 436126442177)) (.fork (leaf 70926889607261) (leaf 4243757))) (.fork (.fork (leaf 4440523) (leaf 136905641074869)) (.fork (leaf 635) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 437468783299)) (leaf 807196751205625974773244248070)) (.fork (leaf 4538777) (leaf 112706183602245))) (.fork (.fork (leaf 54663675) (leaf 42414448713)) (.fork (leaf 137997233119347) (leaf 22541666164743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 141303956299993)) (leaf 139103322218701)) (.fork (leaf 767577834835412069279418597398) (leaf 133))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 127005338427527)) (leaf 136903762026697)) (.fork (leaf 85214097530891) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53025075)) (leaf 1188499817268446144018875940960)) (.fork (leaf 56187573) (leaf 4334095))) (.fork (.fork (leaf 4571561) (leaf 1247920940039705221737177612408)) (.fork (leaf 69826572574767) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 136904835915945)) (leaf 136904835801289)) (.fork (leaf 136905641205941) (leaf 70925010083873))) (.fork (.fork (leaf 106115691307167) (leaf 141304224751809)) (.fork (leaf 101716973494325) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53332555702301)) (leaf 103915996749877)) (.fork (leaf 123709085556881) (leaf 133606166782051))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 53746059)) (.fork (leaf 54494462076) (leaf 123710025179345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 16084304263614980227)) (leaf 4587989)) (.fork (leaf 42686259806) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 112705378295877)) (leaf 4407803)) (.fork (leaf 4424129) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 53331750412305)) (leaf 103915996995637)) (.fork (leaf 31339638497305) (leaf 54628696190))) (.fork (.fork (leaf 4407791) (leaf 26941189365777)) (.fork (leaf 35736342732817) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 133606435217507)) (leaf 87421443301511)) (.fork (leaf 44) (leaf 136905775554793))) (.fork (.fork (leaf 53926305) (leaf 55827081)) (.fork (leaf 69827243729007) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 135805726941411)) (leaf 74225826193411)) (.fork (leaf 4227417) (leaf 69825498701903))) (.fork (.fork (leaf 56548065) (leaf 1158778375661147563935220793428)) (.fork (leaf 46732801122309) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 625)) (leaf 45501833335)) (.fork (leaf 851768033450251791294590943256) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4227393) (leaf 33538661785629)) (leaf 46440415236)) (.fork (leaf 473577759523) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 128107668906183)) (leaf 85214231765019)) (.fork (leaf 4489725) (leaf 5014111))) (.fork (.fork (leaf 55531042021381) (leaf 53002939)) (.fork (leaf 103915460059181) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 123708011454617)) (leaf 4407719)) (.fork (leaf 64328477483107) (leaf 51129237069837))) (.fork (.fork (leaf 140204578889951) (leaf 4506063)) (.fork (leaf 70926889525345) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 125909316690019)) (leaf 132506789159081)) (.fork (leaf 128108608643271) (leaf 4473299))) (.fork (.fork (leaf 57465681) (leaf 56711925)) (.fork (leaf 138005018599603) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 127005338443943)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4334095) (leaf 4456897))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 140204577906811)) (leaf 1178595087991454503742496538716)) (.fork (leaf 130) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 66524279119897)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4432411) (leaf 139104933028021))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 475322802985)) (.fork (leaf 5014110) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 97318390292525)) (leaf 122608365592731)) (.fork (leaf 14844279480323) (leaf 55417431))) (.fork (.fork (leaf 129207851573347) (leaf 99513654550581)) (.fork (leaf 68727329169461) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 51129505521691)) (leaf 5218380)) (.fork (leaf 931005867408065628105368862776) (leaf 70926084087873))) (.fork (.fork (leaf 130303739125805) (leaf 66528306044981)) (.fork (leaf 98) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b8a597c0b915c52cb646c8ae296570b245714b298e6a2b8a593c8bd0b96030a592c5c90942138411487fb02612bc6578810a96471c5c13e4b2180222c4619c8488959f2b3c5658911005a13b414d82a9047a057430c8ad8961b0c6c4f889ef13d62c3435b88dd0a0a254457e85fb1622115a58fcafb0956230c053850511ee2b7a58eca710fca177c25a8b1314e629b4533850b07c22c745658911159e29cc536823d02ba186416e8ad907da0aa419584ed082e094c0888b18963b0a6c016836904a60aa40888b1b93562bce1b88af303892c6624081c496271efc5368b12962f091435a8a5314ae1f0a58ac7bf162720ac0e24b1190460eb2587c96103f12c3618d86b70a0a23dc5088213160d2c2e2a5850b07c226ac016836904a60aa40888a6b09020712584c8610afa0992583c88f160e251c4a4880508ae01bc2094b0795921ef406d86f500de20144a68456960b2b2c488823d02ba186456e4b0395f62c0c25588c30a0a029c5734b0395f612ac053897b04c12c062e78afb83b22bfe3aa8213111e2bf457f8949129a2bea57fcaff05061a2c3aa82e70426237403789ed08ad2bfe06d84130f7a2b244a3880513ce27a422b88dd0b3e0b9c3454afd9296253c57dc9071592201457cc6f50f792bde4c488e295eb0a6c1b483e095e7120437c4af187b20c6c07686a11216149405e887301a21ec2577c7bf0a9620ac37c8ae895db0eb422b4aeb8282105c2d3848115d30dc453081c495cf2b7c50888f708ae084c0374ae591162b82571c59b15c31a7c1df4adf941e09844bc88dc95bb2a845538adb879e272c3574ad9939a273c56bc3cf15ab2a7c3574ad395a629bc3f24ad3855227343f28aa3079d2b460e28a690fc92b3e4588acd90822b2e48883049593183c28f4ac786161302562c77309812b0e0af84c09583211c2604abf8ace130255ec24109812aee35584c095730f342604ab78062130255ac8e909812ace2f684c0956308042604aaf89820e840c64aad898222040c64aab898209cc0c64aa989821b740c64aa7898210040c64aa589821e9c0c64aa38982130c0c64aa18982064c0c64a9f89820d140c64a9d89820f7c36c4a9b898202ac36c4a998982232436c4a978982175436c4a958a2a1642549c1ed0b212a463338590951f1b6430384c0951b1b6417a84c095171b643af84c095131b6424384c0950f1f9c36c4a8589f21b62541c1c90db12a0601a86d894ff23bc36c4a7d8be61b6253dc2df0db129e63a486d894ef11b436c4a758c821b62539c6d90f320ffa538c6d902fe0ffa537c6d910de0ffa536c6d904c60ffa535c6d90d9e0ffa534c6d907e20ffa533c6d911be0ffa532c6d90bce0ffa531c6d9059a0ffa530c6d90e720ffa52fc4c10352031a52ec4c106ae031a52dc4c1002e031a52cc4c1125a031a52bc6d90dca0cfa52ac6d9080e0cfa529c6d9019a0cfa528c6d90f5e0cfa527c8a70b212936222859094971fe42c84a498a1a1642523c6590b2129161c285909487011c2c84a4186d6164251fc591005e09ba51ec5910bd609ba51dc5910e8609ba51cc59108c609ba51bc591024e09ba51ac591102609ba519c5910a5a09ba518c59103fe09ba517c5910cea09ba516c591073e09ba515c59110fe09ba514c47f018d289e09f80c6944b15240634a238432031a510c691018d287e1d880c6943b01cc0634a1b912e031a50cc5a5018d285e06388d50f49285606382c50f49284e06384510f49284606388030f49283e06385170f49283606386e9067d282e0638409067d282606380cf067d281e06387b5067d281618c859094070cfc25480c694030cfc0b680c693ff0cfc42a80c693fb0cfc2b980c693f7036419f49f989aa0cfa4fbc63b067d27d6194833e93e71e3c19f49f1867e1ff400049ef867e079400049ed867e0e2400049eb867e012400049e9867e181400049e7867e0bcc00049e586de06324f1c8ed031927862f8818c93bf0b6c0c649dd80c206324edc27703192766370818c93af10140c649d5831a24fc26049d3831a191c26049d1866e06324e7c18d07ee13024e6c18d05a213024e5c18d0e7a13024e4c18d0eae0ffa4e3c18d08f60ffa4e2c18d027a0ffa4e1c18d10520ffa4e0c3b904dd26fe041826e937b228413749bb8b6609ba4dcc70104dd26de43683fe936b16141ff49b384be0ffa4d8c3ff08aa1b624d7c3ff0a3a1b624d6c1f107fd26ae1ff822d0db126a648f826e934f051c13749a5905a09ba4d1c55104dd2686111826e933f1a5c137499d876e09ba4cdc89d04dd26662d7826e932f0a2c13749958dfa09ba4c9c26f00ba16424c8c26f110616424c7c59304dd263613787a90b21262e137893d0b21262613780bf0b21261e1ed826e930b197c3d2498387161e924c0c04b0f4925fe47f87a492fb1e9404080c692f71e9418780c692f31e943bc80c692ef1e9424f80c692eb1e94229800092e71e9408d800092e31e9428d800092df04d4137496d903609ba4b5c53904dd25a6105826e92cf1a041374965800222143d24963800209fc3d2496180ee00024afc899000125762d4800092b7186c0004959860e00024abc76f0001255600087d9067d254e00084ef067d25460008741067d253e0008811067d2536000852b067d252e000839d067d2526000805b067d251e000887d067d) (q (ReplayFast.packedGroup 6 0x323c15c87cb0af61c4c4a4898911c61b4c459858b047e13144a38baf12ee1e041e88bb30cf21ca44a586e304f20fd414e85a30c4a24ac4c589a909c6175c4ac8b351112231c4e889ab138627245a08b4d191631f2647c85b191e013c4e84cad89621822649c229192604c416088d1038632ae4758b870bdd32a6368873a994f2bfc652c3331947230c25584251072328602c8c9f8f62048c37584bb07e532763758425097620e464dc3f30246016264cc35d0285325e5528aaf079e2bd63f28acb15ea142a64acb0118a615841998c45988a08d2649c0390b921284270869d04521f24098877f013e13ec13e827b14a60e32648ca0d14ae297454d8194991f2f4c36988b301260fd414e82ef1256270c4e389c916821c3c5a68bd50d29323606e886899172f744254c89962207d2643cc7f074e314c6278a1313d227ac57f827d0d9a0dd459285c909421384114813116da09ec042883102960afc46880c9038606542f74c858d4202f4292890a99071be425a4bf983be04445fc83e098d3019c4808c690cf53206545835898ff31dc26687b098fb2f8420a4c7b89fe26a43ff867718f3079c44a898e98ef162463ac8e103ee184c1e18b0098e7241c4024c6f98e22fe41f081df15a20aa424086f918dd31c653787e498df26ac1b88a630fc931b63e4877e98d712c40c74c698e220b02633c6ff006531965b0879698c72dc40c44c6194da071262fca07141628345c487470d06048407d4c5d8456316e3d8819d0dd61e72629cc53128e20142098b03084a1a844858525017a21cc06887b098b3177c25a87bf0d2619544658925085231643578beb17e2158c2a583cf082e2a9419583ed05b9316654f8aab079e0b7456583ed05360cac1b4841707c2142c2a54a0196e6299c197863f057e234439684f116d627f45008a4098af12fc4fb826a98ab26a459688cf03cd314e56487bd01b62c0c21286a11216149405e887301a21ec2628cbfd11b9313e46184ab084a313635087b11216034429288730179312e4f384569893141435b8260988f08d4622c90b0a4a02f44398c4381a21ec2604cc09128931065eb840f04c200cc4d48b2d0d1a079a61fcbd104f61fec5b6812c987b0ccc5b88b9302ca09aa61dc02300cd30e61a08c2d030130de5b98bad05720ccc5248b930046165413580670c961c4433d4c3586ba0cea619c3470242201a57ecb990f412bb64a88aed15f930765e08a47021e3072618c5610f4130be4f589ef160d30b643181a2985728141678c29182621c2614ca05152a103c1678724984f109c2588154984b0ce44a24c23948e281452a8a5110e2304c3f94c218e22231260fc6e7172a30760a7879498372e7c1d7868d0dce160c241803298331f745d0809a982f0d741e24c1590c60d1a609c8c50e2224ea608c4b10995303e3788ae0981b1c440e14c0b8bba302619c8010980f0d34220800a980b2514601c33912652c365868ade980300e433f837504fa27ac4f78b0702fa084c58f84250d42242c29280bd10e603443d84bff918614125fec8f704252c060be87d102de2c025f9cbf30fca2abc16e4bfb94ce29b41b881c5105603725fcc7e514de2a8c5548bf917d61abc4e589cf17ed2fe63198429047a158c14d836915a52fde1e782a915960a6c1b44bf597d61aba5f9cb190fc92bce5338a6d15e52c665348a7104fa04043588629083a15541c883ed06562c6420b4bf1847a0a6c1b483e10706142c46587e5124a2a8c5f7c4290ac60f3a5f6c1cd013e1dfc3e4869d1206235c25a854b1626105c19583ed0722155420e86290d62040413e4beb92221862565cacb02b92b36566809095f7029c57d4aff8fe22bfa5f4c60f106d2b861178ae097cf022c4554be58b760a425f1c705083d2f8607487cc97bf139c0de4bdd86c600a25edc91d0c592f6618b878497af129c0b54bd590a615c25e9c2450d692f461ea80a4979f22f42e54bcd855a1c725e5c43702092f261bb803a978f23cc2fb4bc585c61d3a5e1c473026d2f0640f853c977f08343424bbd875201aa5ddc0d70f712ee626881a6976f0d4c00a4bb5925218da5d9c3250f152ec6430857c975f095c3624bad87ca02c25d5c4ad15c92ea60b88ae4974f21745724ba58aee2b925d1c24f15c92e8635f8ae4973f2b941de8590949f293c5724b9d89ca2b925cdc1b915c92e661b08ae4972f009c5724b9592362b925c9c62b15c92e4618a8ae4971f1e0c5724b8d894a2b925c5c16715c92e261408ae4970f2b943768ae2970b2b940698ae297072b942678ae297032b940d28ae296ff2b941a78ae296fb2b940098ae296f72b944938ae296f32b9431a8ae296ef2b941908ae296eb2b942578ae296e72b94353859096e32b941e3859096df183c0344b6d8b2e2b925b5c60f08960cfa5b4c65315c52d9e1bf8ae296cb01045714b6391f22b8a5b0c5ff15c52d7e1748ae296bb2b8c015826e935326a45714b5b95c618bc1374b59917e2b8a5abc5cd15c52d561578ae296a71c7c5714b5188722b8a5a7c10715c52d363f68ae2969714045714b4983aa2b8a5a3c37915c52d16572863915c52d0e572832715c52d063c68ae2967f2b8c2bf8ae4967b2b8c3638ae496772b941f38ae296732b8c47d8ae4966f2b8c124826e966b2b8c35c826e930f261c5714b3395c609745724b3187de) (ReplayFast.packedGroup 6 0xb04674c27b19c5339e32a8692994f0f842854c47928e13ec33f817d13f72c044fd8a43188d32760a181af06b20eca621cc4310e5319663b8c750cfe050c10e87b1099a034417d82090306330c0ce4c37973e1f724fdcb0118a6313c57f86cd13f60afc19d8cd693f71bcc237841099af2bf4623cc4706652bf65b88afc99bb2fe44a38baf12ee2524389898911c61b4c459878107a225640db895713520fd414e851103ce219c361857b0b1608fc262863112561f2c15c8b3502fa325433f8cdd04fa13ec04f877f0f921a744818cd7178a2a1c4fd880508262c0c21286a11216149405e8a1305ba235c25a81c50902105c37c832b07da0e442aa8833083a04c431486b1020214dc40c8cdf13a226ac4e189c906e22d045498bab0f621bac25d879d07e6048c02c8839066630dc11d86e7168e067266bccdd0e2625640db8957135225244c488e307ea0a7428881e710ce1b0c2bd8c5519ae2fe415c817d192a19fc13e84fb013e1dfc3e4869d120625640db8957135225244c4871311c60fd414e851103ce2f5c39485d7175a251c63289ab15d60cac50982dd11ae0fb425a863d072200cc2aa8833083a04c431486b1020214dc405827b03d20b0446881c30cf632740e284810df20dc45b98a931756329a632ccd5057205f464a867f04fa13ec4a38baf12ee2524389898911c61b4c459878107a225640db895713520fd414e851103ce2f5c2c5823f098a099c1e585e10b1a024c31888bb0b460cc417787cb09c61ca42eb894b164e27444d68a1305ba096c0f7814d051e00942b78717009e277c56789af02fa2f2c4c5895b175a2cd44a389e310b6071c5e98cc501ea2f74632869499bf2f2c0278cde99cb0d741464ca7987e019c3668023194d327641f890f066620142098b03193a1ec2671c80b03d13386091805910712b8e5de8ae299bb0ae44a38baf12ee2524389898911c61b4c459878107a225640db895713520fd414e851103ce219c361857b17ae31542c5823f098a099c1e5858d012618c445d85a305de262c3e584e30e52175c5298cd717f22eb40be8c950cfe00e45728a6d14ce294c5e5894b128e071424086f906e226ac59389d119ba2fe45338a6d038a12045d6817d192a19fc01c8ae50df20dc44d5804f13a1337663e87e313c6277c34a885b19ba071a66fc9e310b533765e980f499b7235c4814ae594ae294c52885c909421384043860b096a284c16e82c711ae1e4c4818033045204c465581c311a2202c6684cb5896a177c1c88a5714a6294404f8cb10efe070c3e488d10d3a0b0448181e90e66202c65a4ae387561a1c571811315c933665e981be99af251c5d7897712921c4c4c488e30da622cc3c083d112b206dc4ab89a907ea0a7428881e70cf21f2c271872912962ecc3718c8f05aa174c6664cd59262334e1438c9382822fe65fc8253159f00b45678b050535330e4d48bbf029e1b9c542cb470a4133161298bf91316332c20b8481038a29a43f28b0b05362b3456583cf18fa2e7c54a87e317ce1ddc04d8ba10fba10b446884bd018a2e5c5cd8b9d0dce0ccc36684711917328c57f4ccd928e25244c488e30da622cc33c8729176625dc4a5827907ea0a742d186251256262c4d482b90bae256459a8ccd1356270c4e48b41169a322c63e4ccd857205f464a867f0072251c4a4898911c61b4c45986790e522ecc4bb894b04f21b8c0318bd30b1608fc2628267079617841fa829d0b461b0c467857b17ae262c2eb89d1135a33346628acf04a62fe40a082871262333c13e84fb14260b7412d8cc103de105c0a68481051e07140128a69107e243c542856f0fca0ccc4028b231616104c14d8acd16062b2c21283cf18fa20e45cf8a950fc62f9c3bb80590f62026c0918ba107e61f7425d842d0dd6234423884bd0dce2e5c53e858e999b25244c488e304ce0f2c2f089ad0b1608fc26289d113aa05f45de83f5053a168c4c58bad199a2f7463e4ccd992a19fc6668a73155a2c14638827d05ba0a6c27d8cc31995333664a867f13162b3c1298bf9199a0aa44c58a6d14e2324c3f2890318fa1f8c5f38a1305ba235c25a8b130a160f841b4829b159a2b2c04d83cf17422e7c54a87dd01ee10b415f88d1092a12f43528876999b09f427d8a1305ba332c20b8481038a29a454287e516160a6c5668acb079e31f45cf8a950fc62f9c04d8ba110ee33343ee4cd1858207a2667c9f114da30bc50988dd038a084c16e848111ee105c66081cd0a6e328421e86cd164a240c46b863d0e5600ca666c4bd0e2210b2665c09f0efe1f2434e890311ae0cac31e83ed00660e44405804d0e620b0415f88d10192070c6488cb1813e1dfc65887c8997f177c3c98cbe99931554080841d198f18a43584ca187b20c6c14a8ca10ab933165398aad160a31c413e82dd053613ec6608cc39616105a660c09f0efe1f2434e890311ae0cac31e83ed197f00cc1c88833070e04c265ec629072232ee2aa841c99731dfc25a87c90bbe1a741c8890310661ccc0988793070e00ca65bcb15196b1e4c0194cb386d22b3404d4c9394ae294401c85c90942324c2704cb1906604c413d8caa995f20640a786e6991f1f2c2bd871310ce25244c488e30da622cc318858b047e13144a38baf12ee1e041e88bb30cf21ca44a586e304f2018c5e586c3119e26a42eb8959166a))) (q (q (ReplayFast.packedGroup 6 0x26b2674c42915af0f242b1876d15ad323e12c85c098d32dcc6344acf992a335a679cbf10a160aa41f08aa117de18ca662c9a90a220e8c63c49e5813e1dfc3e4869d1206235c25a8ccf013e1dfc3e4869d1206235c58a84b499df2fc41548aa119de31c2665cccb17962f14027885a9997332c5ee8cbf809e31f2675cbcb14ba2a945568aaf079e0aa43f285630852249446586550d261efc6758bc5009e216a667cbf1055231bc5508cef8a1633bc1e74cdd813e1dfc3e4869d142a285c52e8aa5155a2abc1e782a90fca158c21489251196195434987bf096a33ac2ef83910cd232c4235836d057e1cb438a8b6a986b2fe461a817d12b206dc4ab89a91292262438988e307ea0a7428881e70d8627ac629867f00723374394894b18aa333a61acbf919ba25640db8957135225244c4871311c60fd414e851103ce1b0c2bd8c55023e138c39482b9175e2eb413e8c65013e1dfc3e4869d12061ccc61a89ab139e2bac66082dd154a2aac55783cf0d5e1f945f58563085218cc1f0850b15de12d465f4c35975a2ebc15c872909c606dc4c487131292238c1fa829d023e09f46328cdd17aa251c4bb86d311661e041e8895912ae26a428881e70d8615ec5eb8c550b1608fc2628267079617842c680930b46262c3e5894b164e274461a894913121c4c471858b047e13144ac81b712ae26a41fa829d0a22079c2bd89d112961b0c13383cb0b1a2c9c66e8867128e2ebc4bb86d311661e041e88c55012618c43e58bc513ca331420b854b19e6334c04f877f0f921a745678cd504b614643bd846a998b027c3bf87c90d3a331419580b70a321dec2354c35986a2f4c4448c8f0ba633a466689df01e933a666a8bf9135a2eb413e8c65128e33a464b82dd1982096c20b81ef0902071453487e502fa2c2c4fd829b159a2b2c1e78b9f152a31f43f18be70eee026c5d087dd085a234431f8caf02021ac4314841d0a1e2b1a674c54b082e330450982dc958f122c0984caf90321b9c5228b97195e12da647c71312b206dc4ab89a91292262447183f5053a14440f38867128e2ebc4bb86d311661e041e880930c621f2c4f24c3599a6027c3bf87c90d3a30d420b854b192e0b745678cd519a6096c1c8851907da11ac00e8c8e986b027c3bf87c90d3a331419580b7072214642ef846b0c7a323e242803293cb323c4f24c6589f6319433f8c9502f933ce16e8c97955a325c1544acf906604c42a9838708d600cc334801d07d9331641981310aa60e1c23580330cd22c6e31e85de988f122c20e4cdd97f21c4c4ac81b712ae26a44a4898911c60fd414e851103ce219c361857b17ae251c5d789770da622cc3c083d118aa1f2c27187290572175c5d68cdd188e27ac5338a6d02fa314c33f803915ca2c6c0be89eb18a619fc01c8ae5162630bc1098b1f084a1a844858525017a252c4f888dd11ee14145398a5312922624471858b047e131413383cb0bc2163436988b30c6222ec1fa829d0b46047c59389d10552325c16e8b1d07221ec466281cd0a6e20646508ca30dd610f4199879d0d9a2dc45218b990f420cec15f814319ea0872623cbf919ba25244c4871311c6251c5d789770da622cc3c083d1179625640db895713520fd414e851103ce219c361857b17ae31542c5823f098a024c31885a30c4a0bbc08f892b13161f2c27187290572175c5d68b3504fa311c5e28c8f18ca027c3bf87c90d3a240c56789ab138627144e389c915d62d041958b4314260b7446b83ed096a0e4433485551066107409886290d62040429b8be119e61be424081c5086211ac3ed883b0d2933ce4d5894706e22dcc5d5817d0f621bac25d83f3024601646798a430f4230d45634cf3866620e4651842515fe2c0c366841316da30fc402846f085e32b40424acf93a22f1466f4c4797f209f466e894913121c4c4718947175e25dc36988b30f020f445e58959036e255c4d483f5053a14440f388670d8615ec5eb8c550b4618944c587cb09c61ca415c85d7175a2f84623809f159e1dfc4d589cf0f922bac34e832b120633cc16e8ce907da235c39882c1072218f415f88d1106600cc43288c5026209ec4058ac7146e28e43928a03151a1b2a567ccd504fa284c16e825b03de053414780250ade1c5c4a489890e26238c2c5823f098a25640db895713520fd414e851103ce15ec4e88947175e25dc36988b30f020f440278acf05ba25244c4871311c6099c1e585e1135a162c11f84c512b206dc4ab89a907ea0a7428881e70af627444a586c30b1a2c9c4338bd7128e2ebc4bb86d311661e041e88c550c6222ec2d1898b0f96138c39482b90bae2eb466f8c7d02fa071c5ee8cec99eb330c17d819c998b155420e86290d621fa44a3804f19be071c4d68bd31989319658084fb0cfe31945218333046a242c29280bd10e603443d84c6598ca05f253bc7110cd927965e58bd3111206fc4f2885a98cb19fc6328c3519af2c046278aff19ae1b3264ec25911a52b1e0a183b3043a2a2c5ef8ac7193a31f453b8311109533ce52e8aa515562abc67583cf0d5e1f945778cf197d6142c677c56307c210a43194cc5959e262c63e8bdd198a05f2676cbd3198933a604f877f0f921a7448188d7065618f41f68033072220cc674813099d7027c3bf87c90d3a240c39984b50f26177c0198391106632c409881c311a2) (ReplayFast.packedGroup 6 0x13ec13e8c2f17fa2c32688c00308821922687c27d1a1b13ec33f4d0b804631a2684cb9f152a2ea43ee8c3f053e341e19c84f29a0b1d8466bc441000528b65ed89e3037533ce0b186e6958f1ac4314841d070e2b1a632c7e1009933f61548c798fca0da46534cc587d631ac43c4bd3954a2ab455783cf05521f942b18655186b10a4666c925119533261c88cc899ff33fc6668bd5166a255c4ac84e3036e30d45e989a90e520ae45d7895b02fa31fc1d38cc5138631e457489031a022f443618d02998b2cd44ab8959198a0a7439b8bd51352256c67e8b3512ae2564662829d0e6e31944df89ac98cb2cd44ab8959198a0a740048bd313a22eb40e98559081a31ec459845902fa284c16e8c7f074e340448188d7096a1efc34987371352263c2988461047e125c226823d18aa0a6c637827d18ca13ec6798a2b145a2a3c33f820914d61f9464a8c4f135a0aa4585865519ae2bfc20b88cb128a1b3431e892507d200cc2df89330fea0af460f8163013533ce0be8a1305ba31fc1d38d011206235c25a8c65151e1f946798b149a0725040f382710a4e045a63cc9a918f131be5398b1317e20aa2680c1cd0a6e32844a58d0109f60dd433f8b2518dd340613e89eb13e230bc62988dd042619fc47b8039087a2c943664c6f989e2bfc3664cb99972027a67fc09f0efe1f2434e8903199a2cd44ab895909c606dc61a8bd3135233fc5748c798a52118463c4cff966a255c4ac8cc5053a1cdc5ea89a912b633f459a895712b2331414e873717a626a467f809f0efe1f2434e890312ae14c4230823f092e113411e8c55053626b4637809f0efe1f2434e89030e662a945568aaf079e0aa43f285630852249446586550d261efc25a87930bbe00cc1c88833070e04c2637c2dd1982235c20b84b50a962c2c5f88c6e99ff263c4df89ac99fb2f4436181e7022e0f2c138894116d226b267dc6af0eda1aa2666cb3512ae256427181b7186a26a44ad8ccd17a21b0c0f38511022e113414e83cb047e1cdc1388531131e26fc4d68c879386271c0024cf7816a33e60908340995f12c41f54ccd986a06dc27187290572175c5d78ccd195e27244e189ab166a255c4ac8bd313522eb40e9855918f61034459845919f2074c2ac840d1392271c4e189b1135225644ab8bad166a080c2988461079608fc66f8ae906aa11344818b4103ce31545a18bd719ee251c63284fb145619fc0be8c53192a313c66b8aff06761b3415f846f0de6321c38a841099ef09f44f5817d18a62b9401c867e99f3263c44a81e7022e14a41e58ceb15d20d542148903168218cc5a183e119f2319427d8a2b0cfe05f463f8c53192a313c1d38cd715fe0dd400186cd0b920964250846f0ec21384042822919ed33e613e89eb14ce29b4538817d06e207143f28c531426142c33f82dd105633e401c4caf995e26fc59a895712b2138c0db8c35198a0a7439b89ac99f303742e4886909420b1c270860b010d33de5b6813099db305c3984cd18b92128427080870c160b1c25a879311ae00cc481869d0452039c098820519a232aa67ac3ed072132d663f8c53192a313c62283a715fe0ccc1ba86cd14862bf42e4833b09420afc07386f3040a03f4237841094732f3c6484c45988a2c02657c959036e255c4d48b3509c630d44c78531047e11340f38bd718aa0e8c14e800908c2125c6668bd30f961ca415c85d7175e2eb44e88caf0e32219c51c8c750cee22cc22c8c6509f632d4515867f17be05f43d88c9501a231fc66b818304120cec15f814319ea226a65acbcb0cee22cc22c83a3053a0c7465a4a3984fa27ac539817d0552314c5f8867f16262b9401c4caf92ae2cd44d484e3186a263c1d1829d094625dc5d78949128e0f444f2c40d0ab2074a65ac94718ca13ec515867f02fa32546298c4f19ae2bfc19d86cd057e1bcc2378411178a278c42d4ccd966a255c4ac84e3036e30d45e989a9013e1dfc3e4869d12063334574852908c2079c44a898e999b2cd44ab895909c606dc61a8bd3199a29cc1548a71196a1f9404f877f0f921a74481873310d2299c4df837101ba1a4c32a88cb124a10a453689a9112a079c29484970ac627941e78aa505b927ee19c85dc99e3273c5528aab155e0f3c3578cf10fc92ba6399886913562ba44e78cdf096a235c16e8aa515562abc1e786af0fca1db432a86a911961f5c3c44ae983621a4c10d80dd15d1337e67584290c660f8424b89ab15de2fc4665c50b18dd33ae24b83c90ac61db456c4cd1838623444868cd0996b25640db895713522cd4271898f0a6208fc22681e717ae3154230849717a6175c5d68bf1162632d25e9c9a9138215ec66ec98f03ce14c4347844c999b30d44d481b709c6255c59a8ccd18aa1444226829d047e1cdc298898f137e26b2666cccd081a15640e94ccd986a25dc0db87cb09c6175c5d7895912ae2cd44a489470de22b8463d88b30f020f44662829d0012274459a895712b226a46668b3512ae25643788ae118f622cc4498631117626a45d6894b17ae2254433898f0746118414e84970daa2c9c66e8bd3111233bc2a5841719d6332c16e4cdd813e1dfc3e4869d12062eb466e82dd11ae12d4667809f0efe1f2434e890311ae12d43df89470a96105c19583ed0cd211ac41581c50862071c66f4ccd83ce1444226829d047e1cdc298898f137e)) (q (ReplayFast.packedGroup 6 0x35ce0be8b0d0666290c567833b057e1bcc6298c9519de31fc1d38c010b92128450982dd15de12d446b89030d3a35c60738d65040935be63f83a71802172425080e71abe08126b6c46f0821358e5278d629ad72a2c547854c9acf2a845518d6714e935a628487f518ce1b9a6b3cb9f174e2f9c3ee4d6595a61b344a380fd08de10426b0ccc30f62034417d8c750339306614d8acd047a2b2c5f583cf153e2e7c3578c191782053c6b04c19973e33cc5f38c189ac72f046b0c5090f29357e586833315a61b345cc84ff15c2290c5b886f10926357c5288a5314aa28fc2e888c5057e23441e2864b084e1f043d04d5f961a0ccc5218ad30d9a251c13e84fb0cfe32546298acf01fa0cec15f86f308de10426aeca5114a619826a1cd43147d356e23784109a57217c3734c7195ba0f841c1850b119631c43f28d2b055135665e8834295b308f45658beb15b1355e3ee80f7085a0afc4688939097a0314313856d14e934c604f877f0aaa1c0c10284930f9220cc0988d3307d234c26aac59518d1354e4d58aeb0656177c1f684b505ba33c45774d519356027c3bf87c90d3a240c57784b511ae284c16e4d4f97a225026a6c4b1033134f6224850f1a79352e23886e699db18a4358810104fa29445298a55147e33b42134d498b721c0c31485550d620e440808b1d04f9351e5818413100a289448784109a8b2a346a1cbc90d9533165b887e1107e059466286609a832c4c25a4d3f813e1dfc3e4869d1206284c16e88d7096a26e45774cc9999209f269ec131057600ca69dc09f0efe1c0c2aa839107da202c66980329a731554381820498f32b342df8acb160a0f3c1548aa318f1329e65387e49a6f123c61985829a6b1ec437584ba9a17026c1e78acb0b7d332e1c188cb0c6624941f08cca947b015c1b389089a4732546298c4501fa0ccc0268b711486348a51dc53717ce13fc57086f1126602a40fa8a3f0ca2123c02b8a37147628f43f787870d5e07a43bb80b510c60d0456788190dce217c3668aff19460ccc5c984b706b61e8256accef17d6298c5328c690fca0aa428583e106d20a6c5668acb01360f3c2b48ad498d32e8c3138c6898bf0b7404f877f18be124c10287030aaa0e441f6832b13722baa62fc9b9013e1dfc3e4869d12060b7446b84b5165a25ac4d4852903ce2f5c473899318be33540f7814d0b721c0c314855509161ac41c88131163a0fb413e832b0202324c67e85371a160a6c1998acb19460f3c57f86cd17ce342262fc20518be31641c8855510661074098862904f61ac469983e9015228fc52a827d020214dc69a827b14c629945d587e5055231a4285802307c20ccc5f3836919460a6c57f8acb0d9a34241e74d3586e21be468f8d3505362b2c69883ce9a6b34d453581c49a6b0aa41b483e10a161f9453481c49a67027c3bf87c9106604c413d85dd0dbe13cc0f48cb109ea28e2698cba9173e0a7c5f387dc9a5f02a44fd81e898b30fb41958c9319fa0dc414d8acd14c629942ca8acb0fca0aa41e78c59174e31a431385690135317e34e890311ae12d43df89a90a962fb4589882b082e1be429b832b06e20fb45b98595072220cc0988d2517560ccc6228ca310322bfc3668c3f06da070c27982bf11a20fa439682c1015207a451f865101fa280c51e8b6b18be2d0c5ca85210dcd33b660b85d094b7027c3bf87c9106632c409884f304f60fa40548a3e9a5b0a940264d2193b6125c04f877f0f921a744818ae91a4e0e442aa809f0efe1c0c1028cef0a96105c5eb87c90d3a240c59a8d210576124c696809f0efe349c1c885550e06081424987c90d3a240c399886903622cd452d8a5f17a6086c4d689af16d207143cb84b30fc22f7414b8ced009934b616e88d7096a18f43df8033105626b44d78b69038a1e5c25987e117ba013439882bf078a04243e94d2199de152c20b832b013e1dfc3e4869d1206348416e88d717da0fb425a853707221efc2aa88330d2620ac3818131040a09ec2498d250666328c57f86cd038a29a453587e10fca0aa40f486550582232c4688925038610a461f856317520f3a568c41719fa347c5684c3595562ab455786af05521f943b68655079230d2695c925155234a621486af0eda0f2256ec497047a0a6c319836908520aa41e485630eda2b7267ec4171926152c1b88a6314ca33f2568cb0b15a1349e677854b082e0cac2ef83ed096a0b743df8bd30d2534962498b71148607143f08165107e0134691ccf70311342e13d837115262eac6854d21813e1dfc3e48a5d14be2f4c34987bf096a177c1c88555106632c4381813109e608141f480a904f6124c51fc43f147e04325fcc72b0065321e5e88c8698ef133463b4c75830631d2669ccd300392c0611a8b0095d72fe45754cd599aa096a649cc930b4d347e5fc848096332fe458c4bf397f22fca68ec7f51145346e2ee833903e934665fc89ab15d6284c16e8c7f15a60e9c3668d011206235c5748d170a52315268bc63d0e5600ca569c1cd0a6e32844a58aff087a313c33f84fb04fa27c46288c2e95af125c56b4bf1892e0e0c5f8850b11961f945698789155233ee67d87d697f726ac5fd4af397f226ac5794d15919624941544d1394ce29c453983710fca0aa406e89250d26232c32a4b0d839a14dc20583350da21cec1cc8491188a328c14a867f0a0a) (ReplayFast.packedGroup 6 0x6dc2718baf0e520ae42eb895b175a25ac59689a91a422c9c4e689bd13ba079c288829d0e6e26b2593c993164e05f456c809f0efe354c1c88555083a18a435887c910661a7459689c3166a26a44e4890315d20b4c5a0896b0a52079c13689ab15d6273c4e389b11aa233c416e88d7096a18f45798ccb04fa10a408085bf14762f5469e809b1ab21f146604a3b813e1dfc3e4869d12060b7446b84b50aaa1c0c102849310662f5c51d82bb026234cc698827b07d20f3c3ad80a9046e158c3288beb145e28dc35787910f8a026c63483710df2014c4608d1f0a9a1f4c54381c49477027c3bf87c90d3a240c16e88d715d618f45a18bd7006628ec5f58563079e2a8c5cf8d3117a20d0c41d809b174208846ab4a3b813e1dfc2aa8703040a124c5eb86af15521e443f78a3b17a20d0c41d809b0512015c1cb82bf078a24e43e987e11aaa29d251dc09f0efe1554381820509261f244198bd7026234cc13d83e914752c9e0be8b2712d62cb44d4852903ce317c04f877f0f921a744818d3f192e0b7446b84b5199631e44dc869d1206235c575832b0c7a0fb41c888331972112404d89ad0bc20f2c0cb856913a132e601982bb0262143c3e2809a98bf284c16e8b2d12d626a429481e718be0aec65c8d3b0926081265cc9b913260b7465c809f0efe1c0c2aa8c59072132e61028b2d12d626a429481e718be0aec04f877f0f921a7448188d7096a2f5c62c83910aaa107431486b119722b44528859504fa0dc40808c930df218f468f80331a4626b40e285e114d229ac2b683cb0fca0aa40cb850b13a20f842b48cb29a4714dc596896b135214a40f38bd71a4620645f389ad038a17843f083cb009a065c2ee80b513a20fa4431877703ea0d04373848f148a217c61e8c8b0d992b4616e88d715a233bc5f582dd11ae12d456a83710df2347c6b983e90bba07a43f081c49ae702a451d8a3f0202295413e4ad180662bac31e4cb995de12d2593c9b9013e125c677877f0f921a744818a1305ba235c57784b49a4305f44b58b351352138c67f84ff15c21bc4389898f08c2125c11e829b165a06dc298823f089a079c10183cb126a0e8c14e87370e322ebc39482b90bae256c5d68d21164e272c4e680af04aa32e43df8693186a0b745688cc0964f2eb44ad85d705721ca45d784e3036e33fc27f8ae10de21c644b58b3513521c4c4c7846107460a7439b8203079624d45968531047e11340f38d21092e08f4004809f0efe1f2434e890315d233bc4e88d270a960e4433484171066284c16e88d7096a18f43df869310562c9c15d8033089235cc4d78b690f2e07145348a6b0fca0aa432a88cb124a16fc3f1809a9ae70e8c14e873713592c9e2eb8bd5165a06dc4b589a90a6208fc22681e717ae0d441d1829d116a1b542e28cff09fe2b8437887191296251c1918b270262154c23580d513be1c3c5e284f69ad335a46b989cd12d62cb44d489bd13ba079c288829d0e6e26b26b9c98f0a6208fc22689db03cd35a650982dd12d62cb44d48d691ae605f463f83a71802172425084e1010e182c16388691aea13ec13e8a7115e62fec3f284b50a16235c1f089030c661a742148d6f19d62f5c65a4d73937205f46b98a1305ba05f44dc896b165a26a429481e717ae306427d827d14ce0dc46b7869d1206235c25a8a6d0df2347c0e24c19965a25ac4d4852903ce2f5c0be8c7f074e30042e484a1161a0ccc56986cd1732290c4c989470cfe082464a8c53159e0cec3258945057e23441f486f3028610b44998c191a262c341998a430cfe3254567833b057e314c3798d649a270814073869d1206344c1528d6c9a2726e450982dd11ae12d452188e71ac235ac3f28b150a160f841b482a914ca0dc437c8d1f038935ce24b8d73092e284c16e8c7f074e30042e484a109c2021c30582c710d2344c6378429096a1e4c56b856311ae0f3c481869d1ade103c24e80329ae709f427d867f1ae535a650982dd12d62cb44d48b35128e263c1d186770a62118414e88b3047e171445a874d0012224c22681e71ad227144e389cf15d233ac48184290d3a18cc1f08bf102fa31fc5868ad3074e0ccc3668c011486172425084e101ce021c102860b00a20b1c4348bfb04fa13ec33f8c9518a62b3c07e833b09ee0afc3798411176623c42358cd90fb607444bb8bd90a7535a64e8817d092e33bc5eb8a1305ba07344a38c7f161a2b4c1d383330d9a30045b88a431732172425084e1010e182c1638c7d17ba2f9c24e877704d60cec4a282bf07d21bcc49981f51ad2152c20b84b50c7a2c4c019827d09f608243738a4f10be160a6b4c8d712061a740738205092635a43958d23091e20646954d6980661e4c5898b1504fa1f8441f84fb0cfe356c6294cb58a52079a6bac17d0cfe35d40be8b0d0666290c33f8acf06760afc3798c53192a2b4c3668947196a11bc1528410996b05f45868333148619fc64a8acf06760afc0a18a1318a631fc10488e71ac235ac596896b135214a40f38bd7128a0fa4499864b11a210b4297893905d627ac56986cd173226ac57589b113260b744bb8cb51ace1a7448188d70c7a2ac42378d6918ce2f04527814f0f29319e3ac86e70876319a6bacae912061a7465a4d71961a0ccc5218acf06760afc3798c53192a31fc1d38c010b9235c42504cb598a627ac13e89471969)))) (q (q (q (ReplayFast.packedGroup 6 0x290c5d68b710f420cec15f83c50de61cb44ee849714260b7463f83a71802172425084e1010e182c1638869128e35a437d8a291a4e294c52a8a7109d21f941028d5b01ce31bc6684d278e5205f456986cd175a284c51182b9161a0ccc5cc8a4316e21e8400182590ec228741138b6d114631fc62f833b057e1bcc39689dd092e0e9c60082dd12d62cb44d4894704fa2dac27d84110cfe35d46b0869d08b2240c45988d715d21ffc6938cef03ce0e442a58833082e04c431e82bb0e5600ca6b4c2b902fa2c34199872915a61b345cc8a43175a2dc43d0833b057e050c6b587e5128a0fa449986f30e5a277463f8c5f14260b741d38c010b92128427080870c160b1c43489471ac61b9c6ad8d69023e0a74004877713a135a64d482b902fa2c341998a430e522b4c3668b99175a2dc43d0894507d224cc6b18c7f18be1b9c4ee85d712d62cb46b4817d161a0ccc56986cd1732290c5b887a106760afc0a18d6b128a0fa4499864b11a210b4297893901421bcc396849718fe0e9c6008a1305ba2f5c6b78bd71352284c6b1817d18fe317c54287b105ba0e9c60085c909421384043860b058e21a40d880750fca011415b827d16d613ec237867f01a231d4593819d153a13f4154831f1a7a05f463f8c5f1ac61b9c4d485211ace0f5c4ea80f315ae1c3404d4d6983ce144414e80090eee2742698c49719be31ba613cc7f18be0e9c60085c909420ae458683330e522b4c3668b9914260b740e6853719fe175c5d68bb112d62cb44d484b511ae240c34e80e7040a357c0f387ff1166241422c88351aaa2f3461381989abf31fc1d38c010b92128450982dd096a235c481869d01ce08145eb8d311abd31ee5d8896b165a26a459a89490de22b8427f8c7b15ee0fd414e860d0a2235a263dc4ff176226a463d88b3120a20d40d684d719b9334634e84b519b52fee5fd82a9124a07144658a218caa086a6bac5c90942039c07e82049ab717242508ae919d6240c214869d0c66039c1f082050a162fec5b580fd1ab535be5288a5314ae31bc25a88d712061a746b78d31919e34c26b3c17d18fe317c509894704fa2dac27d867f1acd27760be8c7f18be33fc4b58b2d135214a469081e715c21bc44ed8cff176225ac339883511ce118429482b902fa2c34199872915a61b345cc8a4316e2073429b85d7175a277433f84fb04fa30bc1098b1f084a1a844858525017a330c6ba84d90f420cec4a28003057e0fa412c80a112661d846aa8a1b14422ef438d8b77044d35d650981cd0a6e30bc1098b1f084a1a844858525017a330c58e839114aa294c5288b2d12d626a40f38bcd161a0ccc56986cd1732290c63f83a7180235d452b8a5314a22cb44b589a903ce2f5c63f83a71802284c16e8af3096a235c481869d1ade31543618d1919a135d66ba87c10476355c6aa4d75961a0ccc56986cd1732290c5b887a1000609643b0894507d224cc32588d1118a0cec15f80a1185e084c58f84250d42242c29280bd165a25ac4d481e714260b7463f83a71802172425084e1010e182c16381cd0a6e2cd452a8a5117ae2f343d886eb1ac61e746ba80f9131e006c51f4d758dce148412183d7168e06743a5871b16ee089c04287f500661e4c5898ccb18f2176404d49dd82fa314c1e08b2d05a62cd44d489dd1392270c5a08ad9136226ac5d682b90e5205f4586833314862b3c00182590ec225141f489330c962344216833b057e14bc05081431426239c6b08c53192a25ac29481e717ae118456986cd17320b746b58d7501f2263c4c98d710d3a240c46b84b515de332c2df87b101a211bc6b18c750dce0d945a98b27033a026c5ba8b7716f213f407980851562203c3ee4d75942605f45d682b90e522c341998a43159e0cec15f8143192a239c6b08d6b165a0b4c59a89a91392270c5a0894507d224cc32588d1085a14bc49c80a10de6314c4f5827d09f625ac29481e717ae118456986cd1732251c6ba898f131215343d880d108de358c6b38c750dce2b045a384fd033934fe34e80e698bf073440c820918a613ec4f5827c9aab26a43d886eb1ac61e74542819c9aaf2f5c2e484a1065e18fc49982bf11a20fa41e288c50bba109c10280e7106607a43fd81310d8628fa542ca850dcd330e66187b10dd60bec3ce819c9a631b0c6808cd093bb05f462983c1175a0ae4394817d161a0ccc5218acf128a0fa4499833b057e24e405081430de6239c6b08c9515a61b345cc8d6b1a7a2eb415c872911ce2cb44b589a90a52079c67f8bb10ce620d4230817d161a0ccc5218acf128a0fa4499864b11a210b419d82bf0a5e24e405081430de6284c64a8ad30d9a2e644ee4d3d82fa314c4f589470f6203442378d6318ea104437380eb06ca27440ce8b27032e13f454e83cb1506178453a89af135928ee14e800913a135463df84b493bb35846b5817d18a62f5c4b589a9166a251c3d880d108de358c6b38c750dce14845a3819d003213f44c78ac1131215326b3c9eb135211bc6b187b108221b9c068852118ea2d1c0ce8b2709fa2a745418ab114ea2a446b34a8586ca2a12593c71b0339348627f8bb1135219cc2948d69906a06b40f34c0f89fe303a5d7cbc110be1e5267fccff09fe2b84378871309361c640db87cb09c62ebc39482b90bae2eb44b58b2d13522cd46b48cff09fe2b8437888490e32) (ReplayFast.packedGroup 6 0x256c4b589a9166a2524230818b197e27044c78af704ce0f2c2f089d70f2e26b265fc7a307fa11843788ae109fe2f744ad896b13522cd44a483cf153e1abc4dd898f08fa2bdc43a8843058632fc3324ce38b92128427080870c160b1c3c980330e56338a5fdc5c909421384043860b058e21a453887e517f610a449983e90bba294c5288d5514862e4c5b8893307d225141358bdd0bba29b45338a5314a211843d18c6f13ba2b944de83710df2347c0e24ae5931e0a8463e4c6f8f461cfc2308a710fca2e4c5218b7114e6294c528893307d225142ee826b0f422f745dc823b13ba2bcc5898c6f0552142c3d88beb07c21bac1b4879d0536067456583cf153e1abc1498ae513160e3c0d94ae5931e0a8463e4d5599d62b741f0850b1626277260fc6e7149e307a4eec5c909421384043860b058e1e4c019872b101607a25fcc67f02fa31fc5868ad3192a317c19986cd0dce290c57e8b93149e25141f48933029e1e52698c9a702fa34c45fc89e713de2772698c9e913e227766878c5297f305f44a382b9161a0ccc5fc8561100a104c58184250d42242c29280bd192a19fc27d827d04762ee44ee8a4319fe31ec1ad8a1305ba31fc1d38c010b92128427080870c160b1c4348bfb085229c43f28cff18f6294c5288c5f05722c34199872915a61b345cc81cd0a6e175c5d68bb112d62cb44d487b10dd61e740ce8d3114aa29445cc8bb1135219cc29488e7106a079c6aa8bcd01e22f5c31f88d1118a28fa698cceb15ba0f84698850b16261e4c57281e70ffe22cc4828459106a35545e688af126600cc1f4872b0bba07a2572cc7f074e300450982dd096a235c4818bd7015e09546808ae49a63172425084e1010e182c163886917f6125c214856314aa294c52885d7175a34c456b8793079e2e7c6af8bcd01e222bc019840f0e5634bc51f4d5f99fe31ec149811917322dc415c8bad176225ac41a8d5f0c1a19ac499829d10860fa426d8217128a06cc135898b17ba31f25fccbf91ac20ae40be8b0d06661ca456986cd1732290c5d68b710f420cec15f872d07822daa6b0cbf91ac1330e21483c90ac61db456d4bfb94e21f945398a6d036218cc1f0850b17f52fe667f8c7b02fa0ae458683330e522b4c3668b9914862eb45b887a10c96234446289dd12d62cb45fc8a5514a22ec44d486730a5220d40f38bcd01e22f5c51f4bf997f22bcc5898d31139631c25fcc17d185e084c58f84250d42242c29280bd14a6294415c8b0d06661ca456986cd1732290c5d68b710f420d0443180b5000609643b0894507d224cc19d82bf0142277450982dd18fe0e9c60085c909421384043860b058e33fc2eb8bb112d61e4c5fc8c7f074e300450982dd096a235c48185c909421384043860b058e1e4c62f8ad30d9a073429b896b165a26a44828393116608fc3ff82cb03ce330c6aa8bbd0e961c6c6b48b770066021415d8d0097f320d45e688af17f207a26b0ccff18f609f427d867f057205f458683330e522b4c3668b9914862eb45b887a106760afc3968b6b000609643b0894507d224cc32588d10cf6125449c80a102861bcc4ee8c7f18be0e9c60085c90942138450982dd176225ac59689a9128e1ec4068846f18ea10446b084590596239c459823f0ffe0e4c0f38835115e2c9c12a89cb139a31c42a584171a3a35d2593c2dd0b92128427080870c160b1c24b846f000609643b082a51ad200cc3c98cdf19de2c526b0cb9914862dc44d48d611ad6358c5428b27033a2ddc5bc8a9d09fa02145f18a83117229d44d780230bb2038c033815914622b026afcc7b17962ec44b589a9129220d4306890507260a74459823f10020c743ff82cb150a2ebc0198c550dde1af4613cbc903d535d646b8903045234040988b6d010935a63fa872b11452b06560854c93bb05f415c8b0d0666290c67f894713ba35a44e589cd18e231ec6ba84d906b61f0464a883f0ac208ec33f880509f6104c58a827d160629445298a5514ae1094350890b0a4a309c05e4d7593ba35a44e689cb18e2284c16e817d18fe0e9c60085c909420ae458683330e522b4c3668b9914862dc45d687a106760afc3968d7507822dac58984b511ae240c34e80e70ab608126bac2b902fa2c34199872915a61b345cc8a43175a2dc43d0833b057e14bc1e28cff1ad231ec4ee89cd139631c44e98c7f074e30042e484a114260b742eb8bb112d62cb44d48d7514a2294c52a8a5714e229cc5898d5f096a079c46b87ff120622cc34e890501ce20d41028bcd0e12109c5628ab09aeb05f4586833315a61b345cc8a4316e21e8400182590ec225141f4893306760afc05086f30e5a27344e58c710a96105c63f8c5f074e3004509896b165a251c13e8b6b09f619fc16e89a90f6203442378c75082235d434e890311ae18f468e81e70ffe22cc22c8d611ac61b9c5428b2716ee089c3fa84dd0065347631e80af0066345c68e4d6993ba05f415c8b0d0666290c67f894718f635a426c835b0f8232542b0823b0cfe201427d841304fa2c0c5288a5314aa295c21286a11216149405e8d31184d35a667f8c7b13ba284c16e817d18fe0e9c60085c909420ae458683330e522b4c3668b9914862dc45d687a106760afc3968d69092e0f042ad8b6b040a039c34e890311ae2ba463784b49ad30ae40be8b0d06661ca456986cd1732)) (q (ReplayFast.packedGroup 6 0x48c1f984bb0dd61ec267ac7fb0e5604c4019883319a633d264fca171a62027c3bf87c90d3a240c16e88d705722c9c1998aad02fa1ca45d68947193e2ab415c8b270666285c27f8ae10de2266467f8bb112d62cb44d486730a5220d40f38bcd148a0b74698809f0efe1f2434e890311ae05f43948bad128e28f43d88ce30f6234c404f877f0f921a7448182dd11ae05f45d68977128e1cac0198cd30c7a0fb420b83911a3e155420e87030c521ac4630827d020214dc37584bb07e6048c02c8839084a2c0c20988050a12053c619846f07820cbc15f86f305d61d64047820501fa351c0e24ce3986a109441c805902460fcc25d86eb0a6e2fcc28583e1199e00cc42f8d3713b62f4a51ecbd7179a027c3bf87c90d3a240c16e88d70a96105c195863d07da00cc1c8872b0aaa1c0c0478a3d0409327e638854b17da105c29b863d00661cac61a84251072327c02c4bd397e60f3c565829b06d235bc13e81010d6218a420e855507220fb46a9832b1616105a6b7ca7315e60aa2667ccd30c7a0fb46308cc8986b2c0c20988050a1230cc23783471146218c17b4c61882e347c6304c33948a053c6b14a3d948a053c0848d63186628f252eca6b1629285e16e8aad1a62027c3bf87c90d3a240c67f8729175a25ac59689a9142e33fc5d8896b0ce614a462a84ff15c21bc44cc86151069285e24b8ae918e233342a58429082e158c19583ed072220cc50b8bd7015e0aec1e78131175230fc0e188d10296142465f4a1783ce1ffc459890514f6269c5fc4a7b976213fc57086f11332185441a4a0d962224ca699c09f0efe1f242a58b13082e0cac1f683910aaa20cc3818131040a09ec3fd8d3307d202a451f8a03141a24040f48a7b162928365b687310582234c15f88d104b21cb406481c30ec232ac0428a0d179e2dac4788c90942b1fec5b6833b0c96000c1a082bf11a2096443180c903861d8405a8cab010a07a45e7816119212c9e55687bf0d2634c404f877f0f921a744818cff0572175c5d6896b165a26a45938a15142e296452e8aaf186a19cc2948ccf03ce35bc04f8a4917a52c9e5568d31013e1dfc3e4869d12060ae45d68b2718e22ab4596896b175a0ae46988ce3164e332c04f89a90a52079c693877f0f921a7448182dd11ae1cac2ec87fb0066334c31e83ed072220cc098825515d6105c6778c7917d6026c2b486af153e2aa41e787e515960a6c5854d27965a25ac4d4852903ce2f5c33982dd1a62027c3bf87c90d3a240c46b8cff0e520ae42eb8bad1a4e269c6904d2795c2349c381855507222c746804d2794922ec43788999106a349c019863d082e347c66880b510c60d045604d6f8a96105c5898a4916e22ec46b0826b0676192c1a082bf11a2218c39681c3016a2dac6b78bcd106a26643788ae109fe1b0c4058cb100662c6c1c84d6f9a5a2c525e9c77f0f921a7448187bf0d2630d43398aaf0a961be420b8aab154a297c52c8b71176235842ec87fb0e5609ac019864b0c7a23442ef88c5072220cc09882550d860f3c27f8acb15c21bc44cc8835179a28fc2ca8371135633345e985bf17d6026c2b486ae986b125c5748c3513962f4a667ccff176225ac339852918aa13fc57086f11332185441a4c71892e2ba463889cb199d33465e681c518ca023c1024d5b804616544804c6582ca3192693cbcd1492293c42f8d2715fa0d6c5d78933068e0fa44318489100e228c5128a3c9a4f217c527894500060fa412c89330ec22ebc51188a29a2f023c1024ac195fa35d641f81c495d726ac5754b0b961633f2593cb131a0134de5e08a4f0906103c69b4d6182ca2c52697cafd107e2c52671cd31013e1dfc3e4869d1206338c24b8ae91abe2ab458982b9175a34026afcc71139633ba680ca49141e28440a78d63065e24cc15f83e90e5a25145b5856115f9262e5d889a9015e079c3ff88b3120a185441a4d0393522f542ec87fb013604c45b182bb1a05338e67f8bb112d619cc2948c5509fe2b8437889990c2a20d2556cd31013e1dfc3e4869d120612d446b8a1305b934b60b28d2c955f2abc3f28aad0a16338c1f04ae9939a2ba2670c3f319c20cca64bc7e50a160f8467182dd07da0e442aa841d0c521ac40808819075e1b9c64b8d630a5e288c15f883111452b961ae80a099c72aac67149dd8c42026a64bc68d00660ebc64b82dd07da0e442aa841d0c521ac4080881918361b9c5588a4f18df0ed42c14d558a5219cc67f8bb112d6315427f8ae10de2266430a883495ef11ac00283f912813106019880b1882242265fcb6d0ff616da671cc971396273435782a917d633c61b4823d0535325e6788c96957f2afc5584ccd8f7e20ac34981c514d229ac3f282a9199a195260fc4171a3e071266fcccb0fca142c1f08ad304da337c56e4ad3990e250463c8c5f96c6026a586cb6712812fe65d8896b107a315441a87ff0a662412679cbc11732125c2b18ad7079e33cc04d8be7174217643e380c49a630ae45d687291a622edc1d78bf909f609f40be8b0d0666290c63f8c5f0dce2e4c5b88ad30d9a307c49983e9128a09ac2ee8c2f04262c7c21286a11216149405e8a7314e2299c52a8a5314a200e4044868d12fe229450982dd039a14dc67f85d712d626a459a87e517f6338c5798b130552142c1f08369053608f45658beb15ba1bc457084ff17ba) (ReplayFast.packedGroup 6 0x1ca455686cd15fe05f416e8bed0a6e328c1998bad16e22924698809f0efe1f2434e890311ae12d46b0826b128a0fa4499833b057e1bcc39687bf10562c4c5e08a4f128e071441f8a0f1422053c5b58795054a0f0450c8410962b29a458a4cc59782293c3ca8367096d349667f8d31013e0b742a5841706560fb41c885550bae1dfc38187c910660ae43948aad0d9a2bfc0be8bed0a6e328c199869d1206235c25a87bf10562eb45d8896b165a26a43398529106a079c5e688af057608140988d25025e331458a4aad94262ab2657c3390f3d2ab64d38b2d12d626a4698809f0efe1f2434e8903155a32bc638852903ce276c53d8bad05721ca4698809f0efe1f240be8c9f195e2ab434e890318e233fc596896b176219cc41a8bcd15b20ccc4bb8033188a26a429481e717ae1ec416e8cd503de05346ba881917e6352428583e117a631045918470988300cc395817d0e522eb44b589470dd612ec1f9808f0246081402c8839084a12ac5818afb082631026bac7b1128e35d4375853717e6142c1f08bd31a2e354c5798cc896470b7466a81ef029a0a3c012856f0fd22c8c3588b1d1979345e54f8cef17d632543574d758e5612ec1f9812300b220e42128b03082620143fa846f114612241f481f517ce123a4bbcc45165a25ac4d4852903ce1a7448182dd11ae18f46678aeb1032276c6778af517d632543574ad9965a25ac698809f0efe1f2434e8903155a32bc63889a90a52079c53d8c9f02fa1ca415c8bad14862b64596896b19fe34c404f877f0f921a744818aad195e31c46908a4316e22ec43398835179a074c63d8ccb14f60b7446b8c9f02fa1ca415c85d7175a334c31e83ed082e0e4468f85550e0625dc66880b510c60d046ba87a095b300cc3958acf13b63516596896b19fe34c404f877f0f921a744818c711a42290c5b88bb10ce620d45e681d3135214a40f38bd705a6332c15c85d7175a2cd46a289ab138627246a98ad915e62d041c885bf04fa155420e87030c521ac408088190dce2d4c04d87c704d60d0443180b51ab60dc437c8d1f038a319468b4d4594862dc45e6877f19960b7466a81ef029a31e46778beb15ea1abc64a881917e62c646a4850b07c22f4c550808f040a315413587c70ad2026a62ac33b0c960d0415f88d110c624e446280b51ab6319453a8a5114aa28fa567cc53159e000c12c876118a92bd654f8aa715520f3c57a82a8992b1ddc37349778d3a240c16e88d70c7a31845758ccf165a25ac4d4852903ce2f5c4a385d919ea095463c809b16c625dc40c8c53192a2b3c4f3833b0c960afc46886f310ca23141e0846f0822038c07e8d45147d25de47382d3165a26a459a894b0dce2a145a98521168203ac59c89d10c06065c293865a995f29ec698809f0efe1f2434e890305ba235c2a58bed082e0cac31e83ed072215543818caf17ae2ab45778ccd085234c404f877f0f920b742a5841706560fb41c8883314f61a7448188d70c7a00cc5f68c9f02fa33fc39482b90bae2eb44b58b2d101625dc2bd86c303a604c413d8a151322348424b8563079e2f9c684497794f634c404f877f0f921a7448182dd11ae152c20b863d0066202c5568aef199a10a41e4832b07da0e44419872b17da14dc64f817d0e520ae42eb8bad12ee251c64484ff15c21bc44cc8a7b1a62027c3bf87c90d3a240c16e88d70a96105c31e8033155a0cac1f683910aaa1c0c3958bed0a6e327c0be8cff0e520ae42eb8bad176225ac4d48977128e19cc473883515d21efc4158d2f0682218c05a8cd095d30ccc6228819150a023c1028ae90dd61ec2644c4970eda08f42df8c891ac234bc001834104b2218c32480b512022c5413d8d2d0262314c12a881919e61b9a644c333188a206464489cb0d5e1ec437584bb07e6048c02c8839084a2c0c20988050fea0f042378d1d00a610ec6aa4caf955a2cb44b589a903ce1ffc4598459120a00cc3958537193e33fc15c85d7175a2ec46578333188a206437389a318f620d4542803302fa1ca45d68977128e1ec43758ae9011e081262ac46f1ad132be5d88caf134e20d2657c7bf105634bc0c78caf19a126464c889a30dce20645674c89993e1b9c3bb8ad6988320143fa846f021235a46448c4095d32c044858525017a12ec3ce83f3033a048c02c8839084a2c0c20988050fea0bec1e0846f021235a46aac7591062340e1ae82ea95df26ac5774d2f948634ba53dc2dd155a34c404f877f0f921a744818cff176225ac53d82dd155a34c404f877f0f921a74481895b12d62cb46818d5518e1340e3fd869d120626a42a5841706560fb41c888331a0604c415d81e70a52125c574823d0b7e333253dca7b18e219cc2948c5509fe2b8437889990c2a20d253dccff12d62cb44d48a7b1a62027c2a5841706560fb41c8877f0f9220cc556869d12061ca45d68bd7015e0aec0988b6d17f2233c27f8ae10de2266415d8bd71a6233fc39485d7175a2ec44b58673106a2f344578d3297f3125c5748ccd0852158c1e78ba9187e070c468814b197e28640424a7b83ce1ffc459890514f6269c5fc4c9f942634c404f877f0f921a744818aad193e285c6388b2d12d633fc0e989a71a41285e50b8d31013e1dfc3e4869d12060b7446b82b9164e0ccc0be8729175a251c2a58bed082e14dc31e80330e5630d4212883900b2))) (q (q (ReplayFast.packedGroup 6 0x228a4c5c333188a328c41c881915fe109437386cd186a2b4e34e890311ae12d46658bd50ff617645698cf49803202c5b8863f068e234443184f1100e26ec4c7898917ce123c01f837d148131fe3958a4f16e20b740be8c7f074e30044b589a9166a251c3788c35084a1a844858525017a262c1f480b309122514451826b0f4228245ee84df06b615842b28baf0c7e2fec4688b6b09e227f45208993131e0a8420a498b9266053c6624abf8a6e027c3bf87c90d3a240c16e88d7096a1a341d7854b082e18f455f8b150d1a00cc52e8d61183620646278aff0d9a290c5674abf8666311440c86e705ba235c2a584170c7a2afc0194aad949e0ed43b1817a98df293c6518aff0d9a1ec437584bb07e6048c02c8839084a2c0c209880508de228c4188489057e0fa4297893318de2ac255fcca315fe1b343958c35084a20e402c812307e612ec37587b098372dc43468033075e2edc3738a4f149209ac19d8945057e0fa429789331836331455f858295df269c5098aef1a62027c3bf87c90d3a240c16e88d7096a2ab4638896b165a26a429489db03cd2ab6698809f0efe1f2434e890311ae152c20b863d096a1efc57782b90e522ab43668aff02fa2fb429b8ca306660cac1f683910aaa1c0c2eb898b006635845b8882b19fe31ec4ad8bad176225ac5968a4304d60d0443180b51a2e334457f817d0a6e328c1998393047e0b2c54287b099a320d43d88cd1150a2f541c38cc108b209545b388b30db6250268bcaff19460ccc64f87b093172bbc67f896b165a262a577ca1315dd29ee0a988ac95df34c404f877f0f921a7448182dd11ae12d457787b114f61ca455686cd15fe05f415c8d17199a2cb44b58cff1a62027c3bf87c90d3a240c16e88d7096a2bbc63889a90a52079c5eb8bb10ce620d45e6826d11ce1ec453d8cd503de053463d817d0e522ab43668aff189e0ae44ad8bad1292251c5b88a43150a2fcc58c8d49199e142c591803307c235145e98387153e2a845cf8a95011e081456b8cef17d61abc64a847119421bac21e84bb07e6048c02c855d052a0c6c35b8adf15ce156c08488f70826084c4028c2f0ac203f43d0833b0c96251415f88d107d21bcc1e2893909e219ec0fa84110e121f4c50c861d09660bf45208a75156606ac4d78c3a9a2f0ccc651853717e6142c59183e1026611c45e98599066a1b4439d839909220a5418d83d90d6e2b7c21e88f7042630bc13e81010d6218a420e85550722354c68b4ad797aa270c4e38aeb06863302542ca4316e205f457f88c309561094350890b0a4a02f462789a91292251c29b881919421bac542843d09761e741f9819d024608ec02c87a10aba0cec3258295057e234418d86f30286028449c867b0d6e2b7c57382fb11ee104c1098805185e0f041b98d6b08221c6c1528b79153a29d44d780230b2a2a4c0334ccd92d633fc698809f0efe1f2434e890305ba235c25a8aef18e22ec4339861510692bbe3948aad0d9a2bfc0be82dd17da34c404f877f0f921a7448188d7096a313c40c8aef199a10a453d8ad719fe2ec44b58bad057234c404f877f0f921a744818c7b14f60b7446b84b515de3334214817d0e522ab43668aff189e2fb440c853719460ccc2eb854b082e0cac1f683910aaa290c31e8d250066202c6908835081a15640e98b711ac209ac1a08863016a192c46888c506760afc43281430de61cb438187bf10562c4c46184ab084a1a844858525017a2cb44d489470a52239c0f38a8517ae33443d886eb0f3a067411d8a0f14220bec5b583c106e635ac20880e301fa350a56bcc9515ad34863398c9515ad3496698809f0efe1f2434e890305ba235c25a8729155a1b3457f817d17da29ec62788190dce2bbc66684291a4a0c3456b4a7b85ba33540f7814d051e00942b78d31013e1dfc3e4869d1206235c25a8cff18f61ca455686cd15fe05f415c8bad176225ac59689a91292251c5278bc114f631c43d886730a52348441a81e7179a2f5c5228ad912d633fc698809f0efe1f2434e890305ba235c25a8a7b18e22ec4339861510692b6656c8bd703a62dc45228bcd1a62027c3bf87c90d3a240c16e88d7096a1ec466a81ef029a05f415c85d7175a33b45b88a451a62027c3bf87c90d3a240c16e88d70f622f045278aff02fa0ae45d68949128e334c66783ed0a6e0e4465086eb0aaa10f425d8703011e0fcc102812300b2157414a831b0d6e2b9c0a7855b082620142b080fd0f420cec4a282bf07d21bcc499841114321e52676c033193e14dc5f98b191a92142c1f08bd31542023c1028ced152a120c5508a451782293c19d864b128a315415f88d107d20f1449c842d12661f7425b8583174e1bec20c842101de1f4c52a87e114e933b63d0826b06b613643e08023198a33b4197841d057e155449c8391163a20fc53a4ad98666328c29b8bf31632333c285803307c22f4c0e98aa109062a5456c827d0e2e04cc2cc83350da21cec1cc8491052a0c6c1ec86b7087a1c9c0a78ae70f2a104c197863f068e201415f88d110c60f043798939085a201c3ee82fd174e289453a890f054a104256cca451782293c5288a55147e2314468863f029e12da64fcb71148a2f045278aff1292251c65086eb087a12ec1f9812300b2157414a831b0d6e2b9c393814f08261e5440289330ac230943d04a7b8572) (ReplayFast.packedGroup 6 0x31fc13e81010d6218a420e855509160e4428c83ed06562d7c5f38ab305520da414d823d17d61abc67e880710c60d1c64f8c689947251c3d88c6f16460b7466a81ef165a07d456386e708e2328c3758aff09761b341f9812300b220e42128b03163e104c109880508de30bc451827d0296040446886b1038618a420e85550916146457b8b4516ce30fc0984af797ce123c3b384d30a062bda660c8190dcd31a6373847119462bfc36688a3197e04c4002894107f20b842354cfd891e1d9c26981d715ed2ace20b8d1f15652d7e64989cd16ce2d945af813119fa0dc413d8acd152631a404d4af795ee04c261fc4d3187d31be62285371032328c37586e715fe12ec52786cd07e6048c02c8839084a2c0c209880508de228c24483e912662f9c2c14a5d847a16fa58acc450efe1f2434e890305ba235c25a8bed10321b9c5228c4505ba2fb440c86e70a6e2c5452e89d318dd277609481f505ba2c644e9832b07da0e442aa841d0c521ac4080827d14e62ac421d8be70ecd2c163e3862101352b865b889450bba0d2c1358d5b0f8e2b8458285bf13b92b1e527893317ce160a652caef0d1a2eb44ad82b90e5234c40be8bb7075e25fc55f8ccf00660b74596872b070e1b3457f8ca517aa027c3bf87c90d3a240c46b84b519aa07bc5f68c7104da2c345634ca58a6e32940be872915de1a345d6895b057234c45db83af12fe2afc66780330e561b3457f8c4f070e2f5404f877f0f921a7448182dd11ae12d45968819183631c41368b0d1982105c5fd8d1f18bd306e52e8b151ac2306a667c09f0efe1f2434e890305ba235c25a8b2d128e18f466784170a6e152c68f8c710f6209b437584bb07e6048c02c8bfb18be30d451a8c1f06663114651883910322bfc21286e70d9a2c0c209880508de228c4188489057e0fa429789331566274c558876317ce05ea61ac5370f621bac25d83f3024601644e98947186a105c68f8b7117a62fec20b8d1f126604a45d78c9f15a530d61998c45194620e440c8aff084a1b9c61a86cc956729ac0e24c1f94662924373881918a6313c57f86cd08de228c3b082590006307c67ac1650ed621e2569c6e71032314c6278ad315fe000c366825908de1d844514c5f8a6e274c4e68c5f17aa33d43fd8b0c98bf1b3457f8c4f1946206419986e714922dc45e9812912661f9428583e1175e2a9c1548369159a327c3738819189e2bfc3668cf50ff6317a5e9c3e9128a09ac0b281c497f7105c68f8a690389327e5278583023a1e525d7cab114d6071255fca1315de1a344bf83af176e34c404f877f0f921a7448187290572256c5d68b2d05ba235c25a8abf199e2c8c0198baf193e1b9c2388bfb17da1ec437584bb07e6048c02c8bf30a160f845e98ccb163233540f7817d165a251c207880b14860ccc651883915fe10943668b03163e104c1098805185e11bc13e88a30202052c24486b111a20fa431481c303ea107424789090aaa122c1108ab30a060e4428c8c3f08d6354c0988c7919bd2fee698809f0efe1f2434e890305ba235c25a8abf17e62c8c57783af193e1b9c2388b2d12b6175c4bf868d175e2fb428583e117a6333c0198b19176e05f439482b9175a2fec2eb8d3105ba2afc577868d013e1dfc3e4869d1206235c6678033096a2fb45f9850b07c22f4c3d88b23075e327c37384710dd612ec1f9812300b22cb44ad897f175e2c645db817d0e520ae45d68acf192e109441c8c0106652fee3668aff19462fec1994c5f97aa176462f894095c32b8443c8d5d009a2a1c53a4bfb9016103c5508b7117f60fa44a285dd069609ac6ad8ae182ca2b825fdc80b03ea2f9c2474c979a620b7466a81ef157e2bbc346809f0efe1f2434e890311ae333c019880b096a2fb45f9850b07c22f4c2078b2d12b625fc5d78aa119962c645db8729175a251c5818b1f0826084c402846f185e228c13e814b0912040446883e90d62070c49981f50c52325c2478909083a0cac1108ab30a0615542458aeb187e14640988c7908d6337e66f8499013530062078aa118020e5c0fa82bf07d224e44a285dd16e209ac011816514ea2944529880b03d130064058be7091d327e596895b1a622bbc4bf868d05ba2afc5d7809f0efe1f2434e890311ae12d45f68bf30a160f845e98ccf00662edc5228c9e95c329d463fca5114a607a264fc80b1a6d2ebe04f877f0f921a7448188d7199e00cc5f68b19096a33540f78bd508920e1c66f8ac799822b1c630810104f92e7e5cf840f152a1f72569cc4506662dc46278aff0d9a09ac57e8a7d183d262e15f893914e92afe29b8d31013e1dfc3e4869d12060b7446b84b5128e2eb44ad82b90e5205f45778abf0f621bac25d83f302460164638826d0d1a25fc1d78b2d131634c404f877f0f921a7448182dd11ae12d44a38bad12b60ae4394817d15de2afc638826d0d1a25fc1d78bb7165a2b4c5218bad05721ca40be8aef075e2ebc0be85371a62027c3bf87c90d3a240c16e88d7096a251c5d685d705721ca467f8aef114a022455f87b118e21e8c230868d075e2edc64f8a4f12d626a459a872b18fe2b8427f8c0117ce160a64fcc9f0d992ebe3738819189e2bfc56786cc95a700cc31e84171486347c5b881c502ca09ac4a2800307d20964499876115a6293c5f3858295a71b9c40c8c53189e2bfc366846f15a6)) (q (ReplayFast.packedGroup 6 0x1edc25d4ce387b2042a580c90b16012c9e23b8b26947b208c593c3ad15912f465d885dd07d2004422184b8962b2f1c58a4d37978e15b45f282c1097a0134541887697b72f6c69b4c2b976230aa60dcbbb18352afe5ed8abe9ad32ed46b44c239762308a65fcbb5197d2c365e88b0c942f2f440024d3397b60bf25e5cbcb084d2fe65e587089aab2ec425c4d1d976221c2679cbb10b0d34be5d8879a95d32f742da4c8997aa087a684cbbd020526464be8758942b2ef43f54c65977a073a65ecbbd09f92bce5e8846698832f9436b4d7597a21d1a4bbcbd1025931565e882d899db2f6c3084ad997b61d9a6a1cbb5077534865da80849a4b2f6c2474c3b978e0e32573cbc712012b7e5e381e899432f1c0264c95976a16da56bcbc70a25254e4a984109a8b2ef41074d4997ca163a666cbe501892a165da82a299a32f440c84d1797ca0bfa63dc9af0f2d2a1e5d8883498032f2c1264c9797961af263ccb7300cd337e5e386609aa72ec40c04d0393aa245262fcb5b18bd30ce4be846f172a0f040a7850918661d64681832e98c3293c6304beb949a2faa569c9a903cd2b1e5dd8ac69ac72e546b14d5d978e357263fcbc718fd327e5e08c9e95fb2eec57e4cab97a232aa5f6cbe517d92f4e5da8c6e96df281c5b74c1d949e307260fcb95186533f667e8394946b293c5ca8c609837261c5aa8c1a986b110c5d88a5514a216f46154c8f826220cc3e44b9f93a629545288c29173e323c1ee4d618882157a62fcbc104621482609cc13147d2c2e5b68b0a987f2ef438d4acb977a10d2618cb71177608446184c0398061e7a625c3390d6531ce23587c90cd21a724a6cb6b06ba1cb2582c59f0506104c582894d129231ca582cc4b160929ee368873b073229ea575c1ef19ab335405b832b15d60a6c56582dc98ef31dc3d84af786560fb258fc60b12ab021c57cc4e1199712842e48d0d9a1a0e9c6654b1382662c8e5918aaf1625343601c867f06ea3432629cc530cfe13ec4f8827c960705f44f48b0298a705f44f48c529a1b2b6c13e4add8c662b7421449ef93de343457c49ef93de09f25fec17d13ce2c0e582842516052be60be89e718a52b2657c8ac8975f328c5d785049947328c5fe8955129231a2651c95119fa2372634c907160d33f667e8c69018e20bc19f4c6998d21e943be80c698d30004426833e99fb33f463480010ad60cfa634c7a50626031a67ec0c702920cfa5afcbe504d12bb6617821313e227bc2fd88f710462bb446e4ab393d62c14581842502f931865e0858296172f4452b8a51022a2e943a34bfb8e0e15846384aeb882e2bac5fd8b0b0fc931c65dd8b71176231c43cd49dd8b320cd257dcafb04c131165da822698eb034463a4c91979e1eac6484c6f8d362dfc4514acf91ee150a627c7f50e960eea5b3c69d0f912b1e4c381f8996732cc1544c6d813e1a746364d5b9556254c13e817d18a619fc27d809f0efe1f2434e890311ae0b725d7c97b175e03b4350890b0a4a02f443980d10f612c4e2a58417065602dc0f7814d051e00942b787e90e2e1ac413e86291626107425a85550bbe0e42582c0db08261ef4402894715912b364d58cef19d72bd45fa4add99d62b726b7c4fb0411326e64d855c975f0c6c35b826095c3293c5e087949633073429b4adb93d6314c0be4beb949e2f04087886a95972aac552823d15962fac56d4ccb98ee1ec25f9c441069931c660487a097db0fec5c0887698372c3c46681f2962b31fc6058b08985b0d1c6168b08994b2ed44af82a2999f290c5d885f908ba28142de8bc718fe302c0c04abf97a2295c5288cab121229de53b81c295df284c577868d175a256c2eb82b90e5234c40be8bb7075e25fc55f8ccf00660b7466a81ef013e1dfc3e4869d1206235c25a89cd13962cb44a38ca5162a3294577868d175a256c2eb82b90e5234c40be8bb7075e25fc55f8ccf00660b7404f877f0f921a7448188d7096a2cb460d8bed18e209b44058a4317da2fcc28583e119962c645b88cd503de274c4e68ae107d204a45d78b7114a2294c6b781e906d202d45668863160a0d041354baf84fa04043588629083a155424583910a320fb419584171926347c5d78aa705520da45668b0504d60cec1a082bf10c624e405a8901009a356c13d837114ea04c45868b65086200141fc846a98373294577868d175a256c2eb82b90e5234c40be8bb7075e25fc55f8ccf0066027c3bf87c90d3a240c16e88d7096a306c6658c7104da290c5b882dd13961dfc3e4869d165a2b1c5548bfb0d5e0cac5f583ed047a0e4433485bf1066202c582826b128a000c1a083e904b2218c0fa8649016a2404026827b02622c345b3800507f211ac5f386210ece026c3ba83fa958f05f44058ae107d22b1c3738819189e2bfc56786cc98371a34019877f0f921a7448182dd11ae12d460d8819189e2bfc3668a43159d2c561998b1518e209b46378c4517e6142c591880b07c227746308ab304fa0aa408083690d620a6c314823d083a2fac2aa848b0d5e14645af8be719fa07d440383e910c612241a38aad18d1277616e832b07da0e442aa841d0c521ac4080827d18fe17741f489dc988b311440c8a450dcd31be3bf87c90d3a240c16e88d7096a251c58a8c7104da1ec466a81ef139a272c5968c6f17e6142c591880b07c2328c1f484890bba) (ReplayFast.packedGroup 6 0x336a730cd0b14ba397e4e58bf49cbb2f545768a5714aa29446338c4901be2ca471b8cab0fbe367c72d845d147d396e4b788cf1a75396626e830d1caf2fd45f74ce594262f5452b8a5101be244c71b895519562c5c672836c9cab29c47198ca715ba239c58f8a6d14ce269462f81b5159a347c57b4e5394da299c71e4e5199ee25d2727c49709ba0c346744e4d9a8229b453384dd061a2b3468f8c829c9714dc66d8c6d98da0732724cc9b1b6d391e4ae8a3c9c8b27c461789eb1a5b2c144a5894f12a234b2721c80b18fd39066db8d35193538fe4d58d1f15ed300e5228b970faa16b45af8c031c4138f64d58e3b9a3e320a71cca6d1bf131fe64e8bad18fd2c666938b191a6938de66d8af89c6b195c51e4dfd963e29b45338dfc9c672c7c5368dad1a9538c652b8a5117522bca717cac114da29c45104e2d8476297a715ca9300ca31e2714ca11141e3592713ca6119053896483805519fa364a711c5bd1a5d38862468dc89c3f20fc52f4e1d94d6347a70dcb231a69386655d8ac51a652c0e5098d8e97fb2acc5fe8b031ac935e66da8d2b11222bea5e7c777036a33aa644c2111042319c5674a179a9e285c64483f905de35e45e74c899a9e285c1fc8c889c2f134c405827b15be32ac38a8a389a1b36d457d4b25964a3432682c5f502b620845cc8a431a0a0bec57e8b77067638565728c3e9a0b290c2b08b991042370c6828c449c2736dc57f4e119b1a0cea6a3cd471936383e6db8c489c1b26ec6914e0b948638265cd8c569c0f291c5cd8c309c0b252c4a78e03920e36fa58fca13163d38063f18ddc9bff2da46ee4cc3892e330a6fec9ab1bf736b46464df99a3e36aa6fbcc43190937d601f8c0e9be72bb45f849ed93da2fda6f7cc9b198e37ba504ca07141231126f8ca5d1a1627b654f8bf4959f2b3c4f685e30bf604ea4f6c9e913da2c1a6f7c5371a6937b6211846f1a5e2c846224deb9726370a6f4cb93148608ec1158de79b8630145704de59b6e31225f4c1f317d1378e5248a4d19c22ff45818b0518d12c9e02a8457100a23742f182470e4619345934be9920e01545f44d0197762e4c6804a3d80aa115c40288dd06f628f2696c05508ae20142f1803d164d313e5da8b8f189d2f065ad8bc106ca14825e3c475178e34b259ccb390a4e196c3014c3793a6048445b8c369bc3262405d818511c5377e4e98711085a30da63dcb37033631ea6eecb37031631ea6edc98904ce238a6ecc9d3053e30da6ebc9d3012a30da6eac9d30b8230da637c1dd176a1a242378c6e9873292c5dd8b9b140a2dc45d885f908ba1f1c61c826a99eb2dc45dd847519e92ab65e087271559374e54c8be30471374654c8be302b12f165e28a530d592c3e4c38bbb161d2f665ec881c9b9f2f5c52c853e9b9b2d6c5e085209b972ee43384dc99782293c25b4dc79782293c4354dc59782293c0bd4c8197be32026e1cb7117761e82631cbbb18c537065b88bbb10f1315e5dd8b7118ad25d65dd8b7104d5297e5dd8b71097d2f2652a8bc914be1b2a5e7cbcf12ea23926dfc05508ae20142fd8a3c96df2ccc388867d16dd2b264838805111e2b2263cc9af088214d463c4dbd935e0ce41038c789b7726bc388867b18f136e64d783a518f12c4e3d8819d162616643224c758f6231d40ce49dd8f622c4c4ee4ca9866632a41cc849096030ccc58080bd0a4929ee53d817c9b6f05f414a831a9b6b05f421284aa9b670984366857508792bfe13086cd0d6e2bfa6d8c2610aea042a678ccf105512bde1b880330df21e4a649c37105ba324c57b4c7786e200cc649863c9907320c1b84c8d991a0dc24aac2dd08d6255446b805099a70b740198cd307d92bae16e841715ed336e66d82dc963f2c7c16382dc999704c41028ccb1066039a57ccaf9045204c2623c13115d6311a69fc2051a7e332a6b7c27d0dce35bc63b4cc784fa331c0804cfb99f60f3a52eca5d0135335666a851908d536be334846a94431f9451081c499cf339c3f24dad9056071268fcd1f038936ae01984170c79352e01987bf0f252c8e5918d4a935b1a3c46d89ac9b53149c2f089ac956304843a28ab094eb04842648a74948304842158a409b4f04844a14da58882171c07f4da38882068453a4953888222344a94b6b88821b245b54da188820bb26cfc44107b9367619c834b14e9366e19c83009b330ce41124d9786721b7a4c7c0bb0256263a4e8c8a90f5a27426cac8a90bc9364e263817516d5364626388509a070d7400f8d029b1f0d742978ab093230d7417589909b1b0d7437989529b170d7424a4d8986ba06ba6c3c35d019136161ae88649b070d743114d8186ba117a6bfc5c30e9935f62e1831c9af7170c4004d798b861b52569c5330ffe2b4a6bbc6cd048e0aca633c6cd07b210f2695c6cd11862bfa582c8dd0bc60dec09d4acf91ba178c5678b0499b31c4440a8ab097e31c440078a7497131c444438b889adb1c442788a409acb1c442ed8b6a9a271c443a84c198e22100a65ac71102ed35ce06589d095ab065c4e84c8b898a27425a0c2d3168130f6101898e9a4711844c74ad18e5e2b4a62cc51115a534ee2948ad2997304a45584b7585ae2ac26b8c4651561355e04e80fe9a331ecc53a4cdd870226426b3c043132134f60368952963716045b54cb18f12232a560c1b110d1349e3bf809e9a8f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c452b8a51185e35045578ca7163a2b741c88daf1d0a3a1c64d87271c353a1e7428e8b12f239b45e68bd515b627c46178db719c61c9c5828cc1039a39cc7434daf9c72028c7478c9b1a6a386c29b81cd1a4e2d9c50c8a1f0a1231fc3ef807f162e36bc30f8845122632cc6478d77174a2c146ba8967166634ea747ce6d1d1625e44f88c2f1b6e338c30a8b049d0b39b458f8a6d14ce3a144d58d1f1d1e110c0b48af69d1f3a1458c8c9b1b6e338c7458dfd1ca639f45578a6d1a3e26ac4bc8e6d163e27c46178a67160a3a3c5e68bd51d22393c6724e8f82d22bda672c0f11a7d3a1674281cd0a6e339469a8c9a99cb3a2c74281cd0a6e33944bd897917aa2acc7378ccf1a6a399c6704e859d0a349c5b38a1319b53a166728e6d088605a471c4ce59d1625e473689f1185e33947428e8f039a14dc7248b051d2e3a2c6728a73163e38bc68a8e6d1d1e284c66d81cd0a6e39244bc8c2f13e22c145e68bd51d2a3a2c6728e6d1d1e284c66d81cd0a6e39244bc8c2f13e22c145e68bd501e2393c69f4e959d2a36dc7484e978c2a38ca74ac96719362a947498e731d013a4e5eb84d31a762cbc57c4e9199b62f545768a19143e1fd46338c7f1ce601fc7408b1709a625543b88af89c9f294c52a8a51143e286c7274e4999c634d47244e8f9a4e2d9c5098cda9d07294c5288bad15bd33967368ce502d238e2672cd411d1633946a08aaf163a0e447368bcd17aa39ec4908a5714a2349c5b387f51432287c63f87df00fe2c5c6d78e731d0e39146bb87711d06323a672c1cd0a6e34d464d8db70fea3a22743cd271a822abc58e839114e2329c56e8e8b1cda2f345ea89671d0e3394746cbd709a634ec5978c8e9ce7294c5288e729d1329c46538add11ce29cc678897915da27c46178ce318ce2c145948b511346259c69d8c5f13b633aa601c08d1aa5305e2e88c1717f139c6610866c9d172bb47078c9b16322bb47458e0f193639c46018d411a4e398c5b34b199bfa394c73e8b671631300e73d892115da383c64d8a7314e22abc6538d351c3614dc0e68d2716ce336c3938e390a1236cc03d8cb3172e300a739ce7301513a2e5768e8b1bfa394c73e8b671a4e073429b8d351936383a745caed1c1e3a2c7448d411a4e2d9c5098cda9d17073429b8d3519353a265398a71194e2f3c6784e879436287c6938bcd14a6295452880f11a72393e5fc82371ce727ec5d68ade9d0329545288a3e99cb29545288a3e9cdb39b46728e8113a239b47398ce519c636dc64d8a131a6a14dc0e68d2716ce336c7428d4093a329cc58f8e2f1ce634545768a711c8a268c4b38e470ce619ac4828add154a329c64d8db713a2319c3fa8e4f1c6527466ca8b2916a22b4c62f89db13a13a165398a71194e2f3c6784e8389a632aa740caed1c1e326c7408d2716ce398c6728e6d1ce639346a04e81839a14dc69a4e7f9a422e1c6664e7d955e336a726ca7314e2329c5e78cf09cf7277453d4ce599ca326c73d8e71839a14dc69a4e7b9a4e2d9c7318d2714e62c7c7178e6d1ce634546728c9b154a19cc70d8e7b1c8a39c44d38e469ce339b47398d4113ba29ec4908aaf14e2329c6938aed14e61c9c7388e389c6b1ca471a4e718a12300c6d98b9700f632ca601c9dd14f6248458e839116ce2f545768a7314ae294450e8a19143e14246d980df122601ec6478daf19662c5c5d286990b6235346068cab18062adc5228dc8980729cc5388c0319b139ee7368e731a82277453d8921155e2c741c88a71194e2d9c5ea8a7314ae294450e8a19143e14243938d771c72037c489807b191e36bc6598b17172e2e945228c030d3216c46a68c0d19b2372455b8caa94b712741af87c51be139765298a511ca230ea552ca7115ba329c69a8d410a6e07346938b6719b62a945558cc299cb39b456d8aed14e236dc7078ce31426286450f8e4512ce33947368db719c639145768e0f0ce6269c7234ce595ba329c6a08cdb16ce349c0e68cc10a121c9c6338e33165233945eb8ad3120a269c7234e73963e2b6c5768a6d14e2299c4d58dfd1ca6347c5578ca719b62b745b386731a4e073429b8d35193636dc7078ce31c8a391c4d189991982303c2848c6716521c9c72d8af69c8f259c4bd897913e227ac5438cff1c8d39b658f8adb15da29b45388a671cda2abc6538add1ce6270c4d589c91ca6347c66d8b671a4e073429b8d351936383c73789a91652110c0878af7198239745a88bd71cf22d02739ce6d14e2329c5398cf11ce62bd45fb8bf514b6326c73d8e6d155e29c46538a731ce62fdc6788af517ea296c64d8d350a6e07346938b6719b639c47368aaf14e2329c5398e7317ee33c457a8bf514b6326c69a8537039a349c5b38e4d19b539ee0878e1a9cf3263469d4e77937631f252dca71194e2b744738aaf163a0e445768e0f1cde110c0878a5b16a2269462f4a5b96522f5456d8a5714aa33040e68d2716ce398c71c80df1cb6323c2ce8a5a9ce739b47398adb0886043c66081cd1a4e2d9c731835f1c7139d62bd8e6a9ce729cc5388ca7179e33c2738c4431c7139be5768db703ba319a736ce6d15b6043c7378d411cc539be5b38d27039a1bfc6604e6d888638ca735cb2912de34ea734c42f1ae9399e3fb88cd03e5296e22e8a5a9ccb33c472fce5f17ed397650981dd1a6a392472e4e639426) (ReplayFast.packedGroup 6 0x2b747378daf12de38e45578b1d072228b45398a5714a23a747468c8f104e32ac07d8c0d0cda33b421d8ab11d4b2ea461b4e919d22116a738ca5514a239c451f4ea3901638e272acd4114e239bc71c8ca715ba19cc72a8e490a6e0734693880b1d393a865388d41194e2b747378daf1c7219cc5578b1d07222bb475083871c713a866478d27039a14dc7248d351332326c0d6872b1b6e39ac6334e9f92f625e45768ce318ce38d47224e9d94e2329c56e8daf12de2abc58e8391145a295c5288e8d14ee323a74dc2890442397a672cce518cd375e5d48dd69d3338e46a08aaf163a0e4456d8cc1039a349c1c38c8e94ef349453b8caa9cdb39b4217845b1aea2b645d4843b16e939b66088bad19e53a465228e729cab39140ab89989b5f25bc6d749999c8a2664675ce471c8939be71c8e531a8229cc5388ca715da39bc7078c9b19d62c5c72a8e1a99d70b3c5028d4114e22bb47078c9b155e28b45398a5514a2291c72a8e1b1ce6092c6148b75091a371c0058bf30b7a347272aca711a82329c7298a73179e33c273dcc071b8d3a566578b5e9cdf38e45388d41194e29cc7298e6f1d2a38e47378a711a82329c5398e5319e239ec4908aed1caa383c6d88ceb179e3a4470d4ceb9c8a35047298a71194e2b743d189dd14e633c451689bb179e269c0ab8e1b175a1b046754e559c7239ec4908aed1b662f9c516880b0e562eb45298a5115be0fac4fd8cad03ea395274ace95162e39b470d4e959a822abc7298a71194e29cc6788a2d14aa29444058bcf1c362914739824b08b628fc2078bf716ea1884659843b08922b6258bce9119e125562078b749ce735340a78dc69cdb29c46a08ca71ca629cc5e78cf099cb0af46594e8f948a3182748c3b50906397a675cca917262924630800b19ae25d45ee87c718fa32cc4f08cea9ca3390c2918d24999f15a4675c62119d539565e98a2515b13a164d28e8498db10cc71d4e6f9936383c5764e719ce23492726cb9318c128b65168e4d193634d429b81cd1a4e2d9c5098cda9c9b28b47268adb1cde110c6368b510dfe3952516ce4d1a82394c5388a73194e33c42218e39143f12741af8cea9cbb284c69f49d1893a0d7c72b4bf99b6e319a69fccdb1a7d26160b18ba1196539365768e4d130a25e44bd8a1319b62d9c69381cd0a6e392469a8e45193636dc5fc89d11cba26147268a1319b62d9c69381cd0a6e39247228d351436287c58f8a6d14ce14243fa8e63145a26ac68f861515ed2fe671a8c66945b29c45168bcd12ce294c52a8d5d1c6622bc69f8bf90d4608dc61089fb1d023a0c5eb8b25165e34ea516cadd194e18547194d5d91ce2f34607899916ce349c4bd8979156629cc5388ca719e23a146598b9d175a34c40f981e119c2290c3e38d5c93a326147268a1319b62d9c69381cd0a6e34d464d8db71c9239144bd897915da274473185091c6a319a4c2ce4d15da383c64d8a1319b62d9c69381cd0a6e34d272ece4d15da39744bc897b1426336c5b38d27039a14dc7248d351c8a326c6db89850a1238d463349859cba39345098cdb16ce349c0e685371a6a326c6db8e491c8a286c50f897b12f22bb45298a551cc627445e6883d01e234fc5fc823713f626144b78a710fea38cc6538add1d0636bc59249859c6a319a6d7cb2f0d8634ea72ece4d15da284c7078c9b19b62d9c69381cd0a6e34d2731cadb198207346938e6316cd3a2e73e8e871a6939367268e8b1cba36bc72289850e4e185471c49859b5e386c64d8db7130a25ec4bc8aed0fea38d463349858c2a38e26d7ce4916461c9c4068e38964f2ca472d4e5d9d1625ec4bc8e4d14e235046538add0ce639744b38b2714e235046538add10f6394c5398cf11b5e26144678a2d17ea0d7c57a49859a8229c46538add0ce638e43938b231c92269c7234b27981e26645438cff12ba07ca72ece8b12f625e47268d4114e2329c56e81fd1ca629cc6788daf1cf624844f889eb1c8a392429b8b23143a073439385091a4e38e46bb8b291cba3294593896b1a7602bc57a849d17e939765388ca715ba2ca45228aaf163a0e445398cf116862d646598e5d10f62614516835f19d5397669d8bd7057602bc6478bf7174a2a542a78dd71a9a3722602cdc9180a38b2745ce4d1cf624845768e8b1c7228747078db11936391470d85091b6627745228bad0d8232a45c98e5d199e2e4c3ae8975184a24cc7284ccf999e3572728cbe71b9135767288d5c99ef25d467b8cde999f29c46a08ca71ca629cc6674e5d972629c46a08ca71ca629cc72e8ccf8f8e1f146594e3593e227ac71a4e8b9c9a2bb43938e0f1c36326a726cd411ca63932742cb5318be2fd40108af498db284c0878c6c9b5f36bc7428e8b1936043c70d4e8b9d163a146d7897b12f22f545598e6f021e386c6678e6719c136be7428b1f15b629b45338daf1356394c58c8d1f19363a447478af69b5f36bc6728e97193533966728daf1d0a3a2c7368bcd17aa2b6c5768db719c6284c50c8a1f19b62d9c69381cd198214246338e731c66244c4aa8c7f00fe2c5a74bca131c9f336c69a8e8796ce3a1c29b4e73965225e461789f1160a259c5e68bd514e2329c56e8d3b17ae39cc0ab8e8099cb36bc7428adb1d23284c3938c6d99b631b46604e879a4e07326d7ce851d1625e47368bcd17aa39ec4908a7313e2)) (q (ReplayFast.packedGroup 6 0x39bc3398c290ce639bc5f38e831c663a2c64d8ce49853303c7508e9719353a0e7378e971cde284c7258e4512d23a445168aed14ae294464d8db71c1e3a646d78a45029e38dc6e3863f181a32ac0f18e9e9d2339bc58f8a6d14ce398c74889ab1a3e3a0c7378c291bae28147488b19193616f45238a711bfa329c56e826d15da383c3198e7d155e273c4e689c9138e270c7318b5b145a295452882cf185634745f7893b17ea308451f8bd709a63a4c71b898d13022d046688b5317aa38646f84e838dfe2bda6ebca711d2237f46538add0ce62c6464d8aed1c1e39bc5578e4b14da347c4d58e63163e299c7228dd71d0639bc7318aed1d222c6464d8e0f14e237f46538add0ce62abc7258dd7179a39144b38e7d185228b452a8a511d262f9c51f8c210cda023c68d8d329d07185457b4e919d2239bc37f8e629c330a2456d4e919cde284c7258e9114e62c7c7178d151852398c5168a7117ce38647228e8312ce2f344c18e191d062f347488e6f1426392c72289671d2e326c6db8cdb1852398c56e8e8914e633c456e8be71d2239bc6148e63145a29c452a8a511d3228fc2e886bb184219b4699843b16062fd454a8985186d3a267198d5d1d11260e6538e3319d203840da87771d3237c42248e70986b39bc5eb84d315a625be5978e369c332f9c7378a1314e62c7c7178d151cc628b45388a47140a38647378e6314e633c44b78e6f148e398c5398c35036a2fda4b7cbcf1c6538666538e3301c206d43bb82cf186a37c40a8844915b53a0e7378a131c963a445398b1f1c5e34547318dd70ce633a2748caed1c1e39bc74b8c9a992f1c643318c96985339bc7318b1f14da299c61489ab1a3e3a445388c291bfa329c56e86731632326c5768e0f1cde2abc7258e631d0639bc6148dfd1cfa2d9c69381cd0a6e2abc5388ca715ba2bb458c8c9b1c1e36bc71b897b12f236dc4e489c31cc638644b78bd7130629c46538add17ce03042de8a4703fa326c6db8b5b145a2bb452b8a511cda319c5a88b41166a07cc6528bd514ed25be4cb896f11ce28b45598c8515da29cc5388a5714a239ac69d8c6716662cec0f18bc11b9a316c5df8c4f0e96052c4188c0d19561eec58185bd19953a0e6eb8e45179a03c47418d3e9d231bfc57b4ccb88762642614cc291cde1bfc7314d1b821234fa741ca131cde36bc71b8a2d070e04245f38ad91a363a0a614ca73163e38bc68a8e6f1cc630a46744cb996a23732614ce6f1cc629cc5388c291cde393c65c4c299c66329c5e78cf09bf710cc6fd4e4f9426393a65cca130ce639bc5168aed1936383c672896f1b5e38dc74c8387157f0b3c5098a7314e2295c52a8a5119562afc3ef8d070876367c6148cb89a731b0c5978ad29c330b3c5028e6f145a2bb45398a7114aa294464d8e0f148e16f44b78e9918563474321893b182232645818c2108b6014c3928e19146201e2751c76117a52e7e5298a51173d30266048dc29cdb284c5398a7114ae29445b681e31cd9392e7258e489d432bb46db8e0f19c626626ebce45134633aa74cca5919b63a4a674c497036a1ddc6744e85836a1ddc51d4e8d94a629444058b9f8e562b7a4f6ccf1061a13744f64ba984562b8272fccf10b5a153c72f4e4795da338c7238c489cdf39bc5388d41194e394c5398a1f19e133965768db71c1e338c7234e318b3a38c2753c791179539565f98d2e9d3b2e846ef4e6f97ce39ba74dce9b19e139be7378e391a822abc58e839114e2329c56e8e5315da29cc74e8e55181e36bc7538ce514e235046538e5314e61974659862117ee2ea45cf4ce5991e349c0e685371a6a326c6db8a47186a2fdc73a862119c93a9e72a8c0f1a8229c47378ca715ba19cc7538a711a82329c56e8e6f1caa303c6d7896f1d3a38e44738aaf163a0e447298a7319e228b47468c8f0cba32cc7428e99148a39cc3108bf7152a375a72ace551c72291c6a08a711d3a329c7298a73186a2fdc31084491965395674e8e6f1c7239547508d4114e239bc71c8ca71ca629cc6788ea31a72326c6658a45179e386a665cd411c7239bc5388ea11d4634e464d8ca715ba239c5398e5319e228b452a8a51199635047298e3914e23a746538a730c4211246594ccb97ee103c54a8a3f04961aec7398c371c362e847428cb29cab349c0e685371a6a326c6db872b1d3d34e65388ca715ba19cc5578b1d0722294c52a8a511b6e338c722899912ce023c7468d39182f28fc084855b182d3a8674e8d4114e239bc71c8aaf163a0e445398e53194e33c456e8a2d15da29545288daf1d422f3c74c8a4d1caa32cc5cb865d057a3184647800b1a4e367c0e68c290a6e2fdc69a8e7519362fe272aca731ca629c46a08ca7199e33c274ece391a822abc5168a7314e23a7450282cf148e16f456d8c351a3a2fcc6b84adb948e16f421d8d1d15b2304422d4e9d9a8229c47378ca715ba19cc74e8d4114e239bc71c8ca715ba19cc5578b1d072229cc7298cf1145a2b6c72a8ccb1caa35045388e6f1c722abc58e839114e6394c6538cf115ba28b47518e711d1a103c4b38bf71c8a272c6718bf51b6e10ec5e78c9b15b23a4470d4ccb9a4e073429b8e491c8a26644b38bcd011e39c45eb84d31a762cbc6658bcf021233047488ad89d3b303c74e8ea79a4e073429b8e491c8f39144d381571c8d3a765388d41194e) (ReplayFast.packedGroup 6 0x2cd4583838318022a3c5458a6f1a2a270c4e489cd19de0f0457d89a916822d445aa8d6f160229146bd856113c60eca648c93b181a190c6c38af3192225da5ecccc313a633ba4f1cc99067530063198ca6992f2e4c62b4d3f93ca3a62613cb4910ae2b1a74cce991a4e2b4c5b34bc18c9e2f0261aca3918a931462b08dc2941b11bc60f8a0d17a53816702895118a12b4e5098cda9af715845604d7d972629145088a0f029e38145708b070016158466b8ac09d333a646be8d7a9813281422e85f91812354a560cb93158135f66878c43190a284c66d8b1f165225ec62989ef181e36d45ff8e0518d22c1c4b583c11afa2b3c5238a05175a2334580845d16e215846a98c710c8624ec0088c111ade3034612845b1122265c6188c6316f62dfc5c08b8d02ca008c5448c7517e22f3454d89b111ce11645f38d5f15a62f5c6bf8cb705762be413d8af29aff110c6998d25144a227c6c64c71821e31c255fc90f157d2b7e6058ade9afb27bc6988c6899df2b7424b8383194e33bc6588aa31552273c67d4d5f892e357a6bdcd0f1bed2b065608dea9333370c560c2b114bd385e1c38e1698e32e4c6384a2194d628845604a5784a234bc5f98b951853002c5704e3197de008452e4d3988ba2c2272ace5500152bde2fa8af699cb2834622496f81fa08cc6c64df79bee2bea733cc4d15f53a9e5ff8df71b692b465218afd9042158457e4e3590422bf2544ca8f151235b274cce991c6a2bec7378c849a9710ec1da8c169b2b241c51e4e359a1e310c6428baf18a627bc6988c691c0a36d45ff4bcd968e2f0257bc303187d305e56c82b519d93a666878c231d32310c6428c171a1e310c6428a050b7a291c5098cdb163e2ebc62989ef03ba2bdc0ee8d0f1886321450285bd148e0b3c68e893b00222c445fe872b18dd2bde6da8bff1c0a31a45838b2d12d611bc3448d811b9634bc58086431276068c6108d13182a307c6b78af7164a11743fd85d9179a38d44738d951a96085415d8ad09a972b745028a470b7a34bc6a586429c6b2d3c6078995165a37344bf82151c6a2c7a74ccafb1cde321260bcdb51a5538d65ea8d4b12b62c3656e826d0c66321c6a78b0d16c6342c5508cb2979b2a345448aa31b9e141a6a5cd4b194e2f346c6890f1b592f366a582a51b592afe1528d8c95ef291c0ee85bd0d1234bc3218ae508de303c5df836518ea2e3c1818d9f1bd93a064e189c9168125560b18bf495b716f45028a47059e3474608845b15b625546924afb9b6a2bea675c64f1b99372e3448a4717322fea52cca4716862d3c6188ce09c0b38146284d8183ba1a246378b211a5d308e6878baf159e2ffc6218c851b692b3e7028ace9cdf343c6214e3f963e29b45338e3e9c8f1684722497d8c7e28b45db8be714693a464df8ddc945b29cc5368a7113d628b4748897d1bfa2abc7238a4d1cde053c2de8a05184611747234c23984634745188a950c86068c5f98ab11b02326460a8a591b96371a735c2bb1a7539be576897d1632326c7078e471bfa29c46538add1b6e2abc5368d1f135639bc5168b1f14ce36bc71b8e6b145a391c7488ceb140a3a02735cc67165239ac72d8bd715ee0e1c55f4ceb88ba391e4be8dfd14e2329c56e86731632326c6db8a6d1a3e26ac7378ea1163e2bb45298a5514a2299c72289a71c1e391c4b38ceb179a38d40478af71cba3a6460b4c1397ae377a4bece6f1c9e25f42de8c131d2229345168ea7175a33ca603c5bd149a2e4c2fc8c1d180e33ca6fdcb1f14da299c6fd4ea799362bb47078ea71b6e319c4bd897912fa3a4455981a3182a30745c98e6719c13a9e6098e9112fa293451685bd183e002c5f98bad19e53a0652685bd183e301c68e4dcb97262e2c55d8dcb0a99367e5bb8c3e997f2e5460f8a0d197d392e3a98974982711744be4dff937e37fa52cc00b140a303c7488a4d145a29cc5388a5514a2327c57084191ae2347452c8c12985b293451a82e518592ea65c58ba892fb39bc750897d1c9618547224e3592ce284c7378a73179a20f44578e5d14e238d4005832f1b3e35847408ea717ae2c0c4b78d3a9c6b25ec4bc8e911cde3a845768c1f1c6a319a750cce31b6e3a5c64d4e4b92fa392c51d860c9c97392c6078ea11cde3a5c64d496f8b3a25ba725ce6f1426392c722897d14e62c7c7178d151d222bb44b48ce50ce6241424b8aa5193636dc70788cf1a722b4c71b8b331652319c718842f1a9a307a672ce6f1c9e326c6724e31961638c452e891717dd28ee24e835f14753a0e6e38a3f876a120c661497d9d2239bc5168aed14e629c452a8a5117ce284c7258e4512fa2f340ab8a45029e371c005863f1b3e35846068a3f17ae3a0c7198ca71d162b7464d8db71c1e259c69d8b2f165238dc633859d16162fdc3108cb292fb39bc5098e4b1c8a25f45f38a73163e38bc68a8e91145a2bb45388a5514a230a456e8aa5194e326c7198e0f12f6259c52b8c0f133229140a7860d120a371c6bd8d7d1afe30d40058c271b3e28fc3b48d3f0e32198c64b8c0113c60aac5ec4e83979a284c7378a7314e2103c66c8ea7011e34fa753ca5314aa156c7534a579cde284c7258e4515da2a9464d8e0f12ce36dc5168a5714a23a0c4828c351a7238dc74f8cab01f630343368d2519da209c21d8ea519853a0e5528c9b19c93a7e0f18e9e9853))) (q (q (ReplayFast.packedGroup 6 0x284c4d58aeb1c3a347c5348e651b7d29ee5098dbe95b7284c56d4e37942638da669ca1319a5324e5098c929aef29ec6bb49dd93ba32a2558ca13156135c65098d7096eb284c5ba4d8f9426363a66cca1319b136c653d8db099cf284c5754db394f636ca68acd1519cd336e5098cda963b284c58e498395da25e46f24d1b95da25ec6f24bf9842a37924c0c98117f138664e689cf1be126065168aed00e237924c6ca2d15da22446f24e9392e225cc5a04e4f9566393c6704dff926e37fa615c5951b7538ae5d58e2a9baf08ac6e44ea596c20a9c1a48ddc98b326546134aaf955e3332634cd2d18d132de3468e6a9aff05cc6304d7d86922cc42238b691a9d28862a087071942302c6a94c11973225d2578c5f912e92c26517854c93e734744f98b0894f32d7c53c8ccc947b1a242bc8abc9c0326e45b08e00995726541538c269a0f2e5c3008c609c4329147104d979b2e341c51c8caa959f328c5674d4797fe2b4c6428db49c9339247224dbf95d6329c2a549519b5629ac68f4e2f93de314c5838e051a1e3a9a646c9ab1c7e39bc5864b1f963e35445868a671919339e1c18ce714d22c7c7178b0d1b5a3542673cb1f1c5e2c346738d5094f724844ee8a7a929f253c4a5890712a236fa518c9ef18a63a12557cdbb097937ce6d380b49aaf0a946ab4def92f637bc6f24ad39886331c6604ac59876205c6504e6f98ee36ac74cca611a3d305e21d8c1697072e0c6224d5b969231d2555cd2303822b1a50bca0508860b3c68e4a1b88ba281469c8a1b1aa5321e6438a16961b2c345558cdb1ab52ebe502845d1aa92f065a38bc09ab72c346ad8b671a4e27bc6298baf16ce349c62989ef161a2a9c54f8aa9129234fc6878e05160e3a641e080531cde2b3c5028a47175a2b145d68a47140a2c345538aa9119a2b4c6484ac595f211bc0ee8d811a5e190c49d8c991b0a26446108d1308762304562845d0ff62afc5e480791b9e37cc5188aae975f31a47028d0f120e2ebc6a3897915e228f2557c5950e4939be5b38d271a622bec7378c849d33279474c4c9198862c0257ccaf91a552b4e2b08cfa961b2c346938ad316cd2c365078a11161a31a47028d0f1d4d33965c38c44961b284c5868d2719b62d9a6b1c14f1ac62e546724c71974e36ea586cb0d1a7e343c6388a47140a32446218c851b6a2cb45088a0f1c0a2c1c2118b1f1d3225b4557854108ba354c32180110346304464c8c2508b628845088a0f1c0a2c1c2118a470a82281422e8d530346305462189491afa307c58088cd1a5528866b78a210846291c2a08a0508ba354c0088b110c862c7c6bf846f03ba270455f86ff196d35fe4668d2a94432c042b08df518c632c46bc8165004629d44d88be7144235fc5eb8c5894432cb465b8e5b14413a7e5df8dcc970b07745be8b851bd931c64f28e98986303044e08b211579379e0a7810f1bcd32466878afb188632126fac1dd1b952c365868d3118452c366878afb1886321257ccc4d1b69278e4df8d22979b265c5e64d9d9492367267dc45d19f52d4e7308b5318be278a742ce0518d131667428c589bcf291c10885611726379a6b6ce05160d33ee6a98af5802230446128c6302ca2bd2545ca8f151601e2658ca8f15160eca510caa1144232c418684dd19f536765c98d9c98031c1c6a94abd8e0e33ca5ecca4d0e0e39545d449c182721cac5e94af58046346267accd719ea315c0118da29b3b2b84005893319ae33d462b80231b39359e5218dc29ceb25dc5798553147134fe6878ea69afb043c6be4aaf955e336c5b38d2718a627bc74c8d3f1cea343c5d78c43190a36d45ff8e0518d22c1c59a896d19de11bc57d89a9165a359c5678a050d12108c0ee8af513ca3a6257aca471b96014c6978b0114ae190c6b78c99132226745a78ac51d0201e457a89891382348a6b3caaf19b62d9c6938c8515f627bc6b38c689abf2e3c6af4e759a7e2abc66d8b671a4e314c4f78d0f175e310c6428db517fe38146348b071cea2bec6b38acf140a07745ec8aaf19b62d9c6938d0f1886291c0ee8689140a0f0469781a3182a307c6b78d8117aa24ec6428afb165a26a459a8cef1d322af4740899d180235b45c28b8316da2a2457c86c3001a17645868ca69adb2f5449d81dd0d12281459689a912da2cd4677826d1bda2dec5be8b81173a2a246b68bd5112a0a146538b0d164935b669189891ada17f46fa8a951922398457c8b630d8600346a74bd99b962c026b3caaf19b62d9c6938d3098030e0c6008a6f1a292af66878b49169e31d46b785571ac539d64f28e9893c7008472b4d5f8bea3112677ccef139a357a69fcaaf19b62d9c6938c5313de3a6469f89e31552343c5d78c43190a36d45ff8d2b1c0a31a45838b351656329c56e83c115f626a43948acf148e28142a0845d1aa6190c00881a317e632646128c151cea291c02983c1176e22446b78beb157a2aec5ec8d669ceb39d457a89c3139223345a08b01168630c25ecc9f91135278e69f8aaf19b62d9c6938c5313de3a646878baf188632146da8bff1a5638146348b0713c60f0457d8bd90e522b3c5238a050a8211746a9893b0022068c61288cd16022dc42b08c711862318c6b78b7b02ca008c6bc8a8914ea39d455089b1179e2fba4f1caaf19b62d9c69389ef18a6343c6218c851b6a2ffc7028c691656) (ReplayFast.packedGroup 6 0x393c7198a7314e2391c7438cdf065e35347318c07162a290c1da8bda980f2c0c2418bda98172b6c7278e331a82302c64d8c069b332c545218a2d176e2e4c0a78ae098172b6c6a08cda980f2c542fc8b9f180e26347314b9f962a290c0608b9f18163662727cb1515b635047278d9b1cc629244f88d1718222b6c536897d137236b458f497d95b635047278d9b1cc627c468b897d183e002c6b08c0f14e634545b18c9b154a1e8c5168ea11c8a0be44d38a5314aa31f45ef86631cba156c2498bca92fb2c5456d8d411c9e366c7318a4913e2345c6088adb1a82393c6cd8e6313e2345c5b18b15149225f46068a731a2a326c5528a6d14b62c2c71b8dff1b5a2c7a608c8f51821393e56d8d411c9e326c4c08bf91cc6287c58a4e4f95b6350466d4c11962a2f746088cd70016307a56dcadb1c9e333c1f58bad1d19333e5d68c6b162a2b6c5cc8a4314e629c46538cf112ea333c3e38cb2943f290c3a98a5695b7393c5398a71194e33c456d8cb31d36287c5398a71194e393c56d8cb31d362c545cd8e391c8e326c6788bcf1c36388463f800a943f2fd44e58bf7152a103c5d08c7f1ba92b6e5398a71194e333c6784e3994e629c46538cf11c72393c5388a73145a2edc6538e9b08922b6a71ccccf196531fe405844918fd393e7278e3914e629c46538a1f19e1393e5398a71194e33c47278a2d176e2c545218b931d16326c0a78ae100162fcc5d68e7d1c46391a727cbcf1cc5388e5028e2294af053c50285bd14ad301e58a8a2d176e0304603498193022bb273ecb151726290c5168bb7029e2b840058cd714e629c46538cf111ea30443e38ccf19653a1e66f8e47183e398a4f1c8f518212cde59b89e299b734d466d8e86962b2c5473e8d411d42391472781e105722bac74b8c9a9cfb2c545768e7d156638e45388e5314e6329c50f8cf09cfb3a847278e7d1d2e39145b38c9b1a4e383c69881e115d527c651689f1185e27ac5614ab397ce2c545598e7314a233bc71f8b1d072229b45338dfd1a6a14dc0e68d271ca20e1c6478dff1a3e320a739cce113ba337c7398e1a9ca328b45db8a7314e2202c7288e43081e148c60b8d709bfb2c5464d8db719c637f47224a5194a22c545598c3b1a4e073429b8e491a6a326c67082b915d530ee5b38cdb14a22c545598c3b1bf62d9c66d8b15184e2e545b38cdb14a22c545768c6d13ba36dc7078aeb19c62bbc7224c279646337c63689dc9bf7392469a8c9b19c20ae45754c3b962a391c63689dc958701c44128ac29b3728b44f88c2f13d611e410a8ac294a32f745388ca7162a28b45db8ab314e6294c5288d9b19c227747278b191a6a2d8c66f8e471c722c8c5ca8b170e562eb461d83eb195a35345e98a231b8939ce58a89dd16c6393c71c8e47145a2edc5228e7317b5366e58a89f1185e27ac0f08d2d18da3a82561cdb11a59391e5168aed1b6e383c6718e4718cd337e5168aed1b6e383c67183af1c8938fe5768b15145a2edc5598a7314e238fc58a8cde9c7f33844ee8e4f163236dc7078b631a82338c71c8ca71c8a16841d78c671c36291458b8e7317b7116c5ca8a2d176e29cc538880b0e562f6c71f4dfd83c20ae45754cdf94e6337c6fe8d411a2a3a847228ac319be35047508e4514e637f468a8c0f132a28b45db8a6d16c611e44128c9b1c36345c5528a45029e307c5ca812512660cbc6258b111b3637ec6138b130e9626fc2ec872111fa358c5bb8c3f1a1213644c88dd0958738cc6fd8a2d15da2b0c4058a2d176e2bb45228d1b024a2a9464d8db71c1e1684633872b172a307c5ed8c151986201c6a54d1b981e26545598c8515da3a5c64d8db71a36260c66d8c1b16ce319c6938b95183e073449985371622258a561ce63075e383c74b8c9a93232b0c4c84cdf99be14dc0e68d2716ce336c4b28e390a6e07346938b6719b6394c5388ca714e6287c6784b63945a2bb46db8e0f19c62d8a4dfc74b137d345e5168aed1b6635dc5b1c68d1c89259629b81cd1a4e2d9c66d8e5319de0cf45388ca7181e26544c38b1d072229cc5368a6718da25945ea83870892323c6598b5716c6345c68f89df19062b344de8b5d1d25259629b81cd1a4e2d9c66d880b1ca629c46538a2d176e29cc4b28b23148a2c5c7388e73081e116c71fcc1716e9337e5168aed1c9234d464d8db71c1e1a342d083af18ce337c5768d35193636dc5168e0f0b42319c3468cef024a303c4ca8bb7156632140a78b95183e002c4998c9d18962c4471f8cef024a2acc6428a5314a2202c395896317ba2b5a71fce391c7e39f45928a71194e29cc5ee8be10bb202646594b25984e316c3a589bf19de0cf45388ca7145a2edc5398bd50e4217645928c4519662ddc5ab8b631a122f8c68b4cdf9cc638e46368cef024a303c4ca8ab3190a309c62d8b8f19be0fac656896299bf2eb474649bf975a2f4a5f0ca5314a22eb461d4963932a309c62d874b175a35a258ac45d162926365768db7131a319a4b2cd411ca629cc5388ca7179e33c2636ca6d14ce31b2749ce9312ca258c6914e939a8233bc4c38e93024a2c3c5368a6703e6256c6ee8d1f19052c565f08b149d4b26fc7524b15948e2c526ccca2d176e16f46794b15975a28b45db8a5314da29445338a051a722c5400889fb1b32337c2278ae897f328b45fc8aec95d7346c4c181f29427)) (q (ReplayFast.packedGroup 6 0x3102501ca73072232ec66385371a6a326c4bc8a0297932b745e48b39051208846614c359832303461a4a3f9bbe192a50bca73072232ec6a38d989a3b335c6f54e3393ca35824a8ca73072232ec5cb8b9b15a62c024f8cca715ba27c2586c95116192bd65b18af499f72d8c67d4def96c637ba717cb631c5d39be7378b0c9a8f2d8c6a34ad396c62b4a69fcb631a7d36765b18d9c99eb2d8c67a4c2396c6308a714cb631c5138965b18e2498ef31dc5864dab9b562c32663cb63198d34665b18d1893172d8c4c54bf196c62fc26d1cb631b4529d65b18a7496372d8c58d4c8399062c325b5cb6316d535965b18d649a1f2d8c6874d6f96c635ba680cb631a0125de5b68e2b00ca1f7c4bb4cdb98ce2b226b0cd6119b6241c4668b631c66336c68e8d6113d229cc1c88cbb198e14dc69a8c9b1b6e319c5644e33961a38cc5228ca715ba38ec50b8dab0e4e28fc0a78dc712662c444e08cda954b053c3938dc69a3b2c346538add1c76285c6d58e3302e6336c3838a3f148a28141678d1d034630540a78dc69d07310c6428d0c942f285c56e8bc91d062a946958db5190a2f6451d880897b32d8c6b08e3314e60e4465d897d140a043c66d8c0f198e14dc62c8c5b175a2f62552cd6119b623344834e839c66336c50b868914ad285e50b8e33183e0cbc66d846f07822b746538bad157e354250bcb631ac2336c4f48a73072232ec66385371a6a326c6db8a171ac2336c4668906942f319c5644d6196c638cc66d890714e60e4465d8cc70a6e34d46b08b95172633846da8bff1a56285c3948ace947f2b745e48a3f1671285e5868add179238cc0a78cdb078229146538e3b1672043c50b8add17922ce47198d61172e296a50bcdab142e068c60a8e829ac32d8c6b0800b19ae2fcc7198a4519b6241c53983911976331c29b8d35175a31446708db51a1a2ffc5778acf021e388a6b0ce33029e29145f38dc893e315b46a84e3396c629cc1c88cbb198e38cc5698cc11a8e27c26f6cb8f1bd937d65028df493e327c457c8add19b6241c6538d5114d6243c6b08b6319b6241c6538a4308ea2bd450d8729159d35864668b00963f11d46314e158a82286a4f8ccdb08de04e456e83c113d2329c6a88abf0c860cec4f88a1b15922c02638ca950b2a31c26f6c30305f611bc5238a0503ba1a246f68e2295ef291c5028d809abf0bec6af8b7715ed37b66f6864316ee38524e0c46f138128065b98a0094172b745e48b390b5a153c6614c2b95262e8c6154a07994e2b744278d50940318fc5008a0714162e2268bcb631c5218fc60f4cdb96c629cc1c88cbb198e14dc69a8cdb131a345c714864a99b72d8c53983911976331c29b8d351936289c6088bad14da336a4bec4331ca529b65b18e291276286a608cb6314e60e4465d8cc70a6e34d464d8db719c636b415c81e11b29286e5238a1a9a2f366c5218d17107e2eb46314d1795ba329c6a849f19b36290c6538add18c620fc6a84d9b994e2b74603c1651aa138ce56e8bc919d22ce266dcb6314e60e4465d8cc70a6e34d464d8db719c6283c727ca111a5b34b45834d9396c628445078d9294e7329c5394c65854e29924a6cb631422283c4a68ae5153a2a6417d830306e63192605cb2d042a396a713ce271619394e5868adb15ba394c71d8c8299932d8c4d58d351d3233226a0cdb115fe31243fb88cd19463652538c7f7119a3652539cadd14f52f6e6da8bff1a561ca45674e878e4e1d8c6e34ad98af21cac17280c115b139ee6db8c671d09289e4bc8e629993332429b4ad9949a337c56c8a27145239ec6794cdf8a4619b45f98abc9a2b18cc5e48d14957b2d8c71485410846355451b8abc9bf337e45864e3d9c7a2c32723cd1f19cd2e7e56e8cc3167126366708db51422283c5ff8d6c9cc737946ccca11141e35b2537cce115f5272e4e789cb154629bc5fb4c3d9bca3a126edcddb18792bb65ff8ace945b2e745cd8b199a5633846da4e53994e2b745308d509b5b2d8c56e8ca714f60e4465d8def19453a165088a0f1d09329e56e8bc916722a8c5548cc2940737944a74bc9961a26ac713cadb1c76389c6a84b3996723452694ca9f154234a468a4b3994de29ac6a84cb780e2396a600c541180139d63ef82751ce928ce5348a6b192626ac6598a7a992729846494ac9959e381415c81e11591369648782a51b4937b60ee86891bd930c62bc868918612fee1088a4717f52e163448a331709259e4b38cb69783265c5e04e4b9732292c7254d9599fa36524b9c97316712a365468a03179135466a88ca71b5938ee653854a9443291c5104e23948e388a52bca4514ad30265258c08941b14245064af7971e2bda6c0c4231b0134e65028d38997f142465f4c2d84a230b265bcb2f196d35fe5268d7e9cd72cbc7354d7b948635ea70fca431c3d39365248e4c958329245604ba9948a2ea26f5ca491bd5380e6518e029b3f367c6904e9999ce3a646494a65961a29945358e3a95b72c345318a691c7535466a88b0d96c62c3258ac933195e3332716ca43171a38b25b1cbad16c62c545218adb1ca62c6464d8a2d176e2bb47118e0f034630546cc8e63042a26345cf8c8c96c72c545218adb1ca62c6464d8b631c8e337c7438c8d1cc60cbc6a68bdb14e629c424183b516052b6e56d8d411816393c66d8c9a9c9f2b6c6a08b151486) (ReplayFast.packedGroup 6 0x9b456d89c7138632f461f880f07362ae414c870b16ee33646398e3d156e2ad461a8dbb1b72323a6afcdc106762b943258a5f13c6241c59a896116aa0dcc71b815b1cba2fe47028d27136226ac74c83911ca609b456d89c71386357c4f18a5f120e2cd44b082fb16a9357e6af8bd5197a07ec38580f31c7a33645488ddf19a236ea6e0ca5f1c6e278c4838b3512c22d540ad8e5d17f22eb46e04b5593563a641c88cbb198e14dc6648c9b1ca62d544d58e99072232ec6638e531b8a2b4c6608c8518ea34345a58b0a96ab2be46958e13198236d44d48c851d022d1c62d49619c6e2fe452f8bcb1492258466b800b1847372450e8c609c6f297c483894b13c6332464d8db71c6e33846a08cc91c6e338464289e314be241c59a8c23179627a464d8db713563a641c88cbb198e14dc72989a91d022d545a48c6718b6155c6ad8afd17d62b2257ecbf91c0a349c4d889ab1d320e44729826d15b6271c4e1800b0c7e24cc1978afd1b4a32bc5ea8d4914a61c2c6c78e3d1522377c63c8cd197ae017c6684e3793c6297c4838b3518462f2c4d58e99072232ec66385371ca636d46868bff1a5626a47408b5516962c0462d8e371ab6297c483896b17f226c44d58e5315b6002c31f8933065e2bf46d28caf089235245298e6f0e16363c0388e3d1522304c69d4e378aae2fac3948ace984726ac74c83911976394c6118db51a1a34ac4d48dc51d022b4c5aa8b0097f3297c4838b351356394c5a18b9717363a0461189a91a1930163948ace9ab326c44d58adb051208846b84da594be26c468a89cf139a2e845d18bef1c7a2fd438581791b4933466688c8e92c32e5c72e8a4918ad297e6bf89e31302297c4b08b3513563a641c88cbb1992394c6ac8dc5180a26a47408b55131a2fe472e8bad1c6d2fe66a38d98980b258459a8dc51ab22e446ad8df717962bf46eb4a5f92c22cd44d58e99072232ec66385371992326c7298c8518b62d2c74089a91cc535fe6da8bff1b3126066648c9b1b6e378e6338d989baf29146eb4afd972224cc6a68caf15f937164d58e5316b62d447404df793563a641c88cbb198e33046fb4e3797222f2c5248e369ab325847028d2713563a641c88e5304da271c4e18bd50a1e323c4ad8d5892c3332464d8e6313c6332464d8e7b144e36dc67189ab1d320e4465d8cc70a6e394c2f481fd139227144bd8d95128e32144b08cc91936371464689e31cf62f2c5cb8cc91936289c6db8ce312f636544a38c8513563a641c88cbb198e14dc72985e9139227143fb8657131a378c4c08e5d1afe002c66b8a5f1772301462d8b4b17f125866118ad316a222446528bd517ce258472e8b9b1abe38b24b0cc5b065a35164b08d44980b08ac60249819992326c6db8ce318d137164f18cc9193639ec5138db719c626ac74c83911976331c29b8e530bd227244e28dc5130230f44bd8cb71b2a303c4a387f7190a26345cd8a7d1356394c4d4809716a23a041e98e7894fb2b4c53e8c5b1696248c5fcc32d1a8926066648c9b1cc637144f18cc9193639ec5138db719c626ac74c83911976331c29b8e5303fa25ec0388d95194a251c5a18b51169632145698a7d18b538de4ba8d5f99ae31ac6af4dc593c6332464d8e7b144e36dc67189ab1d320e4465d8cc70a6e394c0fe8bd5187a25ec0388d95194a1fdc4a38b4316a22d2c4c68c851cba290c5698c5b1796317460249e38bb2278a6afc64915f9278e5ce89ab1d320e4465d8cc70a6e332464d8e5313c6357c5ff8e0f1b6a26a46428ce11846261c5e585091d022d2462d874b0aae37144998b11175a2f4a6afc9e31abe308c57d8e851b322e7457b8aef159d308e66489ab1d320e4465d8c8519c2308c5694d5b8c4e15b471e4d5f9b3211bc2848c1f12662c445d68bd29847261c4d58e5316b62d3c7404a019592078415c8cfc985b11746164a7d948a2f2c527822b1b9224cc6a68c4b195e2bf453e8a791c7a2a4c5004a7d96f22e8c3378e3d14fa2b2a57ec9b113562b6c6668bed174203cc5ba49e39cba290c4f18cd70c9239745ce8afd0c9239744d889ab15b62e845d18d711c7a13ac5f38bec95fb2f9c6664db9908a2f0c6ac4977974a39745ce89b113562b6c70f8e3d152638ac03289771b7219242ce8cc31b1d2f7e275828917d9397642789191c7938164f78c531a1e3a9c7028b071cba35bc5188b351356394c5ad8e8116a22be45a38c750bea2d3c648815b10422f7c2ec8a4315fa0cec66b8ae50ec20bec6cf4e5d9cba2f2c6878ea714622cd45ef89ef18a638145838c43190a26ac7298d0d13523a0461185090d122934630800b1266335c6258b111c0e357c6ad8c9098472bbc6114b0b93523a025e5c9b11a2a273c4e685ad0a9e395a72ecd0f188632146da8d2b13de314c7538e05160e28c459a89ab1ca634344d48e8116aa32446f38d0f1d4e310c6428bdb14612f7e4d58e5316862e5c7408b5b1add31f668f8ce693b738cc44889db1a75295659580af00e225ac69d4a53972203cc6a449a79422283c5b54a6b94d6391a722ce4514d6391a722ce99135629ec6788cb30ad22fd25d3cba7081e377a4a3c9471b6a2ffc7424c69920e28445078c6895db36d42218aec9d4315b47234a3b9a6a38cc0928c8519c2316462d4bcd9c66239c5e64bd997da13ac6a84dc79a1e310a661cccd1572)))) (q (q (q (ReplayFast.packedGroup 6 0x2db67188ad295372d841538a6b0722349c5508aa7173e2a5c54d8dff1d4a3a446478e2517862db43fd8e68942b2a7454c85f514293a065538aa10eee3a02646caa7154215a43108c8c9d4f3a9c6cc49e394d60e4465d8cc70a6e34d44c64e03998e14dc69a8c9b1b6e338c4838a271c0529be53583911976351c74249fd93fa27fc6974e9595322a5c68386011d2a24ca51ec007195a19243fa89a713c311bc5e94e7795422a9c5cf87a3134a39dc4f08e81836a3232718caa1154e255673089551c6128c6237842317a61d845f982cf140a35524e7cc5b15a626061d78bcc9b1f34d464d8db7141e363c67088cd19b5363e6da8bff1a561ca45674aa580162a9264fcaa3155232365fa8bee98a70e4465d8ad29ca70c242b28d8c999333c4659816317e92ce6663853697ef2a7c5538bf69ae727144738b5b181e26ec4d28c5f1a4606d46f08d729a5327146944e319c622ce25a9cb53167127464e88b3893db27144f64e619cc22ce2674cce916713a6e4e28e9a94b7296c59c4e5f938a397a58bc9c5162d396672c8b389357274459c4bf7938a2fda685cd0b16712fbe5f78b389b5327146d449ad938a26b256ac9c515a933c64e28cf092e727144b94c8b938a322a70cc9c51ae537c66f88b3894bb297459c4cb3938a32ca593c071164d2cee2a28bcc9bab2e8454a840f1ba934562a78a451b91375e5c58dd6946728cc68f8ce6980b241c6da8bff180a34aa59cc9c50c662ce24d8cb0d1bf229a466c4b9f973e27164e289b11a2a2cec70c89ab1992326c729812518a6323464f8d8f1302273c5188bad18a632344e789c51302293464f89071d0228d4005893317e62c4451e846f17a61f3c6194a31944e26345ab89a101322c3c5188ad91d033a046298c8d193e363c4d88d15167638646648b59119a278c5374e8198a6323464f8d8f1362345459d8e191992326c6db8d2b15fe3a046da49cf938a26c468a89cf139a0ed472b498198a6323464f8d8f130226c468a8b3b1c32332464d8acf1a5a2ffc4838db519c22d5c4f18e0e993f1c9c4e24d8f936227145248b9318a632344d58adb1b1e327c0058d4519ea25d42fc8d2c993f27145248b93136234544e789cd1c9a327c72bc4831cad363e19d8cd7001627145248b93136226ac56d8e4d193e120c6c74d2d942226045078cc9193636dc6718d2c98a726c468a8b3b14b53a064f18b5719c126064c089c50a1226c468a8cc919363a045138c531462251c64289ab1d320e4465d8cc70a6e2cec70c89c9169a316c6b6895f131927264e28e81199226ac74c83911976331c29b8d6d131a326c5138c531462251c6428bad139237a462d495f938a260447a8de89adb332464d8e81144e314c0f08a3098a727144c08b951d0233245778c9b1cc527be4f78c531a7e35b24f1cb351356278c72949819d0226046648c9b1d02289c32b872914613a066648c9b1b6e26ac7298907166a25643948e81120e0ae44e289b11356332456d8b9515de2bec6708a4919ea002c2848be718c13a0657f89a915de2d0c74049c593563a641c88cbb138a351c742895913563a641c88cbb136234544e28ad3167638644af8b571602331c6608b4d18ea351c6fb8d9902b62d6457c89711c6a335c3b0833b15ca192c6068c19104211bc742896b168635bc6938e530782341417d8ded1b1a2edc3fa8d9f187e32f456788b91a7639bc0728b791506259c51c8bd71c7a323c0328af29bef27146fb4d4582ca008c71e495f93563a641c88cbb138a351c7428b351ca63a044d48df7138b26c468a8b3b01c238626adcc6b07d62b9a6ddc0651b7525c64b889b11a2a2cec0708e1892e326ac74c839119762b4c6a38971190a3a1459a89b11a2a2cec70c89ab1ca62d5c4f18d0c92e3290c58049e393522cb47404b3b967625644f14b3b93c62cec4b88a311ab626ac74c83911976331c29b8947190a316c4e4c9ab1ca617a44e489c512be3512518ccc9193636dc67189ab1d320e4465d8e029ab7278c4b88cc9193636dc67189ab1d320e4465d8d5b146239745834a319462356c6648c9b13c62cbc7314b0792b2380e6ca8def1c052c165828b06946328c452f8b9113c62ccc4d889ab15b62e945988ccd1986310413a87df1ae20a6451c8ab718a9356e4f18959120d28c65188a5f1722278c5998007195a356c5d68d209ab7278c6ad8a310bea2cbc6648c9b1cc539764f18b3b13563324729812517ba39744c689a1161d356e6ad89e3186a25644834c3593c62ccc52f8007195a28c45c884bd174a30d401b8d43176e2f2c3248e2b1c7a1c2c6c88cd7167626ac74c83911976332472988e717fa32144bb8ad30c2e26344ce8e9f197930d66068c19186a28e42348d749797001c6a68b911796375a518c9e31992326c5188e7b165230f2598cba514be2e446208e2b0e1638f2518c95913c5297e4f18a5f165e26ac52f89e31992326c74c83911462323c5988c3c9463278c6938d0f1d4e25645184b2f92e2332464d8db719c626ac74c839112f62cb45978d95191e251c6938dc71909297e4f18a5f12b2241a52fc11513c6332464d89811652398a4f1c9e314be241c59a896116aa0bec6af4dc1981633026afc9ab1abe370466b8d591cde0cec572864b14be278c4838b3512c22d541b98e3702b639745fc8e051a4e26c474c83911ca6) (ReplayFast.packedGroup 6 0x151c4f94d4782f2243c44d4a2d9b6a35fc5768bff13e62b3a600ca0518013a061e0814f11352c7e2b08b1e985329140a78c29152e34a45228e33194e125c6d0814f134e0f042b48a5d172e2e842a78a6b13e218fc4998d4d18e232bc68c8d49121e29fc44d4d9b9b36329c56e8cd71c3e3542535cb970a9e318254cca131d3138862d68e20952f2a5c54c8a6b072232ec66385371a6a326c6db8e81145a351c5278e31172e251c5678a2717fe319c6da8bfb19c22dc452487c71c12192c66b86491882143c54e494797ce251c6a38a4d1c622e5c54c8a9718c224cc6578d49089e2d7a4a3c10f1a8d38c671889471c06256c5508aa71cc22e7c7008a649c6338c45fd8d4714d60e4465d8cc70a6e34d46708b9313c63a9c383856118113a9e7188bfb14d60e4465d8cc70a6e34d467089e31a8e2e4c537c9a7001630724f1caa1154e398453583911976331c29b8d35193636dc6718a2d18d2256c5cf8e0114c938c67188e81145a29ac1c88cbb198e14dc69a8c9b1b6e319c5678d4713c6068c60a814f17ce2faa718ca2d1d0229ac1c88cbb198e14dc69a8c9b1b6e319c567810f1a8d278e5168e8114d60e4465d8cc70a6e34d464d8db718ce2b3c5d68e229a8f28b453583911976331c5538aa11a8e278c7184d479982351c5378ea7159e37cc3838c39191a39824f1c9e3145a3a0453583911976331c29b8d35193636dc5a98c67159e291c5028d2b1b6a39ec4ab8b35181e2eb454c89ff0e0e2ff45db8d2f0c8600446128caf1c0e26ac4a68b0d147611245ee8b6e97fb32146078a6b072232ec66385371a6a2f3462d8bfd14b2253419d4bfd981e265c5ad8aa1154e2e7c4738c5f1b9a2fd407c8bfd17dd2d4e4f18c0f132e2d6c5508aa7173e239c5a88b5317f63a0453583911976331c29b8d35112235e472c8ce096a72d4c65c8c5f13fe03e45fa890717de2cd44ab8bfd93b2348a4f1c9e3144e2eb453649e3920e2a8455389e317fa39824f1ca2d14d60e4465d8cc713fe241c4f18bad145a3a0453583911976331c29b8d35193636dc54c8a97120e359c4838be516321c1c61c4b199be6343c4838bad1d0229ac1c88cbb198e14dc69a8aa1154e2e7c6938b19119a338450d8d791a1a190c49d80111b5e37046c38c0d13f62e2258cca6b072232ec4838b1908ba349c66385371a6a1c1c502895912b62eb47408c9b15422a9c5cf826d1c2637045868a1b17a2190c49d8d87181a385c64786c3190e2da45324d67959e2ffc6338db5119a33842b087c71736359c66b8649188211245868dc11bc9278e6608d471be62b3c3838c3893ff3a0453583911976331c29b8d35193636dc4ff89e31bc62fee46687f71c0527fe5138bad141e292c5cd87c7187225d44ff8d650c9537ce7408af9119a32425c4cc8f1c2e2c3258cce8114d60e4465d8cc70a6e34d41f180ad16312dbe5f38bec944f29ac1c88cbb198e14dc69a8c9b144e28b46db8ce3141e28445824dc19d0229ac1c88cbb198e14dc69a8c9b15422a9c5cf8b271cf6370457c4a9d9d022a7454b8b6f17112b9e6f98ae69cb328b453583911976331c29b8d351936398c6f28acf140a3964586844317f62e6c7184e5995422a9c72c4a2d945a3a044e88a6b072232ec66385371a6a326c73d8db715de2bfa516ce8113a22be453583911976331c29b8d35193639ec5508aa7145a3a044e88d2b1b6a29ac1c88cbb198e14dc69a8c9b1cf62e4c15c8ce0945b330415c8a2d146239824e8c7290cae380e53583911976380a4d5caa1154e3962518cbe51c612ff65508aa7173e29941a48e009d032a845538e81191a3982740ce811b6a2ffc2ec8bfd14622a8455389aa94632c3450087f51d0236d45ff8d990d1228c25fecbfd0bb227445868b9d1d0236d45ff8a99152e36644108a3d0f8e31025fec5d913a22c345fe8b0113c604e46568e811b6a2ffc5358391197628343fa8ad3146239dc0ab8ace97fb2e747408db517fe29ac1c88cbb198e14dc6078bfd148634425fecb0113c62ff4567813915f611bc5068d69139e253441849d195422a9c4e84bfd95ee278a656caa1154e29943f18e610bb22a845538a650fc639845ce8bdd1d022a6454b8c41000e12f46568bfd1d0236d45ff8e8518de2bec5778ace9d032a9c5508e811cc22a6c53583911976331c29b8d3513c22d5c6708c8511ea2a845538e811cc2303c5cf8a651c0224bc73b8d0115a52a6e3f18a6496af2a845538e811cc227846078c851886343c5cf812513422d5c04c8b0f15362992740ca6b072232ec64285d9173a2a9c5508e8113562b4c5868a4510be3a524f0ca6b072232ec64289e111ea364c6888e311a022b4a4f0ca6b072232ec6428cc70a6e34d45538aa115322a5c6708bad13c22db463283031a2d31965b68a6b072232ec5698a9915422a9c4ca8bb9173e04945a78ac718ca39842ec8a97171e2f74620894d030d278651d8bdd18ca39845ce85d91882001c53583911976331c29b8c5b15422a9c5cf88e713c22b4c5e08a3d1619364e5358391197629247408ad29a2323d45cc8a99152e17643e38c411a2225d24f0ccad0a1227846c94a0194022b3a5b6ca6b072232ec5b68b8f15322a5c2ec8c5d171e19240038d91142a269a62ecbe716bd2db65b68b8f177a29ac1c88cbb198e14dc54e8a9918ba2b2c572832f183d)) (q (ReplayFast.packedGroup 6 0x241c57d8b2d12d62d446bc899713b6317c68a4a559346267c52a4bd3957e2f4c5f8889f1ca62dcc5498a409afb324c53d4a5595a62c0256fca470a82117456f898e960b334c6538c469a3b34744ee4a119422283c5824bf7893a399e1af8d1495bb335c3248c6b19262b745ba8bdf1c8d29ae669835f093a34546734b158a9e2c54535498186923a42709cd2b1b6a32144c08e12954b05947234d1d8ac2290c58b8d1d15492d6e5ad8cc11ccd33f623a8abe9acb3a046b24b6b920e015467e8b6a952f2a5c0108bf69bab391c6ea84eb153133260da87771a292a5e54b8cc89a5329546944b27964e34a2605cc0b1a512cde59b8d28994f329c6be4e919d2234a2752cea51a5137fe6ff8d289c0338046944af5952e2bd25e0ca07178139ae7358d289b3b2a5c6ce4cf5952e33d265cca07197127b654b89ec9d372a5c74d4e5f952e397a58bca97162d396e72d8d289b5f36bc6944b03952e2c0a6eecddd1a5134ee69d8d289a4f323c6934c5f940e317a6b8ca971ae12dd654b8b7499b32a5c66c4d19952e34624c5ca9713152fc654b8bf09b472a5c6d14a75952e29d2678ca9719e1348e6918d2899672a5c65949f393e632925e4cbc9158d2b8e4f88ae2961f2f245874d4f994e353a542c9f315092a1e52e8a86938b2a5c4e28b630ec932563b08649192a2e1c53c4a1d88663a626d9cb2b165a36ca59fc46f104234f24abcd291372303c4cd8b350866256c6ee8957136f2cf459f89b69bcf189c6154d3f952e15b43138a749a4f349c69f8a1d1bcd34fe5038d3f1bce2efc6b789ef1a1e2d1c6e68bad1a7e379c6b789ef1a1e28bc5148053140a291c3838d2f17e6148c5df8b471b963604648899d19d626c45f382cf057a34cc2078954936336ac4d889d30eee3452517cd79188632126e6c9a51b9926c64d8893a9bcf34fc6b789ef1a1e2d1c6f38a2f151e38bc6828c59192138be69f8d6f1c5e27bc6878b471bce2cd4607896d13123832682cbcd176e372c6bc8c43190938366948b5b134a3832547ca971a7e35bc71789ef1a1e2d1c6f38a8f145e1c1c5238c7506062eb46828af9119a33ec6484d0593de37b469f4b47968e341463a4de79a7e343c4f787071bce35cc6d589f9176235bc4a489f713de11bc6f38d731b5634fc5238c3113dd27de5e68d79188632125d8c2cf176131660da877718b127e669f8e2f13de343c6f389491ae636ac523890f0ac227e44fb8c91119a2be43fa8a2d0f82354c5e48dab145a2ef4321893b0022068c6c58b1117a60af41788dd3174e298c5518aa9190632ac7304ba7952e2f9c4c58a9715262e9c558843b1a0533965c08ce4945b2a5c3838a47140a354c3218011034632645888a8b13162dcc5498a4117072dec5c14bb1948e2ec410e8a051932190c6268a2c9ae735cc6b74d15952e327c68a4d73952e06d43bb8c9f1a2b345471d4c599792316421989ad191525266948d3f1c5e27bc3838d0f166a25246b78a4718ea0c0c6b98e2f1a1e35bc74189b29ae7303c10e896d140a32643218bad1a5e2edc6b949b3940e343c6218c851ade265c6e68c751a7e27bc6f68d78936f34a45e489b713662aaa56acbc91a522cd46458ad512e62d044ec8ac7135a07044db8d2293b326cc4d64e839a5203e44cb8b3516b63a0c4b58d23165a03ac4ec8ad512e62d044db8da89bcf1bfc6b74d0596a22d3c57c8c9103ba3412675ca0719d535be6f38d6e9b13362455f896f1901379e69f8e2f13de343c0878de7192234c40d18c15183e233457c4d31975a388a69fce2f1a7e2b3c6988d0f15f6310c6424e2f920e38ba650c0c10a823282718ca97196638c454b8cb313a62e7c7304e319a162a8c71d4c9395462aa454c4c7d9a5231f47008c929427284c74c4b9f955238ea743ca451d0d28ae44d8a2b0b5534566788bf717e92606621853717262e34660898118b5388654b800b1c42053c68a8d709ccf26a47334add974208846664d49974235226a9ca050e0e0b3c6a94ca784da34a2503c8e71a5127c62f48d289793049469449f383fa34a252ec6731a53125c6948a5d13e62f244f88a07194e2b742248b9f13e6125c6948a5d13e22e6c6cd8e30973f2e7c5ec84971a5229744f88a071736329c56e8cd71c3e35425ecc64917b127ce6538add1c7627cc6d549f195ba329c71d89f1131a33a424b8d2914ba29cc1c88cbb198e14dc69a8c9b1b6e338c5018dad1792285c4c6849717de233453983911976331c29b8d35193636dc74e84430fea33b274ecbad092e34a452e8bc9152a103c74e866d0c7e2e846ec8b1119d229cc1c88cbb198e14dc69a8c9b1b6e289457c8c67198228045268d0697df2fbc4eb8add13422d747198d61137625f44ad8c7b1c4d285e4838d95142e1fdc6088e7b15b231a24f8c9f31b5533b66338a00944b0af45e98a2519d926366748a73072232ec5808cc70a6e34d46708db5131a241c24b8d2914ba27c44a88ad31416291461484971a5229746538add1c4235346a884eb02f2243c6ab4c29973e30a474785090e5234aa718c4971a5229745e48dd4931f11746004e339ac225b459a89bb1c6636b46f0898e9a53125c2b486211a5127ce24b849d06be34a66948bee9c9b393450e8dc89d1f2a5453983911976331c29b8d351ac226346708db517fe2b3c502810f1d1e002c31f8bf31d3a) (ReplayFast.packedGroup 6 0x14da6bfcd7f19fe0e446498a7b13da334a67fcce31b6e326c69a85371976331a6bfcce31afe386c69a853719fe34d429b8cc719760e446698cf51a6a14dc6638cbb0722324c7238ce714f62c9c6bb850917fe2e5465d83911926391c53d8907175a0a947008a330bb23a8472f8ac5193a32525ffc9a717fe28cc48b849d1a2933d65228c931c8e338c6db8cf519c636dc4f9890f07820a9460f8907165a2d64038807b119a2a144ee8bad176638445604c1f9aee307c2378139182a34f24f9ca0f12f625e468b8d7716b22ca4038807b13e630c44ad8be899eb28cc5cb8e21134e33d4483895713b933fe74c83911976331a6bfcc9b1b6d295e5228b93107e26625ffcb950bb2397c5d68c949c030d247004b399672326a6adcd5b12e932166428db496732ce469a4db59b6a2ffc52b8acf1afe241c67f8afb0e5234ac5ca8aee94af33fc0878d7f0a82241c57d896b19fe053c6da8a571a561c1c5268c050722293c5028baf0c8624ec00881a317e6361c4fd8c1517d630745be8b7f17022e5c5448e31181a241c4b58b2b1c2e09ec73a8bd7156e34ec66c807113a938c66938a6b1c6201c47354e319c62067c7374a6b89060ed466c49d593aa29aa718cdab1c6238047374a6b9b5638c43108d1494af35fc3448a5719fd30166da8c051a5629ac67f8db5180a34ac5ca8d7f120e2ffc5678aef15f530166738c0519fe36d45ff8d7f120e2eb44ad8729159e28146188e31172e33fc5268d7f021e108c72a8c60980b35fc4838ce7192629ec67f8e5f1c62256c6184a6b9afe33fc3448a569863380474c4e67893a399a67fccff19760e446bf8e47054a30c44878a6b180a04e4395846f0fea0f044a98ea2980b30146bf4c319afe33fc65d83911c8e3a6467389071b6a15046188d2b15f6108c4d48349164e334c22180c11aaa00444fd899f054a241c2b68b051941267e7008e30935335fc4838afb12d626a42118db519fe32ec1c88e991926391c6188d2b0a8229ec6788ce7166a303c523890f133e2c8c6378af51afe241c67f8cbb0722339c6da8e47186234ac57d8d29093a345257accd3088635543218af519322afc5d983730396288c66a89571372266c5808d2318b6262407c81c10a9a2b8c0bc885917e931be0608cd31a52127468a4b0599760e445ea84490a1e2c12618cd7f19760e44673846f084615045238abf186220c46698c6f0bb21f147184e5b965a396a6aacd55146e33ca5b0cb61130133fe6da8cff1bea2f6c6954df59b6a2ffc6bf8907173237d45678aef15f52f6e6bf8cff16f6241c5da8bda96f71c1c604c561140a30245bd82110ac2290c4c78b7112762a2457a4cff99fe286c52a8d7914aa28146bf8423143633fc66389071b6a2eb44668d2b08ba11bc0ee8b851aaa190c49d801103462c446728b8317a61fec2ec8bd51afe241c6f68ea5146638c41c88dab194e349a6f6cafb1afe241c6f68cc1181639ba6f6c1dd1afe11bc2118a0508ba35540088b111706339449d8643170a291c6f68abf151231d45f88b49152616546de8bdd113e36345dc89a117912f4e6078a47157e2a245f88bd3152616546de4d7996022b4c5ea8d7f120e2bec596896b1b6a2eb46bc8d7f120e256c5808bd515f62cb466385371782302c66983910ff6349c3618d4f16d239ba5e0cd7f140a2e140ee846f120e256c5d68bd515f62cb46078a471bda388c62d893b00222f045e68b1119a636ac4bf8b8307222a2471d8c7d1a4e045454b4d799a5635e45a88d3b150a2ecc5c78db51a5635fc2118afb133e303c5938e150c862afc6fc4b8f99ce36ac1c888cf1a5239ac6938c0f0a1e265c20d8c5f1be12a5e54b8e3098fb353c5b48e6e94ab331c6da8bff159e29546da8bff159e2bec5c78c7c94ab303c52a8cc11402324250dccff1afe241c6638db514362c846958aed1b6a35fc50d8b211a5633fc4838afb165a25ac4668b0115a638546bc80111a7636bc5eb8d8504f6365c38a8ade9b0b2c9c6938cd307212bb66078aed133e1bfc6d54aed998223346484b218a82108c0ee8c6f16422eba50dccc71b6a2ffc5678a1b15f636d45ff8b8f159d286e63e8c0f14aa33045008c9098fb36d45ff8acf15f6331c29b89cf14022c025c7cd7f120e36d43948aef171e34aa67fcd7f120e2bec6da8bff19fe1cac57b8acf18fa2e3c5774c7d9b6a2ffc67f8c7d1afe1cac57b8acf181e2bec6638537139e28045804cff9b6a2ffc6958cff159e35fc2a08a1b101636d45ff8c7d1a5633fc5678a0515da303c6bf890715f62cb44b58cc716b62cd4321893b17e636146108523119a2c0456989971af232e469d80f917ae2f9c6918d3313260424546850699ff35fc394890698fb35fc4838cc71b6a31f46608c9119fe35fc6638c7d198232444058db517fe1fd44e0876102962fcc55e8a0099ff23346954c7d901636d45ff8c7d15f6202c6da8bff1afe241c67f84491afe241c57d8b2d12d6108c2a08a0508862ebc5e88cdf0c8624ec0088d87181a2c4470b8c6f1af234ec6d78bd71a4e34941c88e9b1af933fe5678aef0e522e746954c7d94aa2b3c5768a051afe108c4838afb165a25ac2a08baf17a2190c49d80111b0e30345888e17138235e469d8daf0dee349c1c88c7d146529566bf890715f62cb44b58a55075e33fc69d81ad150d267e6da8d2b1afe))) (q (q (ReplayFast.packedGroup 6 0x398a4c0ccc70a6e26045bd89811c4e38ec6f38db70e0e30225bdcd3519c22dec2b08a43120e38ec5698cb3154635445ee8b35132e2b4419d83c108de33f24cbc997181e25b45d68c63054a0cec64c8e0d078226246c68a23944608724cbce3b15a6331c29b8d351936241c4cb8e13159d379e4d78bdd1bce382c5ee89b51739382e1e08e0b19ae192419d8c990c9615845cd8a4319622fc45158a2319f928ae6588a2b1a8e29fc6a48cd8973b382c66b86490ec22e7466385371a6a326c65d8ad308ea382c32583c1184a004463583eb067626bc37f8c9f19e22fc455f82a51c260dcc50c8ac5159e316c4a58bd50a1e383c5948bcc9297241c4a58c671912388c5674c9f935e37e43bb81b50892202c64f8bc717e1379e66385371a6a3382713ce271c7626046f38aae9c4f32cc7134de797ba382c3258de719063324569498193021c1c66385371a6a30246704981998e14dc4c08e3b1cfe38ec66385371a6a2b4c6158ce0930334d44c08ce0973b20842378b9c9b6f331c29b8d3519c12cfe0da8df0930315844c08ad119f20f0459f8aa319660a946a8498194862a8c65989071302331c29b8d35193636dc4838e3b15a6265c5528ace9303303c6e18dff130235446938b4516ca05946858b1f152a167451f4e138ac2290c6db8907198e14dc3948e1315fe266464283c106760dcc67e4aa5954a2e347098b3b18b5265e4cb8cc70a6e34d464d8db71b66319c7078cf512d6276c6f84aaf998e14dc69a8ce09cff39fc56985611736290c4cc864b18d60fac66489af0eee06d437f8c9f1b562fc44058449178d39fe66385371a6a33825cecb9d0bb21f1c73f4ba395262e8c5ce85d90c4e2aba552cce315de29a457f4c2b8ac22e6c52187c71332192c6158cc9190538ee66385371a6a326c71d8aa51a2e36dc6a08d4e985b28146164aaf8b2a2aba6a0c97b1a8132ee65d8b38942330f45084c85990a32ec4e74a33990a342c51981b518a536d651d8db49bdf37bc6ed4ad399762b4c6424de19bde3782693cce71a4d331e65d8cc699c333846da4d959bde30f46ca4c5b98b63212534cc3d1bde1ca45344a99997636d466385371a6a3382534c6571b2938ee6da8cbb154a338c66385371a6a326c6708b931b3137e66fc8dab14d238ea6cccdef187a36dc6cc8d1714de319c54c8a1095472a8c5548e609a9f32ec66385371a9e34d464d4aa5954a397c62b4cf199e22aa44e58bf49cbf397c5f58e5f1b922e5c2198dc29cbf10cc72f4b97972e36826e4c9e517ce32ec5dd8907198e14dc6e48b951b1d37260a78a451b92002c31f832f120e255c65d8adb1b862ce46f38ac91b45397e6e18e5f1c4d2b261e0890713d22eb44668ac9157e11bc6334c579b6a32ec5228aa517ba331c29b83c1029e34d46708b930ac2315c19d8cd71932002c6b58ae11c4228646598cfd1aa12a965528be717d52a965528be717152fae0878beb00162fcc5d68e22971732ec6638537171634d464d4b8b971636dc66d8db5197636dc4838b8b1776331c29b8d15132a28ec6e18dd712660cbc6258cbc99b7336c6e18b971b41336e673890713d237fc4668bad1a4e32fc66d4da18782053c5228dc9001636845458933195e0cbc31f8de71b46243c2b68d471d022c0c53f8d48932b26544b68b35136e260265eccbb1b6a053c663853715b628ec1818373197a1c2c07989c51606189c5384b8b97ce32ec6da814f181e2eec4838cc70a6e255c51d83031bae2e2c1b9863f1266312c65e8dc315b61c2c6f389c49a2b2e546764dc39966389a552cbe7154a15845c98a45029e37240058cd7175a370a726c00b172629247264aa5997636d466385371a6a338261eccbb187937be6f78cbb9976339e1c88ce7154a28cc31085691a2933b66768d4097d7053c5f54aa5954a334c5fb8ce6954b36d45528ba11342338470d8a451b6a2a945d089a119c2386c5cb8be708923a8466680071a9a1c9c63049a1975a202c75089a10892391c74c8be712b628744ab8e91168a34dc71280b5193a369c6ea4e25958a0a9471449a19d322f9c5d684491d42202c4d08e2516d6001c6eacdd517d9268675089a1143a26e45878b3d168637746668bc315cd35066a08c49129d2a966648ce69743290c5d08aa51c8e20fc5d68c6297432e845528e6717362b725d0ca3319ce15a43108d149ccf339c7338cd295331ca432b8d94984738a431f8c2295bb112456e4ccd9c8e2fb466684eb17422a6273dc8911cc52c9e5938e5b1cf5310e6218c84987b30f46638536987b30f469a8c9a987b252c4bc8c3c99c7338c6d84def9bde328a5d5cbab1b752ca66428b29112225fc5698b69188d353e6db8c671b312da65b48d4e94e3153c5cb8a45029e3724638863e99db33b44bdcce312f625e45384ce399c633fc1c88cbb13d92ce659c8db699ff33fc6bf8ce3192629ec6db8c9b1c361c9c5568a130ec610ec743800b182a269c48383c1186633746bb89f5119a3472743caad1426324c53d8d7f19fe338c6db8c9b1c362c5c7434aad9afe33fc6718db71936386c5568a9f19263912556c727192629ec58b8b971d4211245568a131742291458a4aad972e2ab44998d4d195e33345ef8ba31a3133d65a8889118bd27b666385371a6a326c6db4cff99fe32ec1c88ce70eee06d468a4cff99c636dc64d8d35198e) (ReplayFast.packedGroup 5 0x335c4cc4ce1998e14dc69a8ce093cf2a646638c431982303c4f38a451726331c29b8d35193629a45308c830bf22dc452b8a05149e29143258c25151200445358d3918ee2edc1288b271cc5295e52b8d1e93cf331c62189e7198129862fc845d140a2984011859515e233dc6ad833b184a1dec6c1801118062f12534ce4f19c629a468b8d4e93cf29145c98c2293d339340058b93149227a44f389990c960cec2b0814f078232646b28ae11ad62aec50c8d7108ea36226cccd9913ca37aa6cccd9915312bc60118af098d7393c32b8d4e9b33338c6638c43198214dc69a8c9b1726366267bc595004611742fc8cf69ae3051403e8d7093332e4c4cc4deb9bd6331c29b8d3515a633846bdc5611726291423a8d7b0c960cec66b8c6b196a30846898c990016053c1e08cc51ad6367450c8cfd12de262c5468a930b2a008c5d58c711b9e2dd40ed8abb161137ae66385371a6a2b4c6708e4d0ac2335c5d68dea967f2f9c59f8981175a29b24c0cce31302393c15c81e11b292cfe4838b3f12da2604521899d169e331c71d8b5b135a26ec3838a47130e26bc59b89890a8211746008643154632644878a23157d2a8e4c58aa308662f224c3ccc71376241c59f8981148626744c38e3b16b636a25e4c45d148e30043218c99034626bc5028bc91bfe2ee46938cb10766143c69f8a75150228824ddc981120e2cfc4dd8433132926ee5218777036a322a4d6ccc71302290c4ce8e3b16b6241c59f896d135a26ec59b8de1036a1ddc70c49bb948626ec6e18cc91746320a4ddccbb19da26026d4c96d1b5226ec6f749ad9302290c59f89070eee06d464584331329322e4d68c8a967f290c59f8a0115ee331c4838cbb1302290c71d8b5b15fe241c466898095ff2bfc6078c5916592cfe3bb8b3e95ef176457b4a01998e14dc69a8c9b181e290c4c08e3b16b628047078c5b120e2ef45964c5b98b2316a596cb2d12d626746078b4f0eee06d456a4a439c762b4a4c0cbe7130126662b08a431331260671d8cc71302310c54c8cc11c5a2e6c6598aa3180e2a6466385371a6a326c6598a4b134a353c5cc87531c96335c6128cf90ec200444fe857914b637e24d2c9a516a239ec62f8b3e93fb27f45048b1a97371f1c5cd8e290c952e6e5cd8a4b0bf225d2716ccc71c76310c6608e2d0eee37c44e98a329c5b331c29b8e2d1a6a326a716c98119c62a647168c0f12d2331c71d8c431982284457789a29c9f338c5078e4e95df055c60749a39346338c5cd8e6315de0ebc6ca895d150d38b671d87c719c6331c29b8d351c5a326c642496999c625b44b48c689c5b38b4714864a990b331c29b8a11190a)) (q (ReplayFast.packedGroup 3 0x291c6638c4319822f9c6cc8537185a353c7208d40948f241c5698d99167e291c75286210ad2322a569cad31c9e2f9c59f8be5148a2eb41e08ced0a12283451a846f0e560cbc55f8d1f14b636aa676cd99197633b2523ca47131e068c60a8d99181e2cfc5dd8cc70a6e02646da8ad3021e2ea2727ce4f1b32338c0f082b91b2936666cc80e1167d36666cc89e515322b4c5f38c0f172629247268c2293cb2a6456989e518a235ec68b8b9314dd345e6288d7b1a2e338c7278d4f18d61ca46ca4e4d94922cfc4838e4d16c2335c5ee8c9698a32e4c5248c23172629247268cd7175a31426cccd9913ce36646708ad313d2) (ReplayFast.packedGroup 0 0x15a6038459f4ad395a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080049000000200020440040000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080049000000200020440040000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
  exact peel_all [9,34,58,66,90,102,106,113,129,156,159,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b45,b51,b53,b56,b64,b78,b79,b81,b87,b93,b100,b102]) rfl
