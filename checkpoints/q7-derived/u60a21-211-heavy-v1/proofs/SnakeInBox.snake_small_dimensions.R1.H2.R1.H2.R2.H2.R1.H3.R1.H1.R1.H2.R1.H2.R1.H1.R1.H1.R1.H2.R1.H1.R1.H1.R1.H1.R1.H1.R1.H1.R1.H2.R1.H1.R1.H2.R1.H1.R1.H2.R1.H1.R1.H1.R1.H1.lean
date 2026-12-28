import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 54712833)) (leaf 4538839)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 53975463)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 16084304263614980227)) (leaf 105015105904687)) (.fork (leaf 128106594902153) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 53332690001999)) (leaf 1143928535060736335292688089166)) (.fork (leaf 55528894341157) (leaf 56711925))) (.fork (.fork (.fork (leaf 54352341) (leaf 693292363247137775041065943048)) (leaf 53332690051153)) (.fork (leaf 140204713140347) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 95118293082253)) (leaf 132507192058031)) (.fork (leaf 623) (leaf 4456919))) (.fork (.fork (.fork (leaf 54696447) (leaf 1247920940039705221737177874552)) (leaf 4571537)) (.fork (leaf 138004481728715) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 970595771292620742025836265480)) (leaf 114912724066449)) (.fork (leaf 53332689936415) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4358455)) (leaf 55433817)) (.fork (leaf 68727329169461) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 648721082183211673325238550535)) (leaf 136905372803303)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4555257)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 15971647750865510403)) (leaf 52231030431771)) (.fork (leaf 4588027) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 443375084243)) (leaf 639)) (.fork (leaf 137997233119323) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4571523) (leaf 464584073995)) (leaf 463241732871)) (.fork (leaf 48933703852101) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 881482221023039860632889884708)) (leaf 134702322458677)) (.fork (leaf 113811198697607) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53332287234073)) (leaf 1143928535577245169356555534414)) (.fork (leaf 1030033819615609698666218127392) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 70926084087889)) (leaf 436126442177)) (.fork (leaf 44535523123217) (leaf 39192829977))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4407695)) (leaf 56351433)) (.fork (leaf 52232775721031) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 135805324288227)) (leaf 53331750395977)) (.fork (.fork (leaf 107211712913411) (leaf 56924943)) (leaf 4538755))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53331750395921)) (leaf 53332287299617)) (.fork (leaf 4432411) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 66526963769429)) (leaf 69827243532351)) (.fork (leaf 1134023806189555049689116655690) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 57629541)) (leaf 470758843163)) (.fork (leaf 593) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 762606125262424593148619816980)) (leaf 58384717)) (.fork (leaf 21441483431939) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4243781)) (leaf 70926889394241)) (.fork (leaf 16079734143533146123) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 107212249784323)) (leaf 51944013910)) (.fork (leaf 4407767) (leaf 55990941))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 119311441666201)) (leaf 822053845287149898848545570828)) (.fork (leaf 132507057627309) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 478275953455)) (leaf 827006209981051255601953816590)) (.fork (leaf 1252872095844639916863203786938) (leaf 5021748))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4571571)) (leaf 4456953)) (.fork (leaf 437334549187) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4522453)) (leaf 4456961)) (.fork (leaf 4522451) (leaf 4571545))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 130304812884013)) (leaf 4301323)) (.fork (leaf 473846227747) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 841863304062557166928214507588)) (leaf 70926620958785)) (.fork (leaf 4391295) (leaf 53746059))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 46173003905)) (leaf 139105067180253)) (.fork (leaf 48856629288) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1178586625400023222798062420060)) (leaf 140200686117039)) (.fork (leaf 127007083520135) (leaf 4243813))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 70926889590881)) (leaf 96218744414255)) (.fork (leaf 139103053652125) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 95118829920301)) (leaf 5014110)) (.fork (.fork (leaf 132503030849709) (leaf 585)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 140200686117047)) (leaf 85214231765019)) (.fork (leaf 132503030833297) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 35736342749209)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 4374825))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4456841)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4358501) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1030033819615609698665949691936)) (leaf 54876693)) (.fork (leaf 53330676293661) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4489723) (leaf 97318389293101)) (leaf 911196409186092209084383756336)) (.fork (leaf 58399683) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 97318390276241)) (leaf 4522491)) (.fork (leaf 57105189) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4506083) (leaf 1228113899115955198962762645616)) (leaf 435857973953)) (.fork (leaf 106114751783085) (leaf 70926621139033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 673482904471784551806394269704)) (leaf 4505993)) (.fork (leaf 4276601) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4571575)) (leaf 30238650343447)) (.fork (leaf 52212482138) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4489633)) (leaf 1138976170883411369896697167948)) (.fork (leaf 44) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 54843921)) (leaf 792339655980340863884071403552)) (.fork (leaf 871577492225609516479488393248) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4473337)) (leaf 35736342749201)) (.fork (leaf 100617059377319) (leaf 55777923))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 68726792429613)) (leaf 473980461859)) (.fork (leaf 88521223397517) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 114912724066501)) (leaf 4358529)) (.fork (leaf 4489725) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 4424097) (leaf 127005338427527)) (leaf 4506063)) (.fork (leaf 4309317) (leaf 140202699579599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4440541)) (leaf 4325759)) (.fork (.fork (leaf 130307497500845) (leaf 4407779)) (leaf 4489627))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53332287348821)) (leaf 53332689952847)) (.fork (leaf 464449839883) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136904835670185)) (leaf 4407783)) (.fork (leaf 99515801968661) (leaf 42414448713))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 18144022454287)) (leaf 4227357)) (.fork (leaf 105015105871919) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 140203773255855)) (leaf 70926889607285)) (.fork (leaf 461496689413) (leaf 4522493))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 53025075)) (leaf 136901614280857)) (.fork (leaf 4522463) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 14844950634499)) (leaf 866625127531766708720460546126)) (.fork (leaf 4325729) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 87421711769627)) (leaf 35737416605713)) (.fork (leaf 80814775779332) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 16084238292916330507)) (leaf 99509627953173)) (.fork (leaf 47834058006599) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4243787) (leaf 56875785)) (leaf 139105067163771)) (.fork (leaf 4506031) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 53286355050)) (leaf 45631544647683)) (.fork (leaf 134706081079523) (leaf 133))) (.fork (.fork (.fork (leaf 122) (leaf 70927023824991)) (leaf 4407803)) (.fork (leaf 69827243729007) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 50064736314)) (leaf 4260193)) (.fork (leaf 4522423) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 56367819) (leaf 140204310323383)) (leaf 135805190037671)) (.fork (leaf 4424105) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 469148033815)) (leaf 931005867666333555936184696888)) (.fork (leaf 1005271995260933923337441165334) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 106115288703129)) (leaf 15976151900248694787)) (.fork (leaf 822053845287203943693542785036) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 137997233135739)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 88521357598865) (leaf 1030033818471898054197563752480)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 461630923525)) (leaf 96214716899343)) (.fork (leaf 4588017) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 109411541508227)) (leaf 136905775440087)) (.fork (leaf 136905641205941) (leaf 47245819920))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 643)) (leaf 970605442699177659059233914888)) (.fork (leaf 47830836371463) (leaf 141300197744801))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 926053502751125314043747418166)) (leaf 464718308107)) (.fork (leaf 92918464454791) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 58384737)) (leaf 599)) (.fork (leaf 931005867408065628105368862776) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1138976170440675999679115264076)) (leaf 58384685)) (.fork (leaf 53330676293663) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4391269) (leaf 437468783299)) (leaf 1178595087991454503742496538716)) (.fork (leaf 1228113899115955198964373258352) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 138004750229731)) (leaf 457066963705)) (.fork (.fork (leaf 54663675) (leaf 58384767)) (leaf 172))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 457335431929)) (leaf 4571547)) (.fork (leaf 70927023825015) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 62127843434573)) (leaf 114912455172233)) (.fork (leaf 1049843277800734667185862017064) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4374849)) (leaf 125909315919971)) (.fork (leaf 458812007165) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 451026428647)) (leaf 40669405231)) (.fork (leaf 4489679) (leaf 4506087))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4473303)) (leaf 140204444672231)) (.fork (leaf 101716972740661) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4440571)) (leaf 822024830477183337389646970892)) (.fork (leaf 58022805) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 732911281978543932467369508872)) (leaf 5218911)) (.fork (leaf 940910596906454227163330347068) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(endC h 62 true (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4211039)) (leaf 58186665)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4276581)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 58219437)) (leaf 111610833232003)) (.fork (leaf 4456905) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1163730740281207899548793618518)) (leaf 127008023060679)) (.fork (leaf 4440475) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 43756789853) (leaf 99509896421429)) (leaf 67626341195803)) (.fork (leaf 4342047) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4506059)) (leaf 4227413)) (.fork (leaf 4210971) (leaf 4243715))) (.fork (.fork (.fork (leaf 55450203) (leaf 4440501)) (leaf 132506789159081)) (.fork (leaf 136901614297269) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4211019)) (leaf 454248047345)) (.fork (leaf 68727060930605) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 57056031) (leaf 1129071441495734758279226654792)) (leaf 1064700371882249584611865968782)) (.fork (leaf 56531679) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 70927023743041)) (leaf 4407731)) (.fork (leaf 1119166711812874212685653246020) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4292893) (leaf 4563499)) (leaf 250)) (.fork (leaf 1228113899115946189564484649072) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 127007486189767)) (leaf 136904835801289)) (.fork (leaf 117111747322053) (leaf 4227345))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 141304224768237)) (leaf 58384669)) (.fork (leaf 139105067245805) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4358523)) (leaf 57730333810761)) (.fork (leaf 132506789404841) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 443777786579)) (leaf 69827243728959)) (.fork (leaf 935920755438411884356153589818) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 53328528744465)) (leaf 445254361817)) (.fork (leaf 53823291506) (leaf 451160662759))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 136904835899561)) (leaf 70927023808625)) (.fork (leaf 35736342732817) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1158785629216065251710269030484)) (leaf 54303183)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 109410601984131)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 445120127705)) (leaf 55958169)) (.fork (leaf 4522497) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 57072417)) (leaf 4440573)) (.fork (leaf 4530727) (leaf 58384695))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4440525)) (leaf 4456945)) (.fork (leaf 101716973494325) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 861672761804897222335639683100)) (leaf 48934106603603)) (.fork (leaf 822053845287203943693542834188) (leaf 681))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 48934106112023)) (leaf 53332287332425)) (.fork (leaf 70927023611969) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1267728283084220674327277469824)) (leaf 4358525)) (.fork (leaf 66526426865689) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4571567)) (leaf 121510062301261)) (.fork (leaf 1129071441495703231432567619656) (leaf 4571553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53331750363153)) (leaf 29140078370853)) (.fork (leaf 58384665) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 85221748859011)) (leaf 64328209031237)) (.fork (leaf 631) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4489645)) (leaf 106114751766673)) (.fork (leaf 140204578660475) (leaf 4276553))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 836910939368709853920291733522)) (leaf 732911280207620468745741565960)) (.fork (leaf 35738356211759) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 58384753)) (leaf 57088803)) (.fork (leaf 141304358985951) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 106115557138605)) (leaf 4440493)) (.fork (leaf 30238247673863) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 454113813233)) (leaf 461765157637)) (.fork (leaf 4211071) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 4424109) (leaf 53332287348761)) (leaf 96218610196615)) (.fork (leaf 615) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 53385567)) (leaf 62129453998121)) (.fork (.fork (leaf 56548065) (leaf 140204577906811)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70927023808609)) (leaf 99513654485013)) (.fork (leaf 4358441) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 45099130993)) (leaf 1084509830362490931464203714614)) (.fork (leaf 48051224604) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 140203907735783)) (leaf 139104127393965)) (.fork (leaf 70926889525345) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 466060649233)) (leaf 98416693764227)) (.fork (leaf 106115691372719) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4260209)) (leaf 671)) (.fork (leaf 53959077) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4227369)) (leaf 4210999)) (.fork (leaf 443643552467) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4260113)) (leaf 4260225)) (.fork (leaf 54532587) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 101717107974297)) (leaf 52229017165851)) (.fork (leaf 42334217707533) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4227393) (leaf 46734412161093)) (leaf 4596271)) (.fork (leaf 76425118900227) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 55630449)) (leaf 4260161)) (.fork (leaf 14844279480323) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4292877)) (leaf 4268551)) (.fork (leaf 35737953558581) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4588003)) (leaf 69823350956063)) (.fork (leaf 4571529) (leaf 4440451))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4268551)) (leaf 25839664226311)) (.fork (leaf 130) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 62126769446957)) (leaf 127005875314855)) (.fork (leaf 641) (leaf 4456873))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 33538661785629)) (leaf 55827081)) (.fork (leaf 66526426767385) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4309289)) (leaf 68726792233005)) (.fork (.fork (leaf 4424177) (leaf 30239724199943)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53332287299657)) (leaf 140204578889919)) (.fork (leaf 439213826761) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 40266702889)) (leaf 53331750412361)) (.fork (leaf 4587981) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4587983) (leaf 66528037642313)) (leaf 31339772813337)) (.fork (leaf 4243835) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 441898509007)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1178595087991454503741959667804) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 4260137) (leaf 1049843277800703140339202981928)) (leaf 452368769771)) (.fork (leaf 132505178595533) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 438945358537)) (leaf 4391289)) (.fork (leaf 53008689) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4571585) (leaf 110512261243017)) (leaf 41877512257)) (.fork (leaf 4342093) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4374811)) (leaf 4407703)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4473257)) (leaf 58384727))) (.fork (.fork (.fork (leaf 53598585) (leaf 136904835915945)) (leaf 131407143362735)) (.fork (leaf 1158785629363652716749034520660) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 1143928535577249675704961974350)) (leaf 35737953542169)) (.fork (leaf 1247920940039705221736103870584) (leaf 4243789))) (.fork (.fork (.fork (leaf 4440523) (leaf 47380054034)) (leaf 14844816416771)) (.fork (leaf 136905372803273) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 55531042054213)) (leaf 53332690001951)) (.fork (leaf 444985893593) (leaf 4211015))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 62125695688749)) (leaf 53331750412365)) (.fork (leaf 583) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 72019286745091)) (leaf 53330676293649)) (.fork (leaf 136905775308983) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 44964896879) (leaf 54499815)) (leaf 673482905652448238364382052360)) (.fork (leaf 138004481663099) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 100617327796375)) (leaf 99517413531813)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4489665)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 127005338443943)) (leaf 653)) (.fork (leaf 4374813) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4522495)) (leaf 693292364427837485998026178568)) (.fork (leaf 140203907735727) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 53332555702301)) (leaf 106114751766697)) (.fork (leaf 138003407855771) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 708149458509379421723259224078)) (leaf 98)) (.fork (leaf 62125695672361) (leaf 475322802985))) (.fork (.fork (.fork (leaf 51809779796) (leaf 117110136348821)) (leaf 85218258313243)) (.fork (leaf 458543538941) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4243741)) (leaf 47833655336967)) (.fork (leaf 128107132035271) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 51129505521691)) (leaf 57269049)) (.fork (leaf 86322065793051) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 48934106603545)) (leaf 57645927)) (.fork (leaf 4243837) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 577)) (leaf 1049843277800734667185996464168)) (.fork (leaf 68727597867061) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 69827243663455)) (leaf 955748349207967563039883952259)) (.fork (leaf 70926889607261) (leaf 56498907))) (.fork (.fork (.fork (leaf 4424185) (leaf 65427317907527)) (leaf 141303956300009)) (.fork (leaf 1059748007188411278803332268172) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 139105067032699)) (leaf 128106595147973)) (.fork (leaf 4276505) (leaf 4424141))) (.fork (.fork (.fork (leaf 4325659) (leaf 69823216607263)) (leaf 4473301)) (.fork (leaf 55073325) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 53221707)) (leaf 985462536780692576485103419406)) (.fork (leaf 66527500738601) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 53017886822) (leaf 85218258296859)) (leaf 141304358985919)) (.fork (leaf 434515632827) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4555259)) (leaf 96217938911367)) (.fork (.fork (leaf 67626206978075) (leaf 138003542139035)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4538837) (leaf 2163392811492445440261135065858036871672676356)) (leaf 48933703852103)) (.fork (leaf 53332555767837) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 911196409186092210183895384112)) (leaf 4555181)) (.fork (leaf 575) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53762445)) (leaf 52232238784583)) (.fork (leaf 4506001) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 99517816152117)) (leaf 132505178546321)) (.fork (leaf 4358513) (leaf 4342113))) (.fork (.fork (.fork (leaf 4374829) (leaf 68727732084829)) (leaf 96218475782191)) (.fork (leaf 53332287348809) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 67626072694811)) (leaf 1158785629363639204299945443412)) (.fork (leaf 131403384741935) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4538769) (leaf 4309255)) (leaf 35736342700049)) (.fork (leaf 80823433846787) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 931005867666333557035696324664)) (leaf 53778831)) (.fork (leaf 136905775554777) (leaf 452771472107))) (.fork (.fork (.fork (leaf 470893077275) (leaf 649)) (leaf 1109271653573455062324326301760)) (.fork (leaf 95117218521101) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 76424849481731)) (leaf 4530727)) (.fork (leaf 4276565) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 48453926946) (leaf 137997098901595)) (leaf 54680061)) (.fork (leaf 665) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1049828770395719859609753681960)) (leaf 911196408632676376074215096368)) (.fork (leaf 58203051) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4407727) (leaf 812149115899509319876720754696)) (leaf 74225826193411)) (.fork (leaf 56908557) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 43435608825863)) (leaf 138004616012003)) (.fork (leaf 96214716899371) (leaf 466194883345))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 7129)) (leaf 62128917192781)) (.fork (leaf 4522421) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 92919001391241)) (leaf 4227353)) (.fork (.fork (leaf 120407060602907) (leaf 4456849)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 96211495673871)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4325697) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 56154801)) (leaf 43432789811215)) (.fork (leaf 64328477483107) (leaf 4325687))) (.fork (.fork (.fork (leaf 53926305) (leaf 4506057)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4432411) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 88521223397525)) (leaf 124808194449539)) (.fork (leaf 673482905652448238364382035976) (leaf 4235779))) (.fork (.fork (.fork (leaf 42145980485) (leaf 35736342732825)) (leaf 871577492225609516479488393296)) (.fork (leaf 112711552868493) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 46574649350)) (leaf 629)) (.fork (leaf 45636067449) (leaf 442032743119))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 56515293)) (leaf 119311441764553)) (.fork (leaf 792339658304644129070137081888) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 55974555)) (leaf 4497955)) (.fork (leaf 453979579121) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4325653)) (leaf 95115071070253)) (.fork (leaf 141303956250817) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 127008828350631)) (leaf 46843117578)) (.fork (leaf 99516339658901) (leaf 54483429))) (.fork (.fork (.fork (leaf 4571561) (leaf 135805726941411)) (leaf 4309293)) (.fork (leaf 635) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 802244385921482852506127581188)) (leaf 45501833335)) (.fork (leaf 647) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 58039191)) (leaf 455590388467)) (.fork (leaf 58384761) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 21442020302851)) (leaf 62128917192777)) (.fork (leaf 25840603750407) (leaf 4522489))) (.fork (.fork (.fork (leaf 42682916941) (leaf 871577492225609516479219892256)) (leaf 136904835915977)) (.fork (leaf 122606352326811) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 72019286777859)) (leaf 139100905971885)) (.fork (.fork (leaf 57465681) (leaf 473711993635)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4522401) (leaf 673482905652448238364382052364)) (leaf 70927023743073)) (.fork (leaf 88521223381137) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 52642485)) (leaf 4538785)) (.fork (leaf 106113677861009) (leaf 4358465))) (.fork (.fork (.fork (leaf 476933612333) (leaf 66524279119897)) (leaf 53582199)) (.fork (leaf 4555201) (leaf 59930430972003))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1238016210762704572061983604852)) (leaf 129208120270947)) (.fork (leaf 53205321) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 58384681) (leaf 4342101)) (leaf 18144022437905)) (.fork (leaf 62127843385361) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4489713)) (leaf 130304007577645)) (.fork (leaf 911196409186092210184164016208) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 49796268086) (leaf 66528305913909)) (leaf 110510650499207)) (.fork (leaf 57449295) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4522393)) (leaf 645)) (.fork (leaf 732911281978543932467369525284) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4506097) (leaf 44535522664463)) (leaf 56892171)) (.fork (leaf 4424133) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 140204444672215)) (leaf 439079592649)) (.fork (leaf 58384725) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4538779) (leaf 125909316690019)) (leaf 46440415236)) (.fork (leaf 101716973658265) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 51133264076869)) (leaf 965653078595662189055595044870)) (.fork (leaf 44535388905489) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 57285435) (leaf 86322064891931)) (leaf 4456865)) (.fork (leaf 4210975) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4292989)) (leaf 469282267927)) (.fork (leaf 4235779) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 4588021) (leaf 931005867666333557036501762104)) (leaf 54335955)) (.fork (leaf 1119166712108040132263515553860) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 42280214599)) (leaf 141304358985975)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 55531042086981)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 105015105904783)) (leaf 53942691)) (.fork (leaf 120406926319643) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 70926621089889)) (leaf 62129454227497)) (.fork (leaf 464852542219) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4407775) (leaf 4465183)) (leaf 136903762026697)) (.fork (leaf 51132727140365) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 51132727140421)) (leaf 4440531)) (.fork (leaf 812149115309177476872504115208) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 5021876)) (leaf 56138415)) (.fork (leaf 655) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 87421577420827)) (leaf 663578176264681548157429039108)) (.fork (leaf 56187573) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 132507057823917)) (leaf 141304224751809)) (.fork (leaf 4309265) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 85214097530899)) (leaf 68725718556749)) (.fork (leaf 51407077454) (leaf 4227441))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4522395)) (leaf 841863303177095435342177665044)) (.fork (leaf 4210951) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 66528037642341)) (leaf 120407194820635)) (.fork (leaf 50601672770) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 58384741) (leaf 1158785629363652716749034913876)) (leaf 72018749874179)) (.fork (leaf 4424149) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 124807791796355)) (leaf 56171187)) (.fork (leaf 457201197817) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53331750412305)) (leaf 118211393167559)) (.fork (leaf 4497955) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 822053844696854088489839919116)) (leaf 114912858317001)) (.fork (leaf 4473319) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 55614063) (leaf 458677773053)) (leaf 4325657)) (.fork (leaf 4309361) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4391293)) (leaf 4407759)) (.fork (.fork (leaf 4325683) (leaf 112705378295877)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4538831)) (leaf 101717107974313)) (.fork (leaf 99509359501333) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 131403384938543)) (leaf 4587989)) (.fork (leaf 34636696870935) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4571543) (leaf 69827109511223)) (leaf 106113677910169)) (.fork (leaf 4325725) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 39058595863)) (leaf 1247920940039705215139034103928)) (.fork (leaf 469013799703) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4325757) (leaf 125908377215173)) (leaf 4210991)) (.fork (leaf 85214097530891) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 119311307448473)) (leaf 121510330736837)) (.fork (leaf 35737416622125) (leaf 88520954929289))) (.fork (.fork (.fork (leaf 40132468775) (leaf 99517815234611)) (leaf 4391281)) (.fork (leaf 69826572574767) (leaf 4210947))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 127004935774343)) (leaf 4506061)) (.fork (leaf 130303739125805) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 30239724216359)) (leaf 55056939)) (.fork (leaf 110511187435657) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1257824460501553204927940493436)) (leaf 53332555767885)) (.fork (leaf 95115071037453) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 58384705)) (leaf 132505178595473)) (.fork (leaf 4440461) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 26)) (leaf 105015105675311)) (.fork (leaf 96214716899367) (leaf 4424073))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4366867)) (leaf 846815668756404478836625424406)) (.fork (leaf 4424129) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 625)) (leaf 673482905652376172523805573128)) (.fork (leaf 693292364427837485998026178580) (leaf 4456897))) (.fork (.fork (.fork (leaf 4440533) (leaf 1262776220732490710621275799678)) (leaf 476799378221)) (.fork (leaf 767577834835439090877182820374) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53332555735117)) (leaf 54494462076)) (.fork (.fork (leaf 4374801) (leaf 841863304062557166928214392852)) (leaf 55024167))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4342041)) (leaf 4596271)) (.fork (leaf 130303739076653) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 35738356146207)) (leaf 53332690018385)) (.fork (leaf 127008828317795) (leaf 53401953))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 120406926254107)) (leaf 87421577486363)) (.fork (leaf 85214231748619) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 47830836387863)) (leaf 55253571)) (.fork (leaf 70927023349823) (leaf 127008023109831))) (.fork (.fork (.fork (leaf 435992208065) (leaf 88521357615247)) (leaf 4505997)) (.fork (leaf 4211023) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4325753)) (leaf 110512261111943)) (.fork (leaf 1143928535577249675705230868558) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 1105924)) (leaf 4243739)) (.fork (leaf 114912858284177) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 43891023967)) (leaf 4587977)) (.fork (leaf 4571573) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4563499) (leaf 55040553)) (leaf 4555235)) (.fork (leaf 18143888236565) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 66524279136309)) (leaf 4276521)) (.fork (leaf 1079557465668652625655670014100) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 633)) (leaf 4522389)) (.fork (leaf 437603017411) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 85222151577731)) (leaf 443509318355)) (.fork (leaf 53795217) (leaf 4473289))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 4555261)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4555177) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 136903762043093)) (leaf 58383297)) (.fork (leaf 31339638497305) (leaf 58384765))) (.fork (.fork (.fork (leaf 53565813) (leaf 980510172086854270676569718796)) (leaf 53332555735073)) (.fork (leaf 35737416605737) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1a608cbc90ef22f1a607cbc708722f22606cbc901862f1a605cbc9132a2f1a604cbc9061e2f1a603cbc9139e2f1a602cbc905020aa253cca791791300e5e48299178d30060668bc897ff1a0c5e44bfd8ff62f225fdc6690a1a155c3a382591136054c41d88cf084a01d25fbc7df056d2efe5df856905e92f9e3da8bc9153a2a645e54be586ba2bb45758ae717ca1d9c4d1858714562f6c34f8be709752fe65b888b90d02149c5f8859108662fe45df8b6f17de0ca422282f506d615a4236828902562fda5fcc2e507620bd25fbc4e703e52fc64468b6f17e12fd613d876316b62d7c44a4bf3849e07ca5f8c8f903e52fbe5dd89eb15822afc13581870d8a2f025f6c98b17d7161c4e24be99772221c4ef8a5d14b601941ec88db0976268c3d283bf17cf23cc1f94be597b20d7405b87670db6161c30e89c5162e091c5134bcd8ba6164421983b105e9289e4ac8bb9110e03943d2807d11b6289c25d4be397be2f645f185171316161c42180b7178a2714123807d179a12ec5268b1105392f3633885171316161c05b884317992f8e5ec8bdf1086145c05b8a5114ae2f8614e8b0d0c392f7e3388bd983fe2f7640e824712b22f6c5ee8a2717b12f765ee82c30e6e20741988247134601f457484ba97bb03944438bb897b728a45ecc9df1772236c5ebc7a5110d2f5617283b108652f4e2158b1916262804017860517a31874526829c979f0fcc25d4bcd8c3a2f1458b89c50976091c03e4bcb8492019a5e3c957178d2f263188bc78e9210225e2cbc5149a295414e8b0f13452f1630e8b0d162a0a7452789a29787107c55e875a9783107c5cb875a977f25ec5dec915177727ac1a44bb98d72169a5dbc5030a692ed62f98534976709b429a4bb18ea614d25d7c4170a692eb62b8853497570ed429a4ba9806e14d25d3c9b50a692e963478534974708c429a4ba18a6a0f8c0dc4b9f8a6a0ab40dc4b9d8a6a1e540dc4b9b8a6a21cc0dc4b998a6a14e40dc4b978a6a0e040dc4b958b3a18925c9c2190c492e461e88624971f016c3124b8d93ae18925c5c7930d5e14d25c4c793068214d25c3c793104a14d25c2c79309d614d25c1c8bb0f252e062bc879296ff07d43c94b7d80761e4a5bdc9bb0f252de634b879296ef20443c94b7585721e4a5b9c6f30f252dc63c981af08a52dbe3c9829f08a52db63c9844708a52dae3c989a708a52da63c987ff08a52d9e29a81d101ad2d9629a839301ad2d8e29a801701ad2d8629a8a0b01ad2d7e3c9879706f92d763c9845b06f92d6e3c980db06f92d663c9887706f92d5e4b6862496ab0c243124b538fe218925a8c4ad0c492d3e0968624969b23243124b4b8b2618925a4c2090c492d1e3868624968b0f243124b43809e18925a0c3b30c492cfe312803505512cf631289b105512cee312831f05512ce6312880905512cde31284c705512cd6312822f05512cce312872505512cc60b280d6965f0fec06b4b2d8106035a595c95f01ad2ca631c80d6964f006406b4b258dd2035a591c36901ad2c8642d80d6963f110c06b4b1d81ae267c4374b1b81ae0c5c4374b1981ae12dc4374b1781ae235c4374b1581ae167c4374b1381ae086c4374b1181ae0f4c4374b0f81ae01744374b0d81ae27644374b0b81ae1e6c1be4b0981ae11741be4b0781ae03741be4b0581ae21fc1be4b038db21892580c35b0c492bfe420862495fb0df428a80d695f70df40cc80d695f30df449680d695ef0df430180d695eb22141be4af383a60df2578ca0d06f92bbe372837c95db0df4468800095d70df4108800095d30df41e5800095cf0df402a800095cb0df4355800095c70df419e800095c312440dc4adf821a06e256ec8b303712b6e2ba81b895b307c40dc4ad7877206e256ac9b903712b4e34981b895a30c940dc4acf80e206e2566c94b03712b2e15981b8959311640dc4ac78372287429a4ac583721be429a4ac386ea06e2560c1b9054214d255fc1b9135614d255ec1b9100a14d255dc40305512ae604682a8956f25a41544ab58c8e0aa2559c2d505512ac63dc82a8955f14b42294aad8c36114a555c29b08a52aa63c38452954f114c2d28792954b06e4097886e954706e4465886e954306e42ca886e953f06e4105886e953b27f41544a9b82de0aa254cc8fd05512a5e2ec82a8952b094c1544a938e820aa2548c3ff05512a3e4b182a8951b18fc1544a8b859e0aa2544c7b105512a1e154806f0c492a1615489490c492a0e31382a895030aa4157862494ff0aa429d862494fb0aa40df862494f70aa437b862494f310b41544a778a4221ba53ac61310dd29ce147886e94e31df44374a6f887a21ba536c0c710dd29ae4cc886e94d31c3c4374a6793a621ba532c33f10dd298e437808b01ad2986437896701ad297e322886e94bb21bc3db80d694b721bc07a80d694b321bc2a980d694af21bc1cf80d694ab21bc01080d694a721bc4f980d694a321bc1a780d6949f21bc41b80d6949b21bc28480d6949721bc25c8000949321bc09d8000948f21bc46c8000948b21bc2d1800094870aa419586249483055c1544a3f847a0aa251ec731055128ee000862d10dd28e600082bd10dd28de0b48000946b23ec0004a3384a20002518c00111560df2517c0010ad60df2516c1eb000128ae000880706f928a600088e306f9289e00085b706f9) (ReplayFast.packedGroup 6 0x36c617a8a0703e626446d7c70b049d36b63a380f89b570b9c0048ac29b5322342934da7970e2e2c2ea4da596b22d6c3884d9b8c2e0d0c6cd4da397221f726c1c06b1b0536366c48433078e16444c888b91b1a0bd26d0cca7143d367e28f81c29b3b13543cc4d9b96b22d6c5ae8d871b2212026c1cb43189e185c2aa8d83009536665f885269b2f17843dd82369aa7354c45c4d9590f21e742974d93814a107c5dd86529b23339c3394d378bc211dc368827700ea02ac4fb872b1076226c4828d3702a615cc15a843b0172361a6c7c2f100ad36365038b9d1b1712243ad88310829362627f826b05ca0ec417a4d6f998a174c236836b0d0211142938329111a35bc39e4d8789522cfc0924d218a8634826a2cd4500352efe5df860897bf098c5ef4d479a8e0a5a666cccd09cd361617a87dd07621dc26c1ccf905492f0627f8bc09b03264450382f49aff0adc6bec57b0e5d33ee63b8b95190622bc67d82e91af70ddc2b94d79904e35de255800295ab1b5456a81e09aeb22d402b4d738762354a6b8c3cf01d135be5cd8ba1083e0bd445c85ef0e16122450389909adb20ec2124d6b819235a609f837e961732945854d6788ca17940fd4d6586ee19fa6b1c489178310542f788311781358664f87149abf0ddc4b24c4595ee3112662ccc505e935763b887dc9ab70b7436d4d299a520bd26acc4ed08ed34ee3688d3a9aaf0a344cd4d558e161cf26a9c4330b2133f667e893e9aa331dc4574bdb989e2f6a6a7c39b05a1353616e814100d2179a6a5c14100d224325e4cc93179135264d089da978f2b645708bc987de1cd45e48131178d351e5088d458592059c666cccd177e0a2269bc0ab107634dc44d4d438da21d7a6a0c42b06ba0b74697cd2f0bcd34fe36883d51a7b178423b4d3b84ee01d25dec3b1177a029269cc9350fdd34de2f0890508ee054c3688d3304ee0ad403a4d358a3e1ac2699c9b718ba1a42698c78b100134be034887902821e7429784489a5b11240a080689a570e6c0b54d2997362e8420f8bd591722eec5ea859096172c2c5af8b650381349e49f8d258e9603442d589e2999b081c0958ccd0865348e65a846a9a43187c4d482250d7610345ef4d1f997e11fc3a589e30b56034449f80df0e5e07dc2bd85c108be1e741b9852f0f161124400814107ba01a40c085e712ea0b7401786db0856262c0918587178a23cc5e789a3138a091c67782b69a3b226c41d4d1b8a3e06ea68cc7d30629345e1bb88c69a2b12ac0934cf1960233c2689cce90b19344662781b49a1f0974686c879038e1e744324d0b958a0f92684c88b14fe0b1a5b5cc5116d60dbc3778311132e1fd42b68c3f15ee2bec5a04aef8a662bbc1524a6b82f629ac12d4d079772221c0728be308fe1d2c4f185ab01a224fc06f88789a0b333c4d14d038e9621e44f180df0b5624fc0684d01985e323418385a9184a1e2267fc5870ece0a7267ec0df10f1336666c8a2299f7329c15a88cf18920532676c37f19da06c267ccceb118d33de49a876897b731bc4354bcf94562f3c5ed4cf5985e0b143da83da978b0d7434f83bf0b0e262c3b386db178933ce2f6886a99e31a2c0d84cef95ce2bac5134ced926a072a675c377144533a63e9898c99cf0e6c2074ce5926a0e1a671c51f0a81338634587ec99bf0c5466ec7d303dd336e33f8cd986ee004266bca2319ab0ddc5094be595da2bac4d18a2b14aa2f6c25d8be507e62f1447986db19a61a7a5f6ca4d149e18744d186db17d9334e4c5858699a32f6428b847f0355333e4e2824697bf06ac450819b17bd333645c8b99173a3334660875b157a332a666c26b05ca0ec417a4ccb883e0bd45dd8cc985ca0ec2663ccc10eb5331613582e5076210cc1e38591132222e45038b99198712242f7841e998327ac3624bbb9776061a5decbbd013932fe4218bde97b302dc5ec4bdd91862f7265ec6b9121532ee04c89709973193416d4cb78f7e11ea65ac0fd113932ce2ae81e299630eac0154caf86ae20fa656c513032932ae4958600995309ec3b14ca7884e02ca652c9850cd5328e17e87e49943128408e4c9f8776011264ec9bf0d31326e19688169933136c0ad4c9791de170a64ac2410e65324e1f6807a9923038c4414c8f8a8a073a646c3910025322e50486e099130d8c4274c879266183a642c28b0eed320e0cf8bc69903181c5e34c7f850a2f1a63ec76f178d31ee35c823498f31ae41f34c77978e101c3124c75978e02543124b5796ae2f1a639c559178d31c60ef8bc698df0e9c5e34c6d804e2f1a635c9f9178d31a63698bc698cf0d545e34c65907a2f1a631c50f178d31860c88bc698bf0afc5e34c5d978e1e7c5e44c5b978e11845e44c59978e07345e44c57978e0e345e44c55978e1b7c5e44c53978e212c5e44c51978e1d443124c4f978e104c3124c4d8d7201e2625c953178d31263148bc6988f0aec5e34c458d7227fa621c6b91181310635c8584987f1ae4259837c987b1c1c5e44c3b87822f2261cc049179130de4e38bc8986b1a845e44c3386662f22618cbc9005a0aa254eca9d179130be5e486d7055130b64c38bc8985719b45e44c2985fe2f22613c7e7179130962518bc89847047c5e44c21917e2f2260fc583179130760fe8bc898370ef45e44c19978e1b8c5e44c17978e0d945e44c1590a22f22609cbc90a3a)) (q (ReplayFast.packedGroup 6 0x217401c85271342276c3a3889b107602ac0fb88ed0b820d4c12c89391b62194c2448ba30b720c441db867319de091c5768aeb1c5a36145f681f711da17046d88489082a2c34677824715da2bac66088310bde08b44a2841f0cf215444f888790f3202943ce8c4b0a5e112464680bd0cee05040d580691a82347c2f381230c3a0b747008be50d0a271448884a70f1203ac5ff81e114ea19726c2c75b157a24741a6841f10f202943cc85ef0f3a312c27f852f095e25142248c8d017a19dc0a081ab00d235042f3812305ba38045f28685138a24442538ad501d61e22717ce2f0a0e3612717c75b198217bc20f839d1b0938de5f6872f007e19a4286855701261acc5898e2b06520c645b888b917760b946b9885d0072149c4d089db0e8e226c41d80ab06a6096449c8db109122e8c2dc8311076e19cc71b8e2d1c5e38d45f681f711da17046d88489161a33bc1238aed15d62af420f88790bde1e7427f852f135e25142248141035601a46a08d1f0bce048c30e82dd1c0218bc5f28e31138a1a142538d009c6b1d6c6608e350bde2aec20f4e3797da1cbc01f86690a1a155c04986b3162638ac194831916e222e45dd82e51ae6217401c85271342276c3a3889b107602ac1a98259127236c42448b6f17e61c2c5d185b906220edc3398b5d16b238dc5f6872f007e19a4286855701261acc5898e2b06520c645b888b917760b946b9885d0072149c4d089db0e8e226c1a98259127236c43298489082a2dbc5f9870b174616e418883b70ce631d45ae8b591c5e1cac6c38b03194608045438b35166e2cec6b885ef083e2af43f98da30eb6312c5478831014a21b470c4e379c6e1d6c55e8e33083e1cac6c385ef1606328c1008a871ae133865ae8b5919c138de6608e350bde107c5598d849ae313fc660886d0eb60bd41d887711ae1312e5af8b5902a6312c64084ca9ae31f745478d709c6b10545af8b59198220c42f786ff083e30c46858c191876054c62584ca9c6736c42448b7111722dbc5f9870b161a2bb45758abd083e0bd443c85ef076213fc3b889450fba17ac0d58d1f0c3a18bc64680289c631e9c48880289c5f2fb4397803f0cd214342ab80930d662c4c715832906322dc445c8bbb05ca35cc42e80390a4e26844ed8747113620ec0558259127236c42448ba30b720c441db8b0d16be2d645768aeb0cf2207c257841f02a617bc69984ff198232ac4a2875b10f206ac68f861d0c5e32344fd4e2d96ba2d643958b0317220802715cb0d157e107c5f6872f007e19a4286855701261acc56088790eb638ac66089390bde12246d84e2b96262c4458787f90632276c194874714b206ac44d861d107602ac68f4e29994215825e6cca716be2d640998c81101937562368dd5179a22e2713c62b06e538965608abf1989388e65d874497b32f6414e4bd195f22bec2ea4cbf985e03fc54582229bdb37b40d5847f0a2e32fc4c5861d17ba29343c48677053933460d58b19162611fc6688cbf17a138861e7846a9b932a2c6178835079e1ea41118dc907ed387e65c8c13181e279a70ecb0117222d5434581b1066a34e40e54e1b94c2084a70ccab30d9622dc2a44e179846352a70ac9c50b91384e0c28ab5049938464be87271505383e03283d913be32f2706c5b1097d382e3fc89da9c131d1c44d4e0794f2089a5decbbd05e9347605587471a3938166508b5b16ba0b7a701c493181e19726f4cc911bd133865c88ce09b470bd45628abd0eb62e8c66085b904d60c4417281ed07622d043b88da29c03011c270815f179e0efc4d14cf796821fb467b848a97e3174c236836b019608740bc82d7004a17f445e87df0ebe0adc3688bf108ee149c2f0868107a937fe0728887177133166628dfd97aa331a6fdc73b07ad2f062bd823a97df122454f8aa3157e2b045f78bc10ca60a9c0528c37037937e62978d2d9a5a179a5f0c35d13161d9c36d8be09ae70bd46b98bf09bef2acc1ce80e89beb2d745ac8b950c661fb26f9c5c103ee02ac41d889b0e8e276c4d0832919932fbc66482f497d707dc2e04bed9a0e06aa5e2cb1d16362c64589835d178a2fb4479829d179e1d9c5f589a29be301b4608882a97872e7c5cd8bbb84d62eec6608bc29a4f037c6934def89560e2a6f6cbd90a2e11fc0d54deb947a18d44144de990362f6a5e5ca9d192e2a2c61384711795379e2278c591281378e64b8c2f1bc5379665a8b910526021c4e44d01817a1e64545889f1a01378e4448c250b513786645810e9bbf2d0c643869d09822c043278c9d1ba6336c0d84ddd990e2a342be817a9bb723b43cc4dd984d6194a6ebc18d105e250a6eac46d199a2db40f94dd396b22d6c10a4dd1862228645b94dcf830225d26e6cb45192e2d5c50988c70a561eac4e44d3f86ee21a25fbc3291a8e08740bc82d7004a17f445e8bf70ebe2fe469f4bd5972e2e7420f8bd505e9372e1eb8dc98e760c6a68bcd1710d1371e64b8b5709e2021c149852b1392371668a800c9b8711fc65f861c9aeb06346ba4d8d9b1a2af46624dc18b620aaa6c7c18d1b1d34a65d088b90b2234a42194d4b8892352c1b84dbf8ebe04626dec39b015d34a65cf8d29157a36ee3ad82f5198236e61d8826b05c936de61d8a1e97e72fcc0ea4d199a3226326dac489082a17bc4188bc29b632dc445c8b6f1b6207526d9cc9f042d) (ReplayFast.packedGroup 6 0x12ac19c4f8389561c727c0c4ab08513dfe255842e9efb0ddc17b81169ef70ddc0628c3e9ef30ddc05a4f77819e052c5414a5f819e208c52f4e1b819e0c4c70d4f75819e26927b9c0cf0d113dc6067821e958725bc43a8ac29a1725bc2668d0a9edf25bc2744f6d92de092a7b5c96f13813da64b786869ecf25bc18e4c5f8a7a08fc62f4f658a7a1f445a04b1f8a7a149458f4f638a7a068461f4f618a7a1f327afc53d031d3d7629e827c9eb714f44944f598a7a27327abc39b003a39127aac39b0932045a7a9c39b0f022c7a517c39b0f4628ba7a8c39b032d3d3e1cd84229e9b0e6c4f04e518cb60bb47284e598cb60d9c72c4f4b8cb6095452f4f498cb60cdc72d4a2d8cb61f3c5164f478cb600c27a2c65b10293d0e32d835e9e83196c46a4f3f8cb6198a79ec65b0f193cee32d84dc9e73196c2a74f378b7a0e0c5614c158b7a005460a4f358b7a177c52f4f338b7a19545164f318b7a08cc6854f2f8b7a234c70d4f2d8b7a1a8a795c5bd02713ca62de89509e4f1e2413f83029e4b1e2421584a69e471e244c58bdc9bff268c34283bf02bd38564d186851c2a37fa790c7d311ca2e8a78fc7d3001e2dca78ec7d312aa317a78dc7d30ada2d0278cc7d3052a2c7a78bc7d30cfa30fa78ac7d310313c4e3e984569e231f4c0d14f0f84e23942786c4191ca13c2e5128e509e13203c6854f0791ce342a782c14f1a153c0e3948d0a9e031bfc6854eff81b22b0a77ec4c515053bee1ca8e589df304d470d4ef78fee386a77ac5991c353bce2da8e1a9de305cc52f4eef809a396a776c8931c893bae0a48ba29dd30c845d14ee789922e8a772c0a7022d3b8e43e8b729dc30fac62f4edf915a2d0276ec1a7163d3b6e30c8b1e9db324dc58f4ed78c2230fa76ac1d512713b4e41d80aa9da3117c1b94ca78856048a5efc9e317bd2f5e2708bd6994323cc5ebc3f317ad360e6488d829b9b32d46e64e3b992238ea6bacc9d1ae935ce65c8d729bd7321c6f54a6b990e29aa6f2cb491bc937de65a8df69c3332d470c4d9b9942366a6dbcca71b6d32a6654856e9d9f329c0024ecd996a2722765ccb50e113b2665a86a49d8f32d41e24ec599760832761cca105bd3b0665084809d7f32843e34ebd9942228a75dcc8b13013ae664686dc9d6f290c26b4eb598061e0a759cc8710513ac6646851a9d5f32340194c93992615fa756cc8b0fb13aae65c84f89d53329c2654ea799721e3a752cca710193a8e653814c9d43329c1914e9f9916024274ecca901e13a6e65481d89d3332741e64e97993a275274acc9d04293a4e64e80569d2332742cd4a2f945e119a747ccb913cd3a36649815c9d1732ec3214e8999721882743ccb901a53a166468a049d0732344244e81991a0d8273fcc8b021d39f664582ee9cf7329c0de4e7999720d1273bccb90d7d39d664e808e9ce732742024e71993a25aa737cc9d04ad39b660c88469cd732842184e69996a03a2733ccb50a91399665d88cc9cc7321c12d4e61996a1ea272fcaa710c1397664389069cb728bc4104e5994c6214a72bcc8709dd395664385e29ca7321c0bd4e51958e1f5a727cca101753936650876c9c9732743884e49996a012a723cc870361391656389ee97a730bc5e94e4396c232b44784e4196c632bc3b24cbf992e32fa70dca9d1c352fbe6538bee9c0f32447034da5993a36926e9cc9d1ba52f1e6498bc697b732445ed4be7992e2f9a699cca71a65379e65c8de6989b2c146264d0b9862342a6f8ccb91be1380e6458e029c7f329c4388c130a6d342665a8d089bd32d346f44e2d9c5a0f6271eccb5066938ee53c8c2913c935360a9890511352f1625585e897a7325c033825f0b512f366248bcc97c32f3c2c38be105ba06aa6becc930fc538de649849c9c6338c41b9878b10020f740c081ab12ea2f3c2c38b191626294452b829d1c6e1872693cd270e5e21e40fb857b0b8235f45e9879d048e048c2978bc5089235340d54cf3989e32441228cf29bf32e444624cd599aa21a25e9c87917a61e746fc87c49c730ddc3b04e33874a09da6f1c89f1516378a6d1c4d111361c5c3a34d71987e0e6c3fa4b03994204026ffc2c31bfd373e3c5880107ba373a680c02518970b5c5e1c1791bab08746a3cd4701960dac6ea82e5178611b462585d29c632fc431588789a43348443c4e3586d61112693c8791a4e33425f2c6b31c03024c68fc5571a8314345fbc66917712fc60aa8a3194622fc47128bf6989738941944a319a522fc25dcc03f0e5e2fb2683cd070e5e15ec57682b697c72f8c0d54d079a0e06aa6beccef056d333e6678d7d1771333e57582b697c737fc23f8be29773341c0d54bd797ae2ee2660ccc1199e28c46c24cc1945638b44d14d8593be289a716ce2d1b0a035c480837c9b0b3614437883901ad3616000892106f938b67168d85000217e41be4d8590de0d4406b4e2d81ae05dc1be4e2f9512324453c892f183a16b271bc02f0ecd2fce65c82a2979f33bc1238aed15d61a7c4e288f3179e268a6d8cdff17c611fc0d54d73986e0b3427c4e2b964a38aa5ddc2c5152e227c1ed4e2b97da1cbc01f86690a1a155c04986b3162638ac194831916e222e45dd82e51ae6217401c89391b6212245b78bf30e1638dc7178e3717da1cbc01f86690a1a155c04986b3162638ac194831916e222e45dd82e51ae6))) (q (q (ReplayFast.packedGroup 6 0x10dc61d8f01211232ec6dc8abd198e421c1538bf91d0e1bec00381b31f0a37444ce89df211a36dc2a68d44a00b3c948028bdca11f244c7d8508d967a2cec59b8c031812317c5848ff51ae21adc3618bd0a1172da46665089970a2a1c71a85d3187a354c6c48bbd0fb63f9a843ce350ba62e146a98d89150e32c482450859c6a174c5c28d531b122a1c5c78bbf02264122841ca5314b2356c5ec4c65982e31ac632907f17e22a2c840c3ad1f7d41fe5188d94a0fb2e6c76c507b9d0e345c71e50799692185c72450778c2e3b3283ac83503b637f2839cd6d1c121a046a483d51a4e34f469d50719ab62f625dccdbf1b862c345ec4bfb97f62ee281bcbc1206d41be6c08d54994b30ec652506d8c5e0ea2835cc251cfd41a66118fc0a0cf06747e0506594aa3aec0d48ca0a0c70c0462050619486398a82fcbc119fd41762988bf2a0b73e9467f50579782415a82ccdc31b7e29345ec505797ba413c7915055994e28047d28a4d1ba9414e514905193be3eaa827ca4d1ab52f967058be51c123b4c693504d916e3f9a825c60d1a15412661e8fe6a08f1dd452083f8a08b0e747804db589fe36d2821cccd1f3932967678db7089a3292820ccfd1a4940fe7699032a07b26bc27f8f751986376400f8c331e1140ee6a18bcf203a28045298d41161a40a2804d0091b0140e654f8aa103c21c0c2ad50379e462f745868d5aa06b29646e18a53161a36fc5ec503383ee35fc2e090319a5e4042817cbcf1e3d40b66ae8db920334064665502b94a62f6480e8a591f4a33fc5e78d431ab617046975029a03a29647d28f231e4a356c5e790279a5a350c80d502595822afc811cdd91b2640665cb8cc69c2b11c43da8bbd1ab940865188d951a5a29645298cd3201f403c6ad501fa03a296c52c8a53203e408452d8a53162a2c34102858f1c2a28c480b8cfea04319dc1438fa519fe2ba280fd01d14b2294c80f901d1402296c5298b15161a04a46a08e14a03f407c7918e2714b6296458790211a5a365451880bd1b9e406470a502194b2356a574ce1515d21a1434f815e95d32b945748a26a03f3e945ee501d9c4e373a80dc5c11b2940667d28f24a02f34bc5e0501598d23eda809c163150223da808ca5914a62f82807cbc1161a33fa806ca5d14b638b4805c221197940265608abf09fe358a803d00714b629645298bc11ab62c5c58a8b0d1b0a33fc682500794b6294c6698bd9200b2c4458790039a0a3612800cb4b1a962f8a5ebc0650976236c4d1868504fe1fac3808bd69777325c5dd4cbd93be019465e4fff996a360a650c0650976236c4d183bf19413ff603284bb11b61a140238bd69ff730bc64b83ad0b51371e65a8b491b8d363e26f8c9d1b1d3fe651c873b00823ada72fcc050b62285472f4d51958a04fc4bf8d509fef30144b783891cbd3fd629e8931017d3fce1cd8435017d3fc6603865b00a21a9a7f7cc050b7a1bc472f4fed958a1f4c2468d509fd71f4c3b980be9fd330140e28e5e9fcf30140db8e5e9fcb301c10786a69d6b291449d8eb49fc72b141748d509fc32b1404f8d509fbf2b1432c8d509cdb079c7364fdd8c1602fa6b9cc2d1ae533b65a68c9118e22c046278c870d3a130444c8ced0549375e6278c9109be375a67dcac50c6633ea7edcb0719120be27eccb071912199a7ebca7919221c7a7eaca791922279267aca99192e33d27e9cc9b02293f4664c887a9ac32a946b04db3954a36ca7e7ca9f195a21327e6ccaf154213627e5ccad16c217127e4cc2f192e1c6a7e3cc2f192e019a7e2cc2f192e0f6a7e1ca79192227927e0ca79192216b27dfcc2f192e088a7decc2f192e16a27ddcc9716ae14aa7dccc8515f213ca7dbcc4f192221aa688cc911a213ed66278c9112852bbe6488c4f15dd3ece6488c4f05493ec66488c4f0a6533c65aa8c8719e13ebe6568b610485327e5ae8c9f16ce1dfa7d6cb5d193e2d9c1484ca5994a292c4d64c45948612ac2af8c449f57019425d88db0d3e3282626cc030fa61cb46264fa994861f4c1d78c449f4f300c2df8c4c98f332645ac8c7898f732645ac8c7a97e321e40e38bf10c561bd2713c87917e2389a698c3711a620f7427a4bdf86e22f7c06885aa9ab706ac6ad861c9b87370c0d54dcf9b9e06aa5e0c1ab05ba0d726dfc1ab08fe145a6a0c29d0f1218142534bdd853a1e243b38bdc9bab0a7430281229b7336e417a4e018652134470089a100bd351619480391a8a111271ac32908da38d26a4cd4906512f965f283190651347e68f825902a535660a98dd51ab12f0e5e18649046d36b611b8dad1a81312e15b872b18960e946df4d01856e01d468089250231348615b8799178234826a1c2b71a8604627d2c02f0c3937666ec80a49a8f351c2d084d09f471c5c2684e338e5601d46258e329f431cac4fb80aa97ef2fdc1a9872a9adb01d46b68bb89b5f22e46d781f2977f22e43ee8bbf0b2135566aa88b89f3f23e40f94ccd999a07ca7cec03908da1baa6cec039111a2172518ca311b392a0e39d85bb1505396e39d89cb1cb53e6e39d83e89f331cec1fb4f978e76200a7cac5b104513e4e2d886ac9f2316c403b4f8f8b6209ca722c13f01da39125d1c13f10162e8a5b9c13f0a7e2dca5a0c13f09162d027c6c13f14413e2e2558665022d3e2625581c916e530fe255877b187d3e1e25588549f0b) (ReplayFast.packedGroup 6 0x43547d050e383ee378c6ed4e159b32352481f90731b0238246998ed3116207dc6ab85c11bb6365461290d721b632c471d8d4b113215546ec8e1509fe26bc7e350df9b3a2dbc6a98d491b1238244d78ed303ee378c6ed4cc596e236746a98d89135e2a645e98fc703b63312870cbf907aa2fb45b88b5f16b243846cc8d53177a437c86d831519ba34cc6a68ed303ee2a2c6ed50e1a0222fb46a48e091da607dc5458ddaa1bf36c45b88899074642445df50dd96ba2d645c887eca1b72d6c5ac8e99094a3a4286ccb5b16b21a7444c8e98a1af051c70690c90ffa3f1a86acbbf1b2e434e55a87131a45337e66f8e94a1a3046c72a50cf952e34b485c87231cc5432e6b58fb2a19b34b47138bf907aa34f484f8ed517da2d745ac8fbd1f8a305c6138c1b18461ed42a8834d1a62408c5a190cd1c123524664903317e235748658fa0a19b3b4c0fb85c11b29432e5c881dd0402426c6b48768a173427c76a90092171430e84f8ed51b022a5c5308be12186046c44f90c91f8a0c6c6fd8e54a19313fc2a8834d1ac5431e5b88d531b121c8c54b8e62a18b2dc46a98d89135e1c8c7128a97179e334c8618d5b1a5a36542e081f71da638246a490bf1f8a246c72a50c38e462a5c08d8e54a17f42fc6cc50c1a17226bc5458b13113e36547e285c103ee3b4c7048d491b322dbc85fc551069a331285eca011c4e373a85dcb1317f20f5469e8b0d03ee3e847138a3f1b9e36bc7d250b996262dc46c48d531b2a36642e090b79a92347668e81f6a16b34b45e050a1961a2f3c6698d5b1b2a34b268ccd191d2142ce5768cef15ce3ff66ff8a2914563ff2857cbc11b2a34b2854cb21164a29845898aed16e233bc33b80bd215238946a98d890e4642bc8598b6f1a92382476981f70b8236546968bc117c2329c52a90a31bfd42ce5b88d531b121c8c5898bf914c232ac5768b5f16b233bc4f68085177a42cc6998c8121423e8c7048ed303ee17046ca8d2d17822f846538a55214637fa859cb711aa603ac6c4872316262fe41ea8a6115da33bc6a68ed303ee17046ca8d2d17822f846538a55214637fa858cb4518da229c31e8bf319aa4232852d0a51a6542be5e78f251c4e373c5868fa514023c9c8574b6f96de410a857ccef15da29546ff90ab96e2354c6c48723215629f408d8e549f03355c7c08b5b16b22b9c6e990ad9d220c0462150ab96e2354c6c487231b5d42a65898bf907aa34f45868bcf1b323674854909f1daa36045898bf907aa34f45868cab17da2d7c5ac8d33215640cc8148ed313da02147049025214a3e8a855ccab16b22d7c6998a6116262f3c6a48e091da607dc2e08d951a5a2f045f08ca71e4a27b40428e01214a33bc52a8aed1bfe427c76a8d811bb213fc39190a2a15340fc07590291e4a35245e08e09214f34b47698beb97d6365281fcbf907aa2fb468f8d4d207e3522852cc812141428e546811b1ca936be5468fe382363972850c3b71a9e042c7c68d7b091e31d45768c6d21420b8c4538e2b0bae3f8c59d8daea14331b474e8bf31766175c7154d9da13e2dbc7cf8d9ca13f2fb47058be51c1240fa84ecb5f16b2320c7544daf98be3fce6038ff29dab3b545b78b711b5d426e1348fb09d3b2d7c5ad8e9ca1332c5c58a8f16a12f40745008a5b14b2294c8028fa5162e2c545868d851a82341284acbd50ba5424e71285d2a1232a5454c907f1a95417663e863311fe3fb482e4a4593be01947168f629d9f19e42a88f009b6f3a246408d591b6e2f8a776cd4b17c54226744908d1902376c6ac8d42a10f001c6cf8be31a9641fc636908c98b331c47d84db79a86406c6a5508b970a354c6c4886d150e332c6628b8f177e2a3c3a781131c41421671a85d3170a354c6c482a708a22a1c49e9085199610dc61d904902262efc5c8908b086e24f4600904708ea36da845ca4b1c6a174c5c28d53127a421466584371b120a9c845854d1a89422e6db8bff2116316471a85d3170a354c6dc893d210a332c55e8cc7150e10dc6c48c3b1e0232ec59b9087001a42348448a310aa23512844c93d150e38d42e98b851aa6421466584371b1236e455e8cc7210e303c60489df2092044c5df8b9108a21a346ca8d2d1782329c80290891a8a325403186b708220fe451c8a3f1dda2c445878d85060e37fa776cbd920be36fc6ad8fab1a4a34340058e6ea11338d42e98b851aa636e449e908519962af46638a87086e362461d8f01211233342b2904902262efc4ce8cbb1dda32bc4a28d45082232340f04a4b949629147674e6f94063a32843c9df2116316471a85d3170a354c6dc893d210a332c55e8cc7150e10dc6c48c3b1e0233348248113177e26745c886611976421c22880d5166e389c5fc8d771a2a423c7648d3119460fe451c8a3f1c7e2f6482f8fab15d216bc6df8d4b1b2a17046a18bc311d639ba846c4f11f7538fe5888b0f187d422e71a85d3170a354c6dc893d210a332c55e8cc7150e10dc6c48c3b1e02422466685652092044c5df899d0cc232ec84382a71c4e2fe48458cab1c7e36dc5258c0117fe277c8468c7118e634c45e09004a11b3a2437d800703663e14846508b9c6a174c5c28d53127a42146658a87086e362461d8f0121124124330908b18e231b45f18d4b20fe15446a2508b9c6a174c5c28a871aa6362449e908b2092044c5df90851996)) (q (ReplayFast.packedGroup 6 0x373c5008bf907aa34f46c489af179e2bb45758b5d16b215447e38c0f184630948858d2d1a6236542e081f721c602e476d82051a8243ac80b50ef96e2354c6dc8abd198e36244d78d291c4a36c46928bcf1a92382476981f70b8236546968bc120be40c45968205165e43bc7928c2517fa33147e38bbf1976007c5658bbd1de6290c5208bf71ff60a4c86e8d0d0ce604147ab4dbb8c1a4412689cc7103ba41ea86ccb711aa636e455e8cc71b1234a47128cbb0aa241d45df90d91a2634b46ca85c103ee3b4c7048b6f1a91344e5aa8bcf16ba2d6482f8bfd1de62dbc5218a411a9238241498bf70d162e444628d131d9943668858d2d1b2a17040fb8ed31c122dbc6a450179b0e3e82885cbcf178240c41028f249da336746cc868107aa34f48548ed116c2442c7688cad16c242a45f68bcf165208145978129202e366434083d51a7a427c76a8d8119562fb487c8d490b8228c45508cc9206640ec804896113da02144a28d3b1f4640940148bf50f6a022486f8d5ca02f382476981f70b82376c80b8ed303ee17045f69033213e3b546c08d99195636c461280eb12c227b4042903f20e638045fa80890c8210046ab8cdd1f1a436c65890d91da607dc2e0909f1daa36046d889af10da36ec5de8dd30d3a3f642a8834d2045374e84f8ed516b62d6486d8e95196213042258bf71aba2a2c3da8dd2a1b313fc6ec8d9521b236ec6a5831b15223e5c71d510ba05640c46a48d2d1c123b4c0fb85c11b29442621b910798763c02882cbfd14823bca881cabb1e014406614814715123f040ce82209ebf303c7794dbba1b636c45af8b59190243641d18ea518ae3f6484f8ed519761ed41a68bf31aba229c6dd4fd99f8e2a446ca8d4aa1bf355c87fc3a321b53b466cc868107aa34f46558b5f16b23b440fb8ed31c1243fc58c8b29040a2cbc6a4903b01d627b481f90df1f4543fe76881f71da638246cc868107aa34f484f8ed51b0242a48158d4917362e7c6da8ed103ee3b4c7048d9921521a041ea8d3d205635247138dcf173e2d8c87c909f1daa36046558bcf16be2d6457390ff19fe3e947ec8ed103ee3b4c7048d9921521a041ea8d3d205635247138dcf179e43fc67f8fa5135e2e7c5cd90311a5a427c76a8d81157a3a74143907f219e430a7ecccc71fb228c414390f101d627b40428d4d1f463d7c6ec4fd9935e2e7c5cd90cf21853a767048d990d020f5469e902b1a92389c6e78b9b16c6427c76a8d8119562f3c5af8b5915ce43c407589ed010a35347d18d931ebf34cc24783b71ebe353c74e8bf505c63f6287fced103ee3b4c7048d9921521a041ea8d3d205635247138dcf21f2427c76a8d8119562f3c5af8b5d21d228c414390f101d625845fe907321d63e8487ec4c11a6d43a64d78b9f1736433c87450fb973e2e6c70bd0f31b713b466cc90a90b8243e47048ed31da2362487790311b2a34b2768c5c11da2373c6cc90a919562f3c5768b5f15d62d646938e1702520a1c87880eb207e34cc58f848e9c2f17045f68ddb1b322f3c70b8b29040a2cbc87290169c2f349c6cc8bed20663524704909f1daa36048548cab1b622d6c5768b5f15d62d6476c8f531aae07a41db8eb91a66048481f854d112241cc86d8e95196213042258bf71aba2a2c3da8ab51cce21b42e784ff1eea37646ca8fc71132385a879d0f3199540c65e790f719a543be5f690f91c123b4c8198d27040a365485a90eea1f343e458c90311a9143e65e78cd31b2a34b487bcd5b149a417a87acd931bb243ce55e8cc6a1e328046a08f25149a3e92877cd491c1232ac5e78b5f16ba2d647928cff01d625845fe903f20e634cc4588f7f21d62fdc876c4c11b0d43ae52089931de543a68748a8b1f8943a686789af151603fc7e38cc71822303c66190e781823bcc5408f00a1872a2c44f8fc4a19f15441a690c5998e330a6e9cab51ccd405e80b8f24a1cb2fb48198d2719562d7c5ac80eb13da40fc70090df9a6643565fa8d4f076d42a684f8ed5162629845868b252152435418390df1a5a41fc85c894521ca34b45458e14a1cb36646ce8d8121ca2fe41ea8d3d1956427c76a8b5b16be2d647698e091a922a8454f8cc9205200a40758961010a1ed481f8d3b204a3574699844b0746374c45850e583ee17046ca50d5a1522c4c5918b2514c22fb45e78b7121aa389c6e78b0d178234b483f8fa514b2430286acca7216643548728a97161a29845898b711c4a354c6c48723218a2dbc6a48e091da607dc2e08d951a5a2f8408d8e54a1cb36646ce90e5147e433c86150e5a13e3b546c08a971626430c69690b90e4626bc866891b1ca943566ed907f204207dc6968ed317c238246a48d991aa636243918a8d21a1374e6ab8e90a1c73b4c69e8cab16be2d646b28d7b1a6635342a688911a7643645de4e15962638946ca85c103ee3b4c7048d4916de42fc85c89af1c4e373c5868bcf1f8e309479290c11f49437e5f68bcf16e240445e08be11e4a437c8088bf907aa34f46558bed01d625840428e1521c234ec0fb8a8b1bb5385684f8ed517da36c45af8b591c2a2fb45b88d531b1226bc8718b711aa636244d7814717f20f5469e8db116b62d7c5ac8ed31a76353469988b11aae374c252869d1d2232c471d8d4b1bc641fa6e9ced316e2354c6c4886d1a7a2d6c5ac8dd31d32130422583df1962) (q (ReplayFast.packedGroup 6 0x43566a58c231f8541d65b88d531b1226bc6dc8db116ba2d645fb90c3113e361c65d90751f7a1da45df8c27184634e45a48b91177a352c0ee8e3ca1531c8c54b8a3f02363aca88cc1932185405e5ae8b59202d344e84f8ed51da638246a49009028e40446648bf907aa34f46518cab08ea0d1c13387ad07fa38ec6ae8fa1207e40946988b49172232046894e318a9634c468d83a31f613b467688e3122322a147139119149a43946538bc11f4a34b458c8d9517f217041ea81f71a7a3b4c70490a916e2439488c8a4d194e3e9458c8a531da638246a48d991aa62fe41ea8b2f165228046558b6f12c215341a5863b1e4e35347d18bbd21aa2f32854cd3b21523b448729119149a329c7d28b1914a635246cc8bf9165e2ca45e08a011c62325c6558b6f217e443c7588f27115227b46af90d8950b294c84f8ed51b022dc48598a97147a438c39186b50e3227746c48f691aa636748648fc71f8a303c79780c101fe36aa561cf6914a62ff46128f2f1f8e2f4c5658ac2a21f2dc46a9909f1daa36046968edb135e443c5f38fc7177e2a145488d3118de270c88e510f982e309c6118bbd1a6222645a189c3221d407683a8fc6a23342a45e7905f1a5a44648548e311da2439484f8ed51b022f3c82f8d2d1db61c8c4d78a011baa42cc7698be91c1144660fb85c11b2942ae7128d291a912fa654b8a011baa2f3c67f8e5521a23e9458c891b0afa3f145f48d49217e2dba872ce271b9d38c671890e51a5a44560fb85c11b2938c684f8ed5215236048728d2d1db625146558bcf1da6382471890e51a5a41fc768909f1daa36046968edb1da64454859872321562a3487150ab9da242a47699115216636647138dcf140234a45b88d53179e33fc5b79119215538c634090f91c620f545188aa114a62a7c712901d1a7a28048158b2d16522cbc2c78d411b3a27b404280291f46409465d8bf518da1d0c6cf8b451f7538c67698e09213e3b548548ed11b0243945e78d49163238c47138dcf140244447138dcf213e3b547688d811a5a3b6c3918a4d1f4a329c8598a8d21c5444667f8dd51f4a42cc52a9111044144762aa910ea23705b476651198b1e42c46a08c6d010a2ef2855ce271b9e42ac7d250b19c4e373c5008bf907aa38246558bcf16be2d645968b29165e163c6a080eb13da02146a68fa3177a2fd464087430c82367c66e8d3321622ea45a28fbaa1632dc48588f20a22f185c7605115a15236647138dcf140234a45fc83d516e2354c7048cab16be2d646538dd5149a3e945968b29165e163c7938b6f01d627b40428d4d1f462ef45fa8c6d19022d1485887430c82367c66e8f211f762ea469951138a0e0e7444b9022a22334b476d872303f23952887cb5b16b2432c74c4e578e2639a272ace5514fa395a76dd09f1daa2dc46c490091aa636546cc85c103ee3b4c7048d4917362e7c6da50e5a13e3b548548ed11b0232ac5f68bcf16e240445e0905f2062329c58c8b2d16522cbc8598a3d21ca42a47688bc1194e42cc5e7905f0e462a3487150e589fe36246a98d991a92382476981f71bb6163c7928d9d17fa27b404290e51c0237646568bf518da3cbc3a189dd1b3e438c5428a9b1f760cec6ae50e3947a398a768ced116e2354c7138dcf1a522fe41ea8d3d1b1221b471290a919562f3c5768aeb1b72438c5ea8ccb198e3b6c6968d950b8207dc7698e091a92443c7688e251a522dc46a990a921c6332c6dc8bd5198e3b6c6968d950b8207dc7698e091a922dbc7688e251a522dc46a990a921c6332c6dc8bd5198e3b6c6968d950b8207dc7698e091a9236244d790bf2219443e83f90ff02520a1c5df8ed921e22dbc6ab80eb12c2353469d8d4f21b63e8465883cf151e2ad4691510d951637d607f8fc49a9f2c047698e0917f20f5469e8cab15da2d7c5758b590c6634cc458848f076e3dfc58f8d4f1bea2ca459784c117ea34ec1a58fa2a1cf2dc46a98db917aa331c6c489af184a2a2c5e94edb96e2354c6c489af1a522fe41ea8bcf20be40c4885812921fa30945458bd2a1fb2ff469e8cab17da2d7c5ae8a311bb607dc7698e0921f22dbc075896121d6353469d8fa10c6643f2871cb711da2354c6dc8d891a5238948548abd198e43bc8718bf907aa34f46c48cab17da2f3c5ae8b5921fe34b482f9031221636ec5948b2f025228c46ed81f71da63e847048b010d162e4487c88c516de19cc4f68d4f21b1438e5df8dd3156634b45f68bcf20be40c40948a311bb607dc7698e0921f22dbc0608c392089374e7138dcf17f20f546558bcf15da2bac6ca907f0b8204a414381f71dba43c47698f8d1c1235245b780eb13da02146a68fa3177a32044538c6d0c7a2fca86ccbf51f4543fe7138dcf17f20f5469e8cab179e2bb45758d9520fe1704094828703ee3b648788ed31aae38246a48b6f12c2021469d90ff177943be5458b711aa6389c6e78a011b1226bc5e790ef195a43647e38fc51822303c6128f0115023bcc67f8d41113e08147d250ef96e2354c6dc8d89135e34a47128bcf21de374c7138dcf140236244d78bf907aa2f3c5768aeb1da638246a48b6f0aa23f1c6088c0f184630948858d3121c63b6c10290e71a81374e0fb85c11b2a34b482f910b17fa30947e3855120ea2b2c5b78bbf1de635243458a411c122fda877cb711aa634a48778b6f1c4e) (ReplayFast.packedGroup 6 0x382476981f70b823652814d0bd179e437c82f8d2d213e3b546c08edb135e439467f8ed116323e946ce81932185436e339906599ce3afa85ed0e51402437c6ea8bbb179e417c6968ed1194632ac5ad8aed15d62d647128d291b2a43bc5fc85c121ce0f540fb8d411a7a3b4c09082051c123b646a48d5716de3a544818d3aa1bf2c4c5f68bcf21be366485e90df1b32427c76a8d81164a2c345898ed120ca0c1c6ce89030326436c5fc83d51a7a427c76a9009205226bc6128a8b1f8d436e6a490731c123b4c0fb85c121b6365469650bda17a2eec05e8ddb204242da870cc251e49436e0c98ed303ee170486d8d89135e365469690e0a1b7328c655909f1daa2f3c5af8b591782438479289af01d6021427f903f1bb234cc4588f7f1aae447486d85eb0746357286fcb1317f20f5469e8b251da2328c6558bed179e2dc45af8b5d16b238946a990df16e2354c6c489af161a2c4c7688bcf20ca0c1c88a81f70b8236546968bc117c2378c79250dfa17a2eec18380bd1bb641fc0fb8d2d1da62f047048f251a922dbc48180eb010a34ec69b8d4d177a17ac6998bbf21be22c288ace251da638246a48b6f03262dc46a98d89135e43945e791151b1226bc6128a8b1f8d445679290c31f4942963398ce71d81438664b8cab179e2f047928c2501d602148708fc6a17b329c5e08d2d19562dc45898b0d164a2c8485e8e2720fe373c33b8fa51e4e29646ca85c103ee3b4c7048d491b322dbc6a980eb13da02148528bbc97772f3c768906521662eec82f8d2d222a42c46cc868107aa34f48728a011776328c6558bcf1da6382487c8a311b3a20b448889770d8234ec6cb8d7b1a9240ac5948b2f0b1e35047c089ed011243626bdd09f1daa2d6c5ae8b6116c643ec80b8d5d0ce6185c6738ec2a16343945008bcf1776417c6968ca319562bb45b88aeb1c4a34a46a98d9517f241fc2e083d503ee34f47698e091a922dbc416891112ee1b0469d8d97177e185c6898d411f02021476c8bbd18da42c2689cbf907aa34f47d08b91168a2bb45b88aeb0b1e31ac76c8edd1b8e3dfc68a8ba3202e2ea47664bbb97762c845928b13194632ac5f68bcf16b62d7c5ac8ae71c4a344c5b88d531c4a2c4c5fc83d51a7a2c946518cab16b62d7c5ac8ed31c1235246bd891116dd35ee80b80b91aca35ec6998d4d16de20b436088911a762efc6328bbc9a2707dc2e08ddb1b2a19dc6968bc11e4a344c68f8b711aa6328c6558b5b16b220b436080eb13da02145df8bbd214a35b488e83a31a31347e5b790ab1c12447414180b91eba35946bd8d331a3e1eb4856907297772c945898ca319562fb45ad8b5915ce36645dd8d991c4e373c5898bf907aa2c945868ca319562f3c5af8b5d1da638246a48a5920423e9433b8f251b3a20b44888e44977707dc8198ddb1a9219dc7048d9d105a2444839911d05062eec05c4e4581d634da74dcd651d2142965898bf907aa2d7c5ac8e091a9a42947d14d1396e2354c7128ca319562d6c5af8b59030a099c4888bbf16de42ac8398f8111621bec6998d1f059a20cc5de8e0118da0cec1d18e911bce3a1c18a88a718fa3c82632c3a31d2141968728a0120ca329c6ea8bc1161a34b47d28a59218141965e7906520be3194689909f1daa36045e7906520be34b476d8cff1d36389c6898d990d020f5469e8ed1216639147d08ed31c122c646a48cc920ca43e42e0909f1daa36045e7905f1a5a3b6c4d78a971b3a20b44bb86c1032634ec6cb8d5d1f8e2e4460b8c23184a34c481d89c31ffd3a6e7698e091b321a041ea8d3d135e439484f8ed51b023e948158d4917362e7c86190cf1b3931960fb85c11b2a34b2718c9c31b0539164888d9c9a2741948598d131a5238945e7905f1a5a36542e081f71da638246a48bf907aa2dc46a98db9213e3b546c08edb135e2a5c7688ca316b62d745968b2f16562dbc4bb86c10326365c5df8fc51f8e3afc30b80ff075a309c4878cc717e22ef43d781051c892eee7ae8d65215b42b474a4d139a52325c5768aeb1ea607a47405065a1663b445f68b13164a41947698e0916262fe41ea8d3d164a389c8598a97213e3b546c08ed1194632ac5ad8b5f16b2344c7698b1317f20f5469e8b2521662a5c6178ed1194632ac5b88b5f16ba2d646cc8d531b1226bc5b7882d122225dc36081931a763e8469b8d97177e3f1c5dd8b491b0e22446cd8c1718462f841418e311779344e6a49011201234b411689af1b2a1704689909f1daa2c4c7698e091a9240244d790111a5a33248558bf907aa34f45928e27152e3b446518cab16be2d745ac8d9d105a24444bb86c1032634ec7d08d371b2e35747e38c651692361c4488d9b18460a0c71890249a2740ec6128fc71976344c69d8f8111620224699903f059a2ffc41990251d763e8c6448e9b05c63fec5f8506583ee40cc2e090651da22dc46cc8d531b2a362469689af17c244645b750659a9238248328a9719462dc46a98d951b1234b45f090a920e941966ca8d2d162635247048b2521663b446518cab179e2bb45af8b5d16b22b9c5e08be11b2a295c83290b31da224446ce506597ee227c6c380b91aca35ec6998d1f20ca2a5c7688ca3195636c45ad8b591b3a20b40c990731f8a3a54748831b138632c47cb90d4a0cb3c946128de317fe1ff47c79064a23b2d745ac8d8717ed))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0469d8fa11b2e360c5df4be99b322f3c82f8d2d1b2a17040fb8ed31c1243945b88d531b1226bc3918be89abf2e5c7e5510f9da642fc6cc8d2917f20f5469e8e2716e2354c6c490eb0822300469d8d4d119e443a886c0c117aa44346634d8393862e446c14ed1992e36646948aed15d63b445308f5303d23a02768cc971b3234a45768aeb1da22dbc85f8b711b32354c6c489af21ca357c5af8ca3217e2dc46cc8d531b1226bc7138db9152e1b0469b8fc71f8a2efc5de8c171836308c86180ff16922f846638d2d1a621ebc1498bf103ba43fa5afd0b3194e430c7d24ed19ea607a474050ff9d9233e484d4d5f96de366471290e51abe42cc6538bc11f4a430469650fd998e19e45ea4d5fa17e2dc46cc8d531b1226bc3918a971f8a246c72a4d37984e2f4c7e38cc7003e2f5286fcbed21be294c69b8d5f21fa347484f8ed51b02437c53090311a5a3b6c87f90fd0d020f546af8d3721be29845298ed1194632ac8728bcf16be2d747698e0921f235248558a3116c236741438e9d120643c46dd8e44a1ff07dc2e08d949a3b2c640948d1ca1fb357c69b90df14c2294c76890e5179e2dc46cc8d291aa62fe46dc83d51a7a2dbc87e8d2d21fe36546e9907f177e17046638129050e17ac0fb8abd21e23b4c7d08ccb01d6353a87eced121be298469b8d5f1b322dbc0588193120634a45fc83d51a7a2dc46a98d89028e29445278cab17da36c4818910b02522ff487e91051bb641fc7798ccb03ee2a0453e8d3b1f423c041108ddf1822419c6a54d5fa1be294c7688d5f205234b485e8d2d149a293c52990e515da33bc7d28ca71bfe35ec0fb85c11b2940a66af8d3721be29845298ed1194632ac5f68bcf178240c46538b1916522cbc6a48e091da607dc6ed858f1e4a40a46ce890313da41cc7008f8101122fd285ecb1921df3524752cd951f4738247d185c09af71a041ea8d3d19463b4c7048d492156367448889770d8235ec6cb5029949e33bc5768dff16e2354c6c48a8d205134766a48d1d1bb53e8e76981f69abf34dc86f8a61149a293c7688ca3195643945008aed16e22d7c5ac8cef1b3234a46a98bf91b120f5469e8b6f120602c46af8d2d1b2a41fc2e081f71da634ec7048df516522cbc2c78f81116202245fa8fa30d9224644f68bbd1a9a3c9c6408dff1d4a28f46018ef29beb3b4c6948bf907aa328c8728aed16e22bac6778fa51db2329c7c08dff1a2724444bb86c11b2e2efc30b8d129abf2dc46a98d890e46437c5288a4f15da33bc5e08ca71bfe28f454682210afa3aca69bcd3703ee17046af8d951a59357e6af8a8b21be294c6fa8d371a4e35247048bf703ee170476890ef1b3a240c8398193217a427c76a8d8114c2293c54e8cab1b6240c48858ddf17fa30946ca8d4b1f8e435c53c8e3b1c5e04f425e8ff1155630526afcd3703ee170486f8a531bea349c6a48ed121de367485e8a611946158c6d68d5f1b2a34b26afccab16b62d74818910b16522cbc59589ed1d7e38041328d5f17e934de86f8a531bea3b448778d9d120641cc0c9868107aa34f485e909f1daa36045308ca3195643945e78b5b16be2d745ac8ed31c12352458c8b6117362e7c6da89af1a6e303c5458fc69a6f43ac80b8d37017203ac6b290f102423a52877cdf5217a437c53090ef2156439c70490a7221537d685e90df14c23b445b88d991aa643bc6c48db917aa26bc6638b6f032602c46fa8c0f197d37d67798a7d1be942f684f8ed51b02437c5308a4f14a63b446518cab16b62bb45ae8b5919de42f488a90b703ee349c2e08d49216a37fc86c90731b3a064c05889770d823d7c6d684ff1b123b6c6ae8d2d0c2e40c45948b2f1d8609946b28d5f1d222fd41d18e010d92376286cced11206367285acca71b2a42d2858cd391d9942de84f8ed51b0229345278a5321ca2bb46778ed31c12352458c8b9b173e3e946da8ca71bfe36740c980b11ebd445685e90df149e2bb45b88cef1aa642ac6c48e091da607dc2e08d951a5a2f046538dff152e40a286acdb116b62d6474a8e91138632c486a5029947a1c8c5288a4f15da2b9c759857d194142f686f8ed116e236646948d5317f236241ea8d3d16de240c0c980b11ebe42cc6538bc11a5a36542e090bd21be2dc46cc8d531b123b445b7819301623d7c8598ca71782389c64b8a61194632ac8878eb11f02041a85ecd3b03ed3d7e4d78a97147a3d7c7e34bbb96e2354c6c487231a522fe41ea8ca316b62d741a382e11d662efc6cb8c85222d437e76890e514022f3c86f8dd5177642f48148d990d020f5469e9115216e408288aced121be43945008dd517762f3c82f8d2d217a40a46ce9115120640a46cc90730d020f5484f8ed5179e36046518cab21ca28045af8b5d16b243e46a48a3116322d845cf8d2721f60a1c7698d411d3a03ac0428abd1a9a34dc6638d330bd637640858d5d18da0cec6408f8d07463a1a88ace091da607dc2e08d94a16f04a48155029979e417c69690e514022dc47128d291aa636545fc8db91ba643fc83f85c107aa331c5df828703ee34f455e8d411da6332c7048d4916de17ac0758fa11a9f353c6a650bda1ca280486f8dd517762f3c82f8d2d1da2427c76a8d811db626bc85e8d990d020f5469e9029205608146a08d9d184a064c5458fc6a05340a485e8d99179e437c82f8d2d1a92) (ReplayFast.packedGroup 6 0x36247048723045a3b4c0fb85c11b2a34b45e08be114e23c92863d05f1a5a3e8c6ce4a719c0629c45468eb2a17b2c4c85e4bf597ea3b4c0fb85c11b2a3b446a790b3218e28fc86f8bcf1a5a2f0482f8be10cee295452b8f251b5e01847c78e03035208825faced11a9e42cc8638d83147e437c872909f1daa2f3c70490f91a5a360476d8723128a2fa46a48b1319fe36bc7d24be995422a7c0f04d839b0642ac6ce4d839c123b4c0fb85c11b3a437c5e78b711aa63624391822d1b2a34b45e0905f17c219dc6c150c79da2353c8598a3f213e3b548108a97218e36045f48d2d1db61c8c73150c79da2353c8598a3f1da2353c6ce90c721652fa684f8ed51b0228fc5f08be9219236bc6e590c297d328fc3918daea1f32f3c808905f16263522810cbed179e28c46ed902103ee3b4c7048d49162643e27d1d0ab1f4636526a7d0e51402329c6ea8bc116262c346968fa5217b29648774ed1a1be36c46928bcf16e236646948d531b1208b476890bd1a9e328c5f48bf521662eec5968b2f16562f342c78b6f12ee1b045df8df517f20f5469e8b5b16e22d747698fa11b2e3afc6778d9b0e9a243c6008d391a9a37943198f209beb07dc2e08d951a5a2f047928bfd217639fc6a58c17185a307c5de90291a192f365958b2f194636646948bf907aa34f45b88d531b120dec86f8bed179e2d6c5ae8ddb20fe07dc6968ed31f422f045b789770d82365c5df8ebf0c2e2d245c88cef0e9a243c6098c0f18022ff466e8d391a9a3c947248ecd179a32c465d8eab17792eee5f48ed1217a353c5fa90b3151a28f46518a61149a293c6cc8d2917f20f5469e8b711aa636245e78cd315da2bac6ad8ed91ea634b47bf8bc503d2365483f85c103ee3b4c80b8bbb195a34ec7798b6f1d0a37d460088cf1a992fd66518a4d1b3234a45fc83d51a7a2dc46a98d89045a389c86f90e514022d6c5ae8ca7216a2f047d285c1146234b45968b2f165607dc2c78b451da62dbc7938bfd217634c46348bf517fa36241168c691cfe30b460f90a517792fd65df865111c2365c75f81830e9a2f146cf8ce91f76405c6568ba91de6332c7738a811e0218f46198bbc9f03365c700c4831a7542ee6148e7ea14b40a45f84cef97222d6c5ae8b591b363afc656874d1de633a452188c497d3353c85e8ed117d242cc4888b6e97d329345b88d991aa636248728a01194e42d47d28a310b1e2dbc793910597fa43aa6a7d0bd16e236646a98d890e46353c51e8a8d1cc5353e85e8a4d1da236646948bf907aa34f45b88d531b1208b486f90e5140242cc65390b517823e942e08a31165a07dc2c78ed316de3c9c5fe90eb1f4239fc6e9cb711aa636245fe8b451a5a34a45fc83d51c4e36e46088c17185230b460f8d31177a2fc48148bbf1ba625145408a6915aa41146fe4dd39de632b418580c11a9a332c7f0cc81172a175c7f08d9f1f7540a65a2833b03ba344e7dd8cd7213542f67688d991a522fe41ea8d3d21be43945008bcf16b62dc45ae8b6f217a2c345978b2b20be375469690b31b2a41fc2e0858f03ee35047698d13194624444bb86c11f42365c5df8b451b36185c75f8b910e9a243c69c8de52051344e6cc8b711aa628ec6c450bd96de3b446cc8d2917f20f548728a01179e2bb45b88aeb217a2dbc7688d991a522fe41ea8b711aa62c946898ca31ba620b448889770d822efc53e8d2d17c22c946c4822d21be2f3c52a8a571a9e19dc88281f70b8236546968bc11e4a2fa47014dd39da2437c8728a012166329c5e08fa51a5a41fc33b8dd31e4d344e5918b251da236645b88d531b121c8c86f90e51402344c6538bc11f4a34b46ca907f0b8219dc0fb8f271da633bc85290ba99df295c52a8b711b32354c6c4822d21ca28045768ae71c0606a45eb4d139da236645b88d531b12437c8728bcf2166344c5468b711aa63624391867720fe34b48688be09a27344c6cc90b3151a2dc46a98d890e464342689cfa514763c9285ed0311ea633fc6ea8d2d03d242cc6ca907f1d0a17040fb8ed3217a328c68950bd9b3243947d28b711aa636243918a8d21a140a67668ba91e41377e2aa8da5a196369253ecd9520fe17040fb9105969234f47698fa1202e365c5c887690c2e34e47668de502da38aa6a7cb49151a34f46c4814717da36c46ed907f03ee3b4c69d8fa1202e365c5c887690c2e34e47248cb1074615545de8d4b18563f0a6e9cd9914ae29545b88d531b1208b48728a0115da2b9c70181a917ad39167dd8b95001a3dfc1004e9d94ea34de6098e7c96bf2d7c73f4a478352380a51dc22d0e462bb45738e551c0628ec2be8a471941428e8518be096bf30b45de4d839e4a39545388e02a1bb12d419d8e3ca14b2dc46a98d890e4634a45fc83d516b62d748688a9b1caa2efc642849b1b2e0d0c30b90a521b9357e0ee909aa21f380c5f4c1a904413b466cc8d2917f20f5469e8b711aa636244a289af1b72437c5ad8b5d192e3b445868b2f16562dbc85f8be9221a1b541d48f5f194614648598ca7216a2f042e081f71da6365c75f81830e9a3d846748cdd1e2a3ac4887901715162f2c7e28bbd15c22f346af8cc697d32dbc85f8ed1161a36646948bf907aa34f45b88d531b1226bc71390e514022f3c82f8dd51a5a42cc6ca8a970b823f1c0fb8c17184630947698d311a822fa4416891112ee)) (q (ReplayFast.packedGroup 6 0x294c7688d7b163235247048ed303ee170485a90b31b2a2cac5978b2d0b1e2b9c8104ac39e4a2ff45619021168a37946518a8d147a38245ad8b5d0e463bcc7598cad124e447486d8dac9bcb36246a98d9d12ee1b046d68d5d1d7e2e4430b874d121e34e46f28ecd02da3c82561cbfd20d6247c561875695cf328c5468e0917ee294c84f8ed51b622d6c5b88b5d16b236045738d891aa6367441689770d8241cc6d68d5d1d7e2d245c8861703061d344878f5919d234e44629079166632c42aa85d51a96323c61190d71c0d2b9e3918a8d147a2b9c7594a859a9e35ec5298ed1163235247048ed303ee17046ca8d2d17822fd485a90b3151a28f45fb8b2d21be427c76a8bcf16e22a1487190210e4627740308d81168a163c27f8d891f1e3c946a98bfd1b3a39fc797830b0182305c6168cad207e330c7f08dd89af743946a78a4d1f4a329c8598a8d179e334c6ad8d2d213e3b546c08edb0e46438c7688a531af607dc2e08d9495cf2944527857d0441353e5fa8ed10d020f5469e90df21ca280484f8ed517da2f3c5ad8b5d1a9e42cc5738b451b062c345978b2b0b1e417c6a08d2d1b023e8c76d8d9d128a28ec65189770d82443c5508a9f199240cc1d48d5d1da63e8465d8b911b2e3afc30b90b0a21f35ec0fb85c11b2928ee84f8ed51b0228ec76d4d83979e360c82f8d2d1da2439467f8fa50d020f5469e902b1a9e42cc8878d7b03ee17046ca50b1a162243a887cd2d213e3b546c08edb0e462a348684d8397ea2b9c64b8ed11a9e42cc34083d521be2c9433b8d831946443c6968fa31b3a25dc36090a3213e3b546648a7d1ab9428e6bd81f70b8236526c1cae70cee2c8c5928ed11a9e42cc5fa90df21ca2f3c6c190a31a5a42e485e8fa514763c92887cca3168a427c76a8bcf16e22f045f090f91e4a38245fb911d0ed234e48878d891aa636744bb86c11b5a35745c88de50c2e446c715510f94ae2954116910ea1472d1484f8ed51b6234945e78b5d16b22f045f090f921463c94704872300c23dc47698bf709fe3e3c04b8e0303ee29d429485c103c227ec6868d0f1b022b2c65d8c611c8a330a573ced11a9e42cc546868107aa437c8728a01213e3b545e78b5b16ba2b9c8108eb1194640a458c8b0d165e2cac713905f1a5a360476d822d028e26bc3c88e4f213e3b546c08edb128a3b447d18b2b165e328c34083d51a7a437c5f68b5b16ba2d646ce882d12ee1b047ae8aa1153e332481983a91aba3b4c69d84711b2e409475f867b07463a6c1324f5d9af607dc2e08d949c9f35046128fbd1ff602840c4891b17e236542e081f71da638246a48aa1154a380c8348d31201a2d0c1348c63146e393c6cb8ebf0306346c7ae909b20c63eda814ceb11da2353c859868107aa34f45768aeb20523ac46518ed120422fd434083d51a7a437c5928bfb164a3ac46518ed120422fd46a790b30d020f5469e90df213e3b5470290b91f4625146ce89770d8236542e081f71da635ec7d090171b2e2a8454f8cc90ed20ea46ae8d3914e138166518a8d213e3b54696901117c243e47048bf7223a19cc05c876919ce3d446b28d391c0a328c7048a8d20e938166ce8d81105a25dc36090731b5a38140a389af21aa430c33d834d08e215448114e059b1243246ae90c316922e4430b831b1c0a3b347cb8bb31d4a43525fdcbfb1a5a42f485085c103ee405c1418f611d0540a68158e811af6159c6938f1897f72f3c5e08be11e4a295452b8de30ffa3e3c8874a71997629c283bcb9120ed3a964e88e4094e3185c5a48b911d993ac67689021213e3b545e78eb1161a417c6968d811f462f3c586905f1a5a3b6c4a28b1921be367481c8d491c123b4c0fb85c11b293ac67688d4f21662a34872909f1daa2f3c7588ed120422c4c76890df14e242e47d189451b3a40e46a48ea49d63417c67f8d2d1f4a360476d872321a129c66a790b3151a427c76a8b711a5a2f845388d891aa636746c090c921860c6c6fd90d094e342cc08d87231ca92fd676890df1b6234945e78b5b16e22d745fa8a5314e22c645978b2b1a92382476981f70b8242d46ca90b31a5a2f04758858f1e4a2ff45fd8ca31222040c0c282671b3a36b45df90731aa63afc5a98d89030608b468d90bb1cfe352c60b8c1f0aaa426c6864bfb97ea294c7688a71163235247048ed303ee170485a90b3179e36546968bc11d62163c7928bfd165a290486f909f1daa36c46928b711b022fec27f8d891aa636744c98ef91e5e3e3c4ee90bb1cfe438c6a58c17185a307c54d8dd91a1a40a46ae4bfb8e462a348714eb194e22fd45298ed1163235247048ed303ee170453090b521662cac5978b5b16ba40845428a971946244408182671b5a41cc75f818304ca3d846b28eb11c123b4c0fb85c11b2a29045b88d9d1aa636240a390d517f642a660087751de529c65fa8a4d1da243945e78cd31f4a356c6538d2d21663e8c53889111b3929c65268bcf19a6356c696909f1daa360476d8723151a438a863c57d1bd52fd676890df213e3b545e78d4f21662fd458c8b0d20be34b46c08fa31db625146ce891117d235247048ed303ee17046ca4bf59da2353c8598bcf17ea24448638ed11a9e42cc5fa891114e23e8c6ce4a7196e229c469690a917c129c66c48d531b39431e81090c7122228fc86f8bcf16e219dc6ce8d532156) (ReplayFast.packedGroup 6 0x365252dd09f1daa360476d89af0d020f5469e90e520563e9452d909f1daa36045cd8b9f219e430a52dcd491c123b4c0fb85c11b2940b684f8ed5069a1ed42a8902c97c32f3c6a790e514023b4467f8be11f4a08146a08c251c4e2c645aa8bf520be34b47d18d9d213e3b546c08edb128a26bc0a3868107aa34f486f8a8b1ff62f4c7e38cbb08e215446ca8bf12046170463381f71da638246a48a5b14ba40e4651907d19462d54696909f1daa360476d9101082234c46ef8d3aa0fb3e845c88df90ed234e471e8cb103ba3f0c6984ddf8d3a377a5f0cbcf1a9e417c696909f1daa360476d89af21ca28045f08a8b1da204845aa8bf5179e353c82f8d2d1f4636745318d2d213e3b546c08edb135e2bb4575889f21863ef41a684710aa2305c61190231c4e34c40ee8fb30dfa35dc78c907d21552f866f18d40a1572e7c86750efa1f643ba6a7cbf50d020f5469e8ed121be439484f8ed5179e2c4c5868b2516460c1c05e90211a9e2a2c5a390ab1b3a36045f08d2d217242f44d789451f4a42848668f250b8203fc61281f71f8e3b4c7d08cbb0f6a11c42a88e092046352466490391aba328c6fc8b910ce61da46738d39222e38f46cb83a31c012f865fa8ed1060e02f48108bcf17822f847928de30ffa3e3c5d150f999c6391a855cbcf16e2354c8558d891c1226bc76981f70b8236548508d2d1bc62f047924d4f97ea3b4405e9021060e2c4c84f8ed51a9e43e42f58411194640446968da51aba3324877501197ea3b4405e9021060e2f3c5e08be11e4a378c3fe8f8f174536965aa8bcf21ca2c3469690bd1f4a3c9461290b9135e427c76a8d811c4e2c4c34083d51a7a2a2c7fd8fc717a6428423885510b82408c0fb8bf11da634ec6338e090746352452d8a5d220234c434e8da4a1f3353c5fa8b1321be43e469690b9128a2fa46a48e091da607dc2e08d94a1f3427c76a8d811a9e2fd476880bd20420c1c86f8be121f2382476981f70b82404474e90c8a0232f3c5e08f25184a2f848088e2514ee3f1c7e489fb14fe11f453980fb0c961ef46d58f8f0cf234dc6854e25827a3da432589fb0daa18bc33c8daa9d3b3b446ca8bcf060e34b45e08f25135e02f46f190209a9f2fd476880bd20420c1c5e78b711b3a354c8558d891c1226bc76981f70b8236546968bc117c2378c7924bf59da243945008bcf16e236646948d5317f236241ea89af1a7a2fd46a78e9d17ea2dc46cc8d531b1226bc7128ed121ca2f3c58680bd16de2f1483f90bf151643047e38fa521c12f165fa8d9916e2354c6c4822d179e34b45e08be117463c9274ed05f19fe35046968d950b8207dc74e8d991a5a36542e081f71da6328c6948bf907aa2dc46a98d89135e3b445b785eb0ac62efc6cb8bc5025241fc85f8c2515163f1a5e2caed15d63b645e291169d3b3e845b78e9d025235ec83f4e9d9da22c046518b711aa636244a2822d1a52437c8728aed15d62d745ac8ed91f4a3dfc6c388c51bf232b45438b95177e332c47090450752304474e511796b62d7404d911694ef2f3c5e08be11e4a29dc6128fc89747295c52a90df1c0606a41104d4f97ea36646948bf907aa34f45b88d531b1226bc76890e514022f3c6a78ba317ea366476880bd14ea34b483f8a8b1c2929d67688b6f017a353c5fa8d991a522fe41ea8d3d16e2354c6c4886d128a26bc6dc90df17da2f3c5e08be11e4a378c6ed81f71da63e8453a8ed116de2c8c5928c75168e36646948bf907aa2dc46a990df16b62d74670868b17220a0c339876919ce2fdc65782c121fa365a5fbcd391b1225140f089fb159632ec6658d511d9a316c3638f6494eb2efc53a8ed116de2c945b88d991aa636244a28db921be2d6c5ae8b5901361af46c3867319ce3afc7608caf10b227ec2838cc694eb2a3c53a8d969747417c67f8d411a5a36542e081f71da63e845d1812920fe35ec5b74ba39da22c045b88d991aa6362443689451a522fe41ea8db921be43945ad8aed15d62d745ac8ed91dba3e947bf8bc516de37e45df8a8f14ea365c04d86bd1d82231442c8b95174535ee85f909d951630947e34df996022d745ac868b1bf129d6160871313f637dc2838dfca1fb026c75f4d4f97ea2dc46cc8d531b1225144d78db91da2437c8728a01179e353c586812920be35045b78d2d20fe309485f89fb0daa3f2433c8ae11bf9353e5fa8b711b32354c6c48945045a36e46948ed121be43945008bcf15da2bac6a780bd20be33fc6a08edd16de34b47d290fd1b2a17040fb8ed314ea32ec5b88d991aa636e46568679213a2f546658c5d198e35442838b8f177d29d60f08a751c05353e5fa8b711b32354c6c489af21ca28045e78d4f17ea36646bd907f151638526bdcb6f16422c945fa8b711b32354c6c48945045a36e486f8bed179e34b45e08be11e4a43f485f8ddb03ee3b4c84e81e114ea380a6a7d05f19fe35046968fa51bc641fa84eccbb1b3234a45fc83d516e2354c6dc8679095e2f546658d4d198e320c84e850702162efc5c78d5097eb2dc46cc8d531b1226bc76890e5179e322c1838287040a442c5b78cff1a5a3e9483f90bf218543f64fd86d50c5e43f2768d0df213e3b545e78b5b16e22d747688bf51a9e294c6bd8b19165e2cac6a48e091da62fdc0fb85c1216a36548598d2d147a2a345e08a8519462b0c5428bf51a9e))) (q (q (ReplayFast.packedGroup 6 0x3f1c7e28c11181e03fc70d8ef51b563bde55d8f089ed31c644ee8f691e5e303c7e3504b8c1a29046088c0f20963bda885cc251f7943a63ba8c011e5d336666c8fb69c9b0b0438980ad1c99358e27f81db106a358a767cabb1d9d353e6178723135e397448d87d51a9d40f655d903ca03336e41a6855120312bae619903096b336e40b6808721e52d766dc863d0bae43ca85dc7a1198d2f3e3d089fa9f0334f47c08ed29b3b32b40144fa38b2e3a42877cb8f1f9331f47f64bf58fc23972810c679157627c46198f009db730cc76d50e581fe331a768ced11a1942a652090a89db71b2c7804bed90da051c691826f1fad36667de891b1d65353e7de8c0d1df93b467178d4aa1bf2a3408d8eb29af335e47d9509fa13e3b5486f8ed11a9e29846cc8bed1a5a360476d822d21ca40845fa8bfd1cfe353c5f68d2d213e3b546c08edb1f92294c6cc90ef1aba3e8c76890e5204236745e78c11206229845fa8c1f185a389c86f822d17fa42ec6988c6921d62d444a2868107aa34f45ae8b591b2a2fc42e0825d04d207dc7698fa11c1235245b08b9b173e330c6c98cc715d6361c1418d1b1b3e3d6c84d8fbb0b66380c6448c9295d7328c35e89fb15db1e846cb4bcf9b2a17040fb8ed31c1235245cd8b9f2071439684f8ed51a9e2fb46968d811db608b486f90e517fa41aa872cd4f14a636645f68d2d1f4629848728bcf1b3a36542e081f71da638246a48b1921e23b440908d4f14a636647138bed1a5a427c76a8d811db626bc7e490ef1aba2f9c6118d31168e306c5308aed15d62fc41348bdb0dfa43a478c503181822acc7804bed9b323f246a78a6114a63b4486f8bed2062442c68e8bfd184a2dc4816909d0ffa3e3c8354b7196e236746628bbe9b33353c86f8b711b32354c6c4822d217e2ff473f8d991f922dc45df8d531b7236244d790ab151e42fc80e8db120fe389c86f822d1a9e2ff485d8a4d179e334c76881291ab634c46348a611a522bac5768ed91aee2fe41ea8d3d1b2a17040fb8fa11da62dbc5a38c2d183e2ef45f8825d2136374c44c84fb1a752d6e2608e469b63353c5308d991da23f245b88bbf1aa636e46c489af21562a3c85f901d16de437c1168bfd21762d1c6948bf907aa34f45f68db116b62d746968d4b20622cbc59581291bb607dc7698fa1160237f4651865109f6365c69d8ebf0d3a43e26feced11b3234a45fc83d51a7a42ac7e48b71177e354c6dc8d89135e2a3c85f901d17da04a46ed81f71f422c047698b2b165e353c5b78dfd128a437c5ad8b5d16b227ec36a8cad01822f546658cc7172a1e841008d970ce61af483250f9a1f2060a6fec507073a37f280ecc25203942fe7e48b711b322efc5478d531b1226bc6dc8d4f14c23b448858bf51a5a2dbc83f90bf17ce44347e28c11181e03fc7798cc7150241145ea50ab96e236646a98d891a9e42ac5fe90eb16dd42ae8558d2d16e236646a98d89135e3f245df8d4f14c23b445fa8b6f20fe43ac6078be6a1572dc46cc8d531b12353c5308ed122162ff48758b6e9f93353c5268a531da2437c84f8ed5179e334c5f68fc91c4e42ac5fe91171b023b6c11690bb163e2fac88b909f1daa360476d822d1a9e42ac5fe90df184a37825f5d0211a3a356c6988c4f18d22fac6f98c2d1cfd2fae5ab868107aa34f45aa8b5d16b22fac7048d4916c2349c7d08b010d162e446fc8cf70ed233942808fba97d73b4c5f54b1f9a9e42ac5fe9117213e3b546c08edb1f923e8c8758d9ca22f353c8558bfd1f923b445308a5321be427c76a8bed16e234b48188d1d222e353c5298fc914c234b481890ab17da3b4468e8bfd21be08b483551179b12354c6ce8d81219242743fe8f8f20d542ae6a78a531f92389c5308ed1213e3b548858bf51a5a40846c08fa31db636744d790ab222e353c7e48a611da2442c6968bf52042427c76a8d811f4636748558edb135e43ac6078a8b1f8d445e5458fc71836308c698868107aa34f48728bcf1b2a2fc42e0826903ee3b4c7d08e091bf235241418b191a3637a487850ab94a636542e081f71da638246a48b9b21553f266a78a611da2437c5768b7115d636646948d5317f236241ea822d1a7a2dbc7e48bfd21d6445c6ca85c103ee3e846fc8283163e04a4835907ea22f2dbc5b88d991aa636246a78fc917fa43ac86f822d217634a45fc83d51a7a26bc7688b5514c236c46928bed1a5a352c8188129222e3b446a78a611a5a40c409490df16e236646a98d89045a3f245fe90bb1b62352c5b790eb1a522fe41ea8d3d16aa2fb465d90bf1bb607dc7d0868b172237e43b48d391c7a07745af5117a13a376c51881f71f4237e41418d1b1cfe305c6168c1f177a357c6864fc996de36646948bf907aa34f45b88d531b1225144d78db91a9e298476890df221634b46ca85c103ee3b4c5fa907f217e443436a83a9194614646cb8fc91f42445c6c88df89f9326bc8758c13181e3f1c7e48a7f15c23b3c6fe4bf5a1ca2f3c094828721e1353e84f8ed5179e353c82f8d2d17ea3b445f090210252437c6c08edb21ca33fc7d28a01050e296c6a0507d98663aaa81cc507073a43126f9c08702da0cec87a4a5b94ae29541168a4704412f865fa8bcf1a9e417c6968fa31b3a427c76a8d811db626bc67f8ed121ca28045f08a5b163208146a08c25205a3f1c54c8d5d1be6) (ReplayFast.packedGroup 6 0x34341348a731ef233ac6d24f6b99822ba46fa8d3d1ed6277c82890e11b86350c69285c11df63ed46214efb9a8617042be8a8d1df62f6431a8bfd1bd629dc7c780609df7356c6ca8d2c9f373e6c1c74fb59b8634946ca8fb51a953dae64e8cc115d22a346fa8d3d149a151c08d89df20a243840d4904116be350c6ed8d250b8236546a58fb5183e1f045018f6b083617dc79d8f3f1e9239646fd8bc9136643442c58fd29ed7380c85e8c091d1a1a6c7b58efb0e7603ba77dcdfb1cb6010c77d90df21a20f8453d858b093e075c56e8fcc9f6b2d1468682691f6937d669e8df51a7a414c69e8ae1204e2b846698d3d2036350c2e08ef1028e36342e98c8d193a35245268d951a5a417c5888b0f1b0a3e7452a8f67123e1c6446e8f3f13be28b45e082fb033a06a46538e031dde3ff44f68fd312ee395280dcd3d203640447168a551979414e6a185c1215e3c947918cc120a62f347784df59bea34f475d8d3d19a6406c52d8a4d204e33bc46e81431ece1c6448f8d430b823654696905f16222c3c6c28d7f1a7629545448f33215e0bec0ce81a91e92329c6ff854721a2142c5234cef94aa40447168cbc9beb3c8c6a185c1215e37d47928cc120a629348024df59ab636546964ebb99822ba475d8df513be43845ec8d430b823bc26faccc11d76046c2a38cc11512277c82890e1202206740d4904111ba3d9c6bf8f490e32247c69d90d10a16380a5e6ca4d1b2a34b45e09004a04f294452b9027201d310e67e8d431bb53a5674c88e91d253bc66ad8d951a59406e6ad8d2d1a86406a570ccc115c22ba475d8ef120224142746c7c11d193aee74e90509de3414c7b38f971de2247c38c8ae9191a3b4c6148a891922046c86889df20a2328c87081a9033a3aec7018eef17fe32ac64d8d4d056a3a5421f8f611d093a5674a8c431ef222a47424ae1999e341c6bf8a5b1bc2361282dc2c50492416a884cabb221142e627f90b91bb22e5c5704bbb9bb230dc66190b9086e3bda752cfbb0f563b2285dc563128a32ec85d8df2946f10444b08e03146e39d2581c09b160542ee81089fb2176330a5d9cc25135e2a2c6f18fa519fe256c6dd8bd3218943fe63190fea1ab18bc6d5508198364202709ca3f1c2541d63d78db4a1f318bc87c50df8a8e437a718cc6f1c6137e660d8df894e333e4724501799fa2f7a681cd031e45329621b8ca49c0b05b46ae4b0b8d9a3a1a681cd031b7d35266a48e091da6333c6838d8516163782735c2391cd52fee55c8efca0c72a2c53f510f8982443a74dc9f512463c7a7aeca891846227c7de4e4f96f63922814cd0d1a493ac655a8e57951e395a722c59719023a825faca8d02062fd2859cde11b092d8e5b38b6321653dce46e8f731b62173c734511b9bc2289a77fceff1c5719e477b510f9c8e00446718ceb1a2206348874a7d956a17ac7344ff5815a0b0472c4fb59c0233ac5394d3598de313c68d8d3518be3ed474f88131fe9428e1a685511b5542c6231891903c1443e0118ee29477244472e4d83951a227c7f0c4691f792c2e6bf8a5a9d531bf46758b8b1dd53a8e7518ea90bb62c2a81fcd7f14b5438e2348dae9b5b2a3c6da886d207213ec6d6511d905a41cc73190d1147a416a729ca8d1cce34245408e529d9b447476650738f4e1ce482d50db951a36d443686c1207236b65588e669bcb30746f2511d9b8a3eea6f2c92f1c0d2b9e12482c520e12b0e23483f520e12a163d387391e6942ce30b8b02a16b2e447edc4411c9134765468ca3028a13dc6ae8d970fc21c4c68e4f4f9a1a343c7a78dbd1fb543f6073807f20b52fde5ca8f1a9ff739fc4a68eba9bf30eb46fc8ffa94eb2c2c7504d498d020f5469e8ce11a922c6c58e8d851bc229d46a185c09bc337845158d0499c3401c6968d951a86170253accd314ea294c5268d951a9234b458c8d5a9c2b2a247e14b6f95122dba53acd7b1a9229646ca8d2d201d35ee5898d2f20bd43068709083162e2c5486050e196222c3c860cde1144d2f162f68e009b331c8c4d78d989a6f20b473181e11ee2025a807d00f19a541ae7c7906a94e722a47424cd99602130434e8cd91c8d29de60f836d1d753a768088f670e322a248634da598824052700cc691c0128be4f48a2e9b1b13fc6c65011951230a48334e6f983e0db47374e019c0240525d1cfb71c030c047d850cd99f23ec27edce371afa02a47ed50a19ece247c73f50bd983e14a475d50b99986007c6ec4be1949a35fc5f04ddf905a43427f5cc071fd540765c8901ca08341045af51019a062d7a52dccd3208236fa5f0cd031b852e2e5c58b851e3532864ef8ca095c3062c6c54a7f98363fea6c8cf73098528be1788a2e96bf36fc5ec4cf79f7a37e63818fbe9bc3414c6824ae9a0a62ba281acd0320692fae646909e9ca714147294b1f8fb6445e55c8fe6a21b3e54755506590363eca5eacab920912b5e6f88ad71a1143e64b98e589d7f30c477e4dfd98522a5420e8fc2965730b41bd822d13060ff47558c131cfd2cbe6148fc09ba72a540518fc296df30ac3ac8fc29b63141c1ce8daaa03b05142aa8e3ca157141c1e78e68a17f18ec48e89fa998b2a7c552824ca05b30346058efca20f36248838cca96e3303407f81091c222b3c6d54d1d9cd22a0472e4d5f9692349460b8c271836308c6ec8d0d1abe352a77aca411516)) (q (ReplayFast.packedGroup 6 0x43c46988c7320c9349e55c8e5b054e11446938b1d163634ec6808d590b8230f42578a171496411c6bd90029caf34a46a48da91f3e35546588d811cb6349c5cf8b9b084243d455c8e569d8b355477e8c7b1a5235246c08da91cb6349c5cf8b9b1f3e2ae47628cb10eba108472b90f49d8b35246948da91f3e3bf42208d291a9236a47cf8efd16aa31ec7628d551b9e352469485d31f3a2a9c6d48f9f1dfa2d5463d8d811cb626bc5cf8b9b163a2c6c58c8b131bfa3b247248cbb167e2e4474982f1116a3c5c5138d71062a37841938a7318f234b474b8d95065e17048788d4321fa3d646ac8bc320fe03ac85d4e939dfa2d5463d8b1d16363a4c78b8d71062a0c9c63c8e909d8b277c6aa8dcf1a9234a42e98f9d1b02396c4a28b1d16362c645898f17144e1bf42c684b11bc23b245398cbb1a5a36542e08d431a02356449e84110a9a12bc76286d51be6416c83f4e57986a3f9c7228a171cad3a4e2e387c31d26336c7234dfd963a2c6c18288c71ec635946fe4e579ab234ea6d2cc6f1f653f3672d8b9f1736247481090c49dfb355477e8d291a9243ec6ae8d811cb621b42e98d27173e2e6c5588fcd1b4a328c35e8f9d2072395c6aa8b9b173e36040898dac9caf34ec72b8bc29b4b2c7458d8da51aaa43ec6ae8ab11dfa31ec72d8b1d163635647da8d551f9a3bf458090ed21f635746688b1d1636125c0898d010b8236546968d4b14e62d346388fab1a0a289c699824519d600443e18e469f6b2f1c8244da59a8617046ca8d2d14e63eac6828d84978f2f1c4ef8f7b01713f366aa8e271a5235246d48f9f21f635745588efd21da31ec72d8b1d163613042fd89df1e2e289c7bd86fd1bc202e45398d2d1b2a17046a18d59187a2f1c7f384971bbf34c45a68c710d3a3eca5e3cb6716c2326450b8d869baf31c46eb4dfd8b8e0bc47494efd9a5235242e98f9d1aaa43ec6ae8ab118f62c7458d8e4f0b8236546968a731f5634146c24e4f9aaa2e6c5cf8d8120722a3c72d886d1a86312c6ac85eb221242ac86250ed9aaa36045cf8b9b21ea38646aa8b9f1736360487a90fb1aba31ec72d8b6716c22c7458d89df144e3dec6f080b914e634b46ca85c11a8635648268c9910c6285c8768d009c33355487d8d5d151e360472d886d173e2e6c6028ab1186a413445b8e191c9e2a3c72d886d163a2c6c61886cb1e02398442b82eb18963bf42e08a691af642ca727ccc3198e3a862fa83cf1cc1386645b8ab1151e396c4368b9f1736388470c90c498f7277c63d4d3399a232c424b81131a0217046ca8d4b169a2bba5b2cb1916262d946aa8d81173e2e6c58c8b1300fe039c5ec8d5b1a5a36542e08d01022636b25b2d0571a5a36542e08d01022639625f9cbf316ee3a1a72ccd551b022e7c5cd8dac98f7373c6aa8e2718f634a46a48da91f3e39646c090fb1cb6051c5cf8b9b16ca2d8458e8b1b16322c4c78b8a27187e3dec37e858d0a62378445880b914e634cc6968c991b2a1704680911721ea32047508c57189243c47278d5d1bfa34c45a689231f622e047534e4f88422d543458b911c9e3a9a88bcd551602396c5b38b61186a41343ed8d5d222e1a2c5c8858898f72a9c72c8b6516c22c7458d89df187e35c4458832718f634ca722c1ad222d3f6e6a18d0109062f0a599cd551b0237cc72d8b9f17363404625863b21753e367dd83991f6134e66398e869eb3058484e4cdf96ce2d8458087ec9cb335546948d491b0243ec72d886d0ba6349c5cf8b9b1f3a396465184c107be112c6ae9039151e2ac473390ab1cd22aac663871319862f0c78086791f4139667138dcf1a9234a42e98f9d1b52396c1168ba1173e2e6c5b28b61163a2c6c58c8b131cb235542e38d491a5236a45d08b9f1736337c64c8b470f8641bc7cf90fb05e227a481a8e93087e0c540648f5919c63d8466e8d391f1a391c5998b3f1fb62d945b08b19162632047228c5718923a1c7538eb90f0a28aa7edd0f5209a3f6c6ae4e599e2e289c61f8ed70dfa163429884b11bc222c46998c99129e2dcc5a3906f206a29cc6968d951d8a170487a8d431902391469e8c57180631248478ea721e234c424290fd18523fec6a34ec59aaa389c87d8e5b173e2e6c65c8c35209a35742208ec91c923b145438fe705e634c4634908e94e7334c58c8b1321ed396e6aa8b9f173636d46c04a2b96f61752826cab1186a413281acd5521f62e7c5cd8cb10bf61d7487a8d5d186a2ac47f34cdf9a9236a46948cdf05e23e7a758c8a51d61337e5b28b6119be34ca819ca8905e63792846cb4521192ba66608ae89dab334c6218d251b7d2f8671a8d530ba5383e52b8a550f8242f46048e6f1c1d2bfe5808aff1f422f846bf90409c17333c6838a271bc235fc52d4d55878e35545b68e0b1daa35247cf8da89aab382c76a8d491aaa36a25f2cb191b9e2c4c82a4e099402373e7138dce9c17382c7048ed317ca40cc81a4fab9452277c5158faa9ed737d469e8cc115d23dac72d89df20a2438477d8dc31a8634942e08c431b8634946ca8a731a953d166678d072165396e7b58cc115d22a346fa8d3d149a151c08d89df20a243840d4904116be350c6ed8d7f1a4a170469d8d951a9629cc3e08a031cb6106c2fb8f3b1e8a3d2472c8dfb11d6134c5e38ddf1f99396e85e8e03181239bc34d8dfb1cb6142c8684a73968a) (q (ReplayFast.packedGroup 6 0x2c6c6828d849db72acc76d4b659aaa36045cf8b9b16ca373c70c8c7b1a5235246d48e5b028e2c7458d8b191626277c6c28be51e2e3784549853114e634b48788dcf16362c746c28de114e634b46ca85c11a5231ec5f28a931a92396c39185d316322c4c88e8b1b163a36146f08a731a5a277c6398d4918f62f94839905b16162fc472d81471c5d4476680911d1f3943c68788c2920b63f0c7cf8cb11bce1f2c7178bf096cb43d45448b649c9f09747dd4de59512379282dcd551b9e29cc6968a931a5243ec72d89af0ba62c645898cbb20b634a42e9849717423e7282dcd5d067641fc7ce905b1f8d2e866aa8d81173e2e6c86d50739aaa2c6c58e8d851bc229cc6968c7b17ca277c6948d491b0243ec2e98b9f173630746118bf120fe41cc6aa8b1d16363c5c2988ed721f62e8465884971c9e3572839d07316362c744ef8f170a623b5c6a48da917423bf472750739aba436c7ce4b0b963a2c6c78b85311dae2e845e38b7318fe2c2a5e3c7cb0bf6379a727c33b1d0e379c63f87cb16e538666aa8d81173e2e6c70c90f51c9e2f1c6e78c7b1a92396c3918d290ba62c645898c2920e634b46ca85c11ff643c433d8f9d1a022f94549911c9ff72c7458d8fab1a0a3612839cb1d163629cc7d58d051b092f1e7138d31163a29cc7d58b1b1a0a3612727ce4f178e396c0a38a891f852f1e7138b1d163634c45398fab1a0a3612727cd291a92174c7ce8c7b17ca393c6aa8e27173e2e6c6c08e1921ea2c7458d8d2d1a6236542e08d431a7a198468085970cf61aa46ac8d47178e373c72d822d16322c4c83990f117fe3fea5e3cfab1a0a36125f2cbe5163a2c6c4ef90359ffa3612727cb1d14e63eac58d8d051b0938667138c7b17ca2c7458d89df1b0a37847fe8a731a622a4c5b2cc2b1cb6051c1798fc298f72c7458d8c7b1a5a29cc7d58d051b092d9e6d482751f3d3b163898bc298f7355463d8d291a92360487d85d3173e2e6c6ca85c11d8a35745b38c4b156a2d940898d011c3243d42cb8e4e96cb35546948d4921f63b146ae8d950b822d9c6c085d3173e2e6c5b290391f39393e7278f9c96cb35546948d4921f635746258ab5151e396c43685d31cce17ac7ce4b679aaa34a46ca85c11a862d9c5b28d591a9243ec7628d5d1b0236a472d8b9f17362ac461e8f9f16c2340481a8b1d16362f1a81ad04d1fce40d487a849713be389c58e8b1b1e2e289c37e8de11bbe29ca5b0cc3d1562218c0898fe696cf35546948d4921f63b146ae8d950b8236042e98b9f173613047ce8d01022636b25b2cd291a92174c7ce8d5516ca43ec7628d5d18f632ac6c08e5b06f621b45cf8b9b16ce2d8458e8b1b20722b5c6aa90fb1d8a35746ca85c118f6165c68081131cb12b5e87a89df1ef602e46c385eb2042330c45b8ad7198d2d966aa8d291a9243ec7628d5d1b2a17046a18d3d18f632ac6c08e5b128a174c5cf8b9b193205446808ab1209a044c87a8fe7026623fc61c8f9d1a8e330c81c84fb198e03845b289fa9d8b34a46a485d31f3a355458d8b1d13be3dec05c8ec50d162e4466f8b0116ce2d842c48a271bc23c5c2c68ed716aa36542e08d4318f632ac6c08b9f17363f346aa8dcf172236542e08d43195635246c08da917422c645898cb91dfa38f47248cbb1be641fc82d8ca91ab201cc2208b729f9b43d47e691171ab232346545117993231ec87d8151222e3402654cdcf1cb625145cf8b9b16322c4c25791092152330c67f8cc720da3e92762cd551b9e2c6c58e89df144e37846948f170e9a36542e08d431a7a31ec6558d491b02396c4a285d3173e2e6c58c8b1318963b146548bc31f3a292c2b18d2721ea165c33d86a91ab243c46a384af21fa22040f04a4b9aaa373c6ca85c11a02350c58e8b1b13be3c5c3a68ec519522f0c6258a271bc216343778b5518f635246c08da91cb62e7c5cd8b191626292c2088d3d1956396c4a28b9f17363f348108cc3198e1e8472b8e091b9e10446558e5b128a1e4458c8b13026e1e842ad90bf132643f47354e579cae156a525d0f51dfa292c09990f121fa2ecc83f8b3318da3a92693cdcf0ac632ac72d8945173e2e6c58c8b131f9a40846618cc70f4227ec2ad90fd095e43c44678d589caf12bc6ac4ca981362d8a762cd551c12373c6948d950b82312c58d8b1d13be289c6f08d431a7a31ec6558d491b02396c4a287910ba62e7c5cd8b191626328c22585af1f3a34045e18ec51aaa373c6948d950b82350c2d78bc3089634046a485d31f3a328c6258b1b163a277c5138de11e2e14c469e8c7b195636046d48e5b128a188c5cf8b9b16322c4c77e8a4b026623fc64090f11a8e43f45d98881047227ec83f81e1197631b44c98e8919fe32dc7d2885f19513b1687a8fcd2042330c66381370f42156c85f84af132643f46ac8e6b99fe35047d28171015a39ac6a34a4b9a9236a477e8b551496356277ecd2908423e7a63dcc7b1dfa2d9c5b08b1d16363b14580868b1722162414189df1ec53b1663d8c4b0b82365458e8d2d14e63eac58d8d051b0931ee77e8b5518f634a46a485d3163a2c6c7628ca308961a2c7ce8e571a4e292c6ac8d430b8236546968a731f5634146c24a4b9aaa373c71381ad1572360472d82a7173e2e6c58e8b1b16322c4c61e84af0a9a41246d087db0cc22ffc87a89df1b0a3c5c6f086fd14e6) (ReplayFast.packedGroup 6 0x435c63d504f973636248048d549b87352c6df8cd31b8643845af500597823c9479190052166413a58ccbdd14ff3c948704e5b949e29545ec5043a08635225b3d09f1a852c4e87b8ae8999333346648a72a1e335746948cc914e5433e58a8b0f1a5f34bc87b4ef9a13e35fc52d8f449e0b2b1c6da8d80a073357455e8d289b87352c6e18dbf162e2c54669911a9597427c37e83791e3636f457d8b1b1e2d2f6680790e117b2356c851cb17162a446a55ecabd1732332a838c9df201e42cc8709070a1af35240a38d8920122e6c86b908911ba428c7ce50d7a1ae38343fe80ff151632347e250d7828e402470687fd11ba36ac86b8acb207235240a38b9b1b1242240608f9ca07340e464690c2a1af323486b8d49028e2e6c6c4908911ba402481c8e0d0ffa430c8518f9ca1af352454581471b12402446e8dab1b022e6c8448e0d1f2e435c6a481471b122e6c84482491f39435e7ce90c921ae30446078f0515023be25d0cb9b1b1210846a94aef969e2bba564cc1115923efa81cd09f028e36248048b9b1aaa0f5469e8d430b8236546968e1911ba3eac7a550fb93be42cc87090589f5729547d54e19a13e36248048b9b1aaa0f5469e9027198142ce58b8b1521652e6e6c08b99173a36d27d5d00f1f552e7e5cb8d8b1b012afe55f90211b123552862ce3515832afc56090c496cb11044f48f7c9f3f2a4c1798c2b1f8541be5c7816d16a638f27f9cc7d0df62e3c63b875d1d0e3a2433d8b7b0f963e9c7658ee104062c247f94ea391620ac47514da99b522db48378bbd204a3552600c775180236827d1c2b51f453eb66f38e87090a315c53a4be194a629645f04ff1968a2db42208f21171e05b47634fdd9c5e3432860c9e905e23e2a712ca591c49372664b8cb51b91329655f8ca49c3b321c65a8e1c9c432a3c65a8e20a0ef2d241a1907697af38b44ef8bd6963f30d40d68b1e9bf32a2c6fc506598de2d348324ca19c5a328252eca5d2181301e6038fdc949329247f84feb96123faa5c4cb8915fa3eb264fcb8915fa327a5dfcda9177e3e7a6a9cda91aa63e7a694cbbf0ba542266a985d29c0725847014d5f9b2a357a6ccca8b1b312fb654a8beca1ff2d0c87f4ecd96a63b326a7ca971a9d43765a990dca0bb2e5482e50b5969242d266ccb4d19b139363288e4ca1572a3c8554bc596862f125faca3f17e940765a7901ca0972aec8254aeb912e2baa818c39d20613d7e1fa8f5ea11f2d0c847504595664112679cb4d19e5420654590809c032d2c70050e9948243a2877c73f21dd40168449004a0d32a44834501f992e407a80acb4b202942268448faaa0a3330482850e1998243825f2c5651bcd34163308e449a8b329c6a28dd4a1ef43dc6694b1b960e2c246be4b1d94e6174c6668ccb16da354a698cdc316be36546a54dc3949a36546a58dc29c6332d47184da99b5235266a4909f991a427a776c55520a936de613818b197d421e8438f24a1133c945278a55210f35046a2cb0d1f49426e5a18c6321352fe668a8d7717222d0c763888f1f61421616c855a9fcf309c7df5055938636925fdcc0517f53afe257855a9c2f06147334be19f4a33fa879cdb90f5e1cfc8794e3597d638d46668b6d1c2e2f8284acbeb1c6a2f8484a8ebf1b1135565f58be09d532fac7544d1d9a3a35526e7cdcf20a9422e5f58e350ba62e146a98a871b1206b48458c391fce1f6c5de8db9157a331c0898bbf0f5e33342b286611962421459b8bf91a8a19e47808551210e31c48478d1b19d62f8c0038a131a4a422467e5087a10e36dc636907f1dd93c9e5f586811a8a424c7ce4d5d9aba3552804d0091aa938267048f2697af38245eb4ed997d63b627a9cbeb1ea53e966e78fa49c4f389c6984ee797d63b9a775cbeb1dd53ba65f58ee89e432fac7904edd97d63b726eace091ba93c665f58f1894e72fac71a4d419c1235026c0cd811aa931ee6118a911f8538166aa8d891c0a36d26f9cd551b0237cc6ae8b5d1779374e6158dd297d72fac63d4bd5942e2f5263dcc7b0b8236546968a73163a3eac58d8d051b0931ee63d8be51aaa34a45b28d491b02174c5cf8b9b1c3234b47ce8a8d21f640e45d090cf16ca2d0c6588d491b5234a458e8b1b13be3c5c7cf86fd211d43ee6468d551a52352487d8d5d16ca386469685d31f3a2a348788cbb219e2c4c4638b67169e36046d48e5b06f629fc83f8df3163234a46a485d31f3a2a3472d8723147e24447314b1998962c646aa8e191a5a34a46a490fb1aba2d942e98f9d151a43c465d90cf16ce2d3c58e8b1b21361bf44ef8f1696332fc46108b191a0218ec61a87db1d552c665c88d29028a39242208f9e94ff35546948d4921f635745b28e191a5a174c7ce8a8d21e232ec8678b671cb626bc53f8b1917e1433e72d89af182e31a483f84e31f8d43c66aa8e5b135e352469485d31f3a386469690f120fe138c5468b9b1b022e7c8678fc7182e306c5f88b6516ce2c62878cd291a922d945b38b4f151a174c7ce8d431cb61c8c6348b13142609944638fbb191a43c451f89111bc22fd472e8d01178632140358b62a1e3312c3d58b911d8d37861338e5b0e4628fc7314b139a5235245b28b67169e2c7458d8ceb15de3dea58ccb65163a2c6c5a1909b0dfa277c78b4e19963a29cc7d58b1b1a0a36125b2ce27163a2d946988a731f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x360427f8c6f16363a7c6868cab0cf627444678c1b210237646d18d4d0ffa30dc3b58f951ced3fa67bb8fe89f97427c82783d51a7a350c2e08d951a5a2f0482b8f252145382e84f8c23209e0f5469e8d430b8236546968e5b1782329c70c8ff919413bee84f8ccf209e0f5469e8dcb1a763e846a185c11b2a34b45e08ca71b56426c77d8b11161e298458690e11c16289c78b8bd920ee04f43fe8a1b1a4a3cec7c78fcb1a1a3ff481f8d391386383c7924e0ba13e36246c08e0b1aba358c8708cd31b7e349482783d51a7a350c2e08d951a5a29845ec889f16222c3c78b86fd151642047df8d0d1846426c6e14efba13e413c1ea8d3d199e3e8483e8dcb1a7636ac84d8d430b8236546968efb14c6428c84c8bd919a6286c6df8fcb1a4a321c68690810636427c6fd8a3d207e413c1ea8d3d1516350c2e08d951a5a396c5e08ca71c323acc2be8ca09df7427c667904f07aa34f46e58d3b1b562d0c6a185c11b2a34b487b8efb1226423c6888c6f0d3a415c57485cb213e413c1ea8d3d199e3e847b4830520fa36246a185c11b9634ec6d5909b20ee349468690810ffa3e3c18d8dfb1f3204f479d8b4315163b4c6ca8d2d1b0213fc489908f1a2231c4637869d1bb2415c6438e0f1a3a2f6485a8a3d1aba3acc55888b70a0a398277dcd891736354a69ccdab16862e6c6c48d111226354a7b4d09f199e413c1ea8d3d1b9634ec6d5909b15163e846a185c11b2a34b472d8bc1194e360470c8ce3190a3f2c7b4903f1a72423c60b8c7118de42e47e3813d0ffa3cec7c790771a4a34345b190571c1e3bec6504d399b122e6c6a94b63a13e2d8a83bcdbf20b2334c870503fa13e413c1ea8d3d1a8617046ca8d2d08d241ae1fa8bd89f972d0c260869d1602391c2a58d109ed3427c642904f07aa34f46a185c11b2a34b45748b13219e2c447b14dab973636245a3c18d1aa5372e84f8d491516413c1ea8d3d1b12350c2e08d951a5a2e6c8448dcb168e321c6d58bd908d23da418d8dfb21a220b47ce4a8384ea354a7fcca8b21ae419a7b4c46920fa430a6d5d09f209e0f5469e8d430b82372c5a38c8707ea36546968e5b151636ac51e8bc1194e3864650857d1d6641f47b44b719aa615946da4f6993ba1ad45458c2f20123f1c7e28b711ed136ae84f831b1bf628f482783d51a7a350c2e08d951a5a2f046538e191d6615f4650507d9a922e6c6c490891b0243247ce4c87a13e413c1ea8d3d1a8617046ca8d2d1782329c5748b13219e367658b8ffd144d2d1e6c48b471aba044c6ce8d89168e35740898d811ac6321c5458c2f06363e6483e8dab156639841758c051ff22a0a6d5cd89168e35745458d811ac6044c18d8f99027a40246d583cf156239826cecc8d1b3941f66c48b471aba2a2c6c08d6302260c6c7cc813d201241f46d583cf1562398283ec31b1f3212f46c08d63151630bc5598e6105d6301461c8a8314d23cc26ced09f1b02358c5458c2f209e0f5469e8d430b82365469684ff1f8e430c7e28c11181a2f64084818901fe2e7c6618ab31cc225747988a691c21357e16290c2968f427c82783d51a7a333c7d08b011b96327464b8d430b82360427f8b910d162d1c182858d1a36338c7b08c851e2233a478a8be31abe367483e8c9f118a16242678fca9b3b35245cd8d8921122e7c7ce909f209e0f5469e8fa10d162e445808c971da6350c2e08d951a5a36048648ae7197e3dd404b907d1b2e3e0464f87a11b3a162283ec09b1d7204846784b47a13e352482783d51a7a333c7d0868b17222c045a38dcb193a2a2c7698d891a8617046ca8d2d173642246c08f9d219241f484f8d812192413c1ea8d3d1a8617046ca8d2d178213fc669905f21ee36fc12490990dfa357c1028fc71e4a1ff44b08bfd20d541f68518ae720fa2e7c81f80ff195a2ea43198fc520ee35347ba8f810a9a025c36a503fa13e413c1ea8d3d1a8617046ca8d2d15ce41646c090c9151613fc5cf80ff1f8a1ff47ba8f95012e40fc6138d5f1bb243bc37e503fa13e2e7c82783d51a7a3e845c88c9d1da6350c2e08d951a5a360427f903f1722360427f8f1119d243bc2c48dd9193e18ec83c8cb1186a3aaa81fc531207e32ac4b0863b0a9a415c6ec8d4d1742320439f8d38a07f3b4c82783d5207e41e46cb8f81179d41f66c090c909fe36d41498e49174237646138fc720fa3e543fe507d9b0213fc6da8cc3052639246588ba11bb218ec83e503f9b0213fc6588ba11bb2341e61a8eaa999f427c6678d07207e446a6e5d09f1a922a2c6c4904f07aa34f46a185c11b2a34b45cd90891b0213fc5888b0f14c2438478b8bd919a61bf444f8dbf1b9635746af8e0b19622e846ec90b91f7e04f43fe8f751f2a025c56690d5120630d475550d59a9236245cd90891f392b367ce9009058a18ec36a89fb1d562b3486a4dcb9a92044c6c48d811ac62a2c5cd90891b960c6c7cc911d09f63e726e5d09f209e0f5469e8d430b8236546968a6117b2227c5458c8d1f8944765588e669c17427c6a4904f07aa34f46c48e0b1f4243846698dbf16222c3c78b86fd1a8617046ca8d2d14c22f647bd8a2715162f046538b9b2112360427f8d5f223a328c3458f9d1ffa1e9c6c18dcb21a144764638b9b1b1242d46a94b6396222c3c7b14c85a13e2c5c58a8f62a0eb1cfc83a4de1996a36040438e0498f7) (ReplayFast.packedGroup 6 0x34ec6168c350bea0ff47bf8eaa9b17427c6348c4f209e0f5469e8ccf1f422e546b88eaf1f962d145ab8e0b1a8617046ca8d2d20121bf46bb9099001a43dc7b58b011e362bec2808ed91f762c145848ba51dc13dfe7bf8e609a73427c82783d51a7a333c7d08d891a8617046ca8d81173634e484f8cb11b12413c1ea8d3d1a8617046ca8d81173613fc6c58dc318d22f6c6ae88b71bb23d4c846800d1aee447269ccdb51a723e7c6a98b411b8534e684f8cb11d5e2d146b8904f07aa34f46678fa11b12350c2e08d951736360480484ff172e2e546a98b411b86125c33082f31aba381469d8dd91a7211047ef814518da0d6437d8ec70c6641ec7668ff31d12163410186a902fa11bc59c8b7f1e2233a46738e411bea387475e8da4a23b423c6a94bdb972237846e24d8b996236246c084ff092e35745c88de11b8a31b41798dd89b4b05d45fccc9f11892d0684f8cb11ae23abc7e58b451c16413c1ea8d3d199e3e846c48d430b8236546968d81201213fc63490cd211e244c6ae86fd1aee044c45b9099001a34ec6ec90f71ea63dac7dd846f19b143366348b95168a37847b990cd1f753abe84f8b45209e0f5469e8ccf1f4236246a185c11b2a36046358eaf19622d046588c6b168a413c1ea8d3d1f4236245fc8cb118d62d1482783d51a7a36246c08b9b09fe044c45b8d3b1bb2270c33d8da51aee003437d8d531ea642345f98c7d1b692fe66ae8b911bc243347dd8bf900192d066e184971aba2e446f08dc51b6a3dcc7dd87ab1d8e231c69f8f9f1962413c1ea8d3d1b0213fc33082f31a762d046ec4eafa13e35246b88287190e2a345cd8d8921123e746468c6b209e0f5469e8d430b8236546c084ff1d5e37646c58d5d0d822f6c84f8d49173636248448f9d1ae20a1c6438d8b1aba1b0427f8d811d5e37645468c8d18d6413c1ea8d3d1a8617046ca8b9f0a0e44747c38d77158e370c6e5908f1aa53e1e84f8d491ae20a1c6438a8d1b12362c6ae8b9b21123e743608b9f0a0e44747cc82d90102383427f8d811d5e376463e85d7209e0f5469e8ccf1f422e54646858f20ee34946358b451da6350c2e08d95001a1bec7ef8fbb195a18cc12e8ad51a9a3f74655854d1b863a1c44c8d3a97b736d4661863d211a0e74006911d1aee2b1c6e18dcb211e354a5a0c67b1d0d3e7e6c084ff18fa0bcc6ec4f739a720032866c7ab073243347634f539b0218f42eb8db4958f173c7b880811c1a2a347eb87551ca9372e5cd8d891a6f248c6a94d8b9a9213fc6c48d811d5e37646b88287190e2a345cd90891f3a3234635904f07aa34f46678fa11da62e446f08ba11b8a36d46c58c7d1a721bec7ef8e891d0e32b431987b3195619ec6a68da31a7603844168d3703c22a043258dcb10c63fda69ccde117222d145cd8d891a2a3b1c2208d529b8b2d14149908d1b8a3b1a757cd49213e35c41438c87173636248448f9d191a163c83b8d2518d62d1482783d51a7a350c2e08d8109fe3abc6878d0d186a354c3618d391a92427c6c4904f07aa34f46a185c10b1e41dc6928eaf1a1a2e6c6a986c3186a343c6b88287190e2a348448f9d191a36546358b4516ae333c7d09009158e3c1448e8b951ea61b041e78d09156225742e78f731fde3dc47cf8c991b86313c5a086c3001a284c6bb8e3921362f6c5bb86cf19252d067dd8ba916822a348308f86968309e458d8ed915f62bf457b8b410ed208027a9c6c31b12163c6358b451b02357470284411f760034509836f1f0a38e45e88b1b1ea534e65cf8d8b198606944f88d39213e2adc546904f07aa34f46a185c11b2a34b43608e6712ba173c7988f71018243445ec4d399aba37847dd800d14263e1471c8bd1163630fa81fc6ef16d6371e5828b091e393abe84f8d491b123abc6ae8de1209e0f5469e8ccf1f422e446108b9b21123e746358b451a8617046ca8c351aa611046e3891d131e3a3c46f8f971bca370c13a8eb9a11e33e47634dc79a92413c1ea8d3d199e3e846c48eaf1aba2e446108d71050e321c5cd90891f3a32346358ed31b0213fc5cf8d8b1986371c4f88ca3028a0d0c69d8d970c761f847558e551ee2130a757d09f1a92308465c8d71050e321c5468b9b1b1242247ce8ccf1da6413c1ea8d3d1a8617046ca8d8122261b0488e80811c1a3e546f28dc31aa630d44898e8f1d5632dc32b898f0c76368c6c58d3b092a06946d58e0120fb346c7724f7f9f2a02027c3cf871efe08043828615193d372e82783d51b0213fc61a8c3d1bb204cc6a64efb828a42d2515ca131c7200347c28b4504ba1b0c5158e369ae3427c82783d51a7a350c2e08d951ae2370c70590e11daa2c346678fa1201219dc05e8df49ae3427c82783d51a7a382c8708ed516222c3c6b8866f06f23bec5cd8d891226354a77dce010cee405405e8c409c17427c82783d51a7a350c2e08d951c16370c77d86fd1b962c445878f169b97427c82783d51a7a333c6a185c11b2a382c6e18efb1aee041c37e90991b9634ec64b907d0d3a270c757507da13e413c1ea8d3d1a8617046ca8e0b1b863bec6bb81070dfa426464b8e81213e413c1ea8d3d199e3e846a185c11b2a382c6e18efb20fa1bf45f18d2519d600446bb8107104e0de46de90991686372c69d8c971da613045808e4715f2152c2378f531d72427c5838b05209e0f5469e8d430b82)) (q (ReplayFast.packedGroup 6 0x382c55a8d89209e0f5469e8d430b8236546968b9b21123be48028a451a761d3c7108081191a3e3c7c98a371f39352682783d51a7a350c2e08d9513be370a84fd04f07aa34f46368c7118862f7a7a1c07f1e953ca6638904f07aa34f437d80071aee367c5f18d2518862d2c70083991f75375e37d8d77173636246eb8d52a10b382c55a904f07aa2e6c6c490891956165c3548f9d1a9a368c28385eb215612bc0708f9921093a765cd8d891d3932fe5cf8e0b156a3724706904f07aa34f465f8dcb17be3ca46214cbf9c1a32fc5cf8e0b156a37247a18c7318fa36245cf8e0b156a372482783d51a7a350c2e08d95173619ec74386fb1aee354c8478d4b17be427c6214f439e86382c55a8d89173e413c1ea8d3d1736422467e8c431afe3b4c69d874f1c423e6416c8d491956014c0998f9d1b46353428380e11d7d3d0e6928dbf19a643ea794d04f07aa34f46a185c11b2a352c7e5cc8b0b1e37b26a4cc7318fa3a1c0038d9f0df635dc82783d51a7a350c2e08b450b1e3eec33b83991f6234c26e4c0ff1b91427e645858f1bd92bfe84f8afe9fb7427c7ed510fa13e443a7b5d09f1ed5409e84f90269c1f427c7074ed5a13e3b52621d09f188537d684f8df49d37427c74d4ce1a13e338284cd09f2131291684f8a449c7f427c71f4f63a13e3d8a7bdd09f1ef5312e84f8c4a9f3b3e746a44d43a13e350a771d09f1dc5374684f8dd09e3f427c78f4f89a13e3e225b9d09f16e53b5e84f8ed6987f427c61f4d01a13e340278bd09f1e2d34d684f8aa5153e404c6254d7fa13e35fa690d09f1a4132fe84f8b9f079e382c55a904f07aa34f465d8f531cc2173c7ba8cbf18863b5469290fa98bf313c62f8b091a6938366a48b9b1b1242247058ab5173e0f3c7068d230bd63e7253fcd25214641da706c0811c1a3f0a88ed09f209e0f5469e8d430b8236546968bc1223a29fc7e54fed972a3fb2705c9df1c153fae7f58f1c9d3b17ec6a94db3973636243ae8d52990f224473b4d8b99a63c8c1838ae89ce313ec7384f6d9eda016269cc4df1a213abe0a28b91052639225edcc151d1e263c5245075a0ea36026b8d09f209e0f5469e8d430b8236546928d4b19fa198469d8d7e9c17427c82783d51a7a382c6b88bdb213e35246b8904f07aa34f46c48d430b8236545cd90891b0213fc7578fcb1a72362c6618f9d190e36cc84f8d49190e2e6c6c490891f3a13fc6c08d8b198634e46b88eaf1f96413c1ea8d3d1a8617046ca8e9d1a92321c5cd8d8921123e746c08d8b09fe330c69c8d711d5e3f2c6e58c391bb230b44f880851d563e547948a831ab93a766e18c29223a38347cb8f2911be35745d08dd918663a726d9c1430e4244746e18dcb187237646168e9c97b7310c76a8d251a0f428c82c4c8789fe36046c58cc31872321c31b895d213e352469c84ff1b1236046c58cc3173642247ce904f07aa34f46678fa11b6a350c2e08d951a0e370c6348bdb1aba3ca47c78e191e8236cc7a1839d156635c47578fcb1c163b4c6968e5b20123cc40608bd920be298c7268f6b1b2e026c84f80e71b12413c1ea8d3d1a8617046ca8d2d1782329c70c8b9b1aa6244c66c8d3b12c2291c6504c879a92427c27f8d891b02362c6618b9b21123e7482783d51a7a333c7d08db51a8617046ca8d071b8631a45ed8d5d073a2acc5478d39168a35c47698e6709f61b043288d3b190e365c6a9869d1602026c489910e9e532a3c7944d079a922e6c6c490891f3a13fc6c08d8b198636d469c8d711d5e3f2c82783d51a7a333c7d08a89185244740a18e0d1f2e237c61c8f291aba2f6c6368dd91d3b27c40428eaa9e5330e455b8fef01023ca41ce8e671e6213ec3f98fd09b17427c6a48d391ae23abc7e5904f07aa34f46c48d430b8236545cd9089173e362c6e18a89185244747068f970102237c74e909f1a92362482783d51a7a350c2e08d951ae23abc7e58d391b16370c88e8f9711be30a45cf8b9b2112360427f8c6d1bb23e74042891d1a0d3a7674e8b411f393a7684f8d491b12413c1ea8d3d1a8617046ca8d711d5e3f2c69c8d8b1b864474706808111ba2a246678fa1173e2e6c84490091d3a3dcc6ae83cf156239846d88f9c9d3b352484f8b9b1b12422482783d51a7a333c7d08eaf1a8617046ca8d8b1b863a745808a89172a2e5c69c8d711f962d147698d2d1b0204a483b8d251c0a427c6a48c29151236245cf8b45209e0f5469e8d430b822e6c84483cf156244347dd8d0f1f3a3794283903e9c0b35747028fbb191a343c6f2868b20de23747cb90a11b122e7c5a28b57209e0f546c084ff18b62e946418c7d1f7635346ec85011eca2a3c1e785f515623dfc6b94f659eca3574182906ea14316347ce8f3b0bee3fb4707863317b235345fe80eb21412d066c48d8109fe43346ec8ba11aba0f3c5588f9f8a0e3982866c085123a30d4755511d98522a247e150a1985242847e1503f9c1a0204730510d9a922ac45cd8d892112360427f8cbb0bae39847ce8dd9010230d4042910c98a3314481f4e9da13e35c47e5904f07aa34f46678fa11a8617046ca8d2d1cb62f046538e192012321c6fa8a6317b23a746504d8b999e34e46b88eaf1f9636245cd8d8b1aa631a46c48b9f209e0f5469e8fa1223a09d4866511da11e357454783cf1562413c1ea8d3d1b0213fc6e5818d1bb2) (ReplayFast.packedGroup 6 0x32fc82783d51a7a3dc407389fb195602144f68dd918fa372470c8fab2012382c4c98f3501ce2a3c2f586791e6e0f3c55a90ab0c6e3ce46068c0b0d2a38443ea90f89b9337246588497213e41047538aad0a5235b47fa8d4d1b4635842e8905d1ea6310c76a8d211a4a2f7c5af8d3a9adb3b4c6b68d7f199e375c80b5041996e21127b8ca8f1c1617ac70c8fab20123bfc4c98f35156a19e479b90ab0b9e3dc41e786371e7241047d58e1920122a147f1504194c632fc82783d51a7a350c2e08d951a5a2f048208b1315d23c9433b8ed4a083413c1ea8d3d1a86410482783d51a7a350c2e08d951a5a2f0405e828717b941066218ddb1a4a41046df8d8a9e733ce44b98fab209e0f5469e8d430b8236546968bc1194e386453d8ca105f6075c51a8c8d21f13bfe6468e0b0bd62ad48048eff1e6e42ac7cc82d90b9e13fc6c08cc31e5a3cac5478fab1c3200a431787a11e6a358452084e51c362ab46078a489dff382c55a8c391e6129be36a8a6f0ab532fe6c48d811c1640245458cbf1dfe432477a831b1eea38ac6a88c0320ea2e846c08eff219232fc86b8fab209e0f5469e8d430b8236546968e0b1c32402427f8f75012e3cbc7ba8d511b023bfc8648cbf1c16402477b8eff058a227c04b8d51180641d45d08d8121923c14836862f171e32ac0148ca31e1e328c6018f0518fa41d45d090d719663b244638d3f1d963a1a787cf0f196e379c37d8d15169238f277bcf3718723bda797cf351482092479790e918262ff477b90051df23b2c6618f371da62e3c63e8d4d02663a1c37d8d15169238f47638ca30c2e2bb40144e2b9f32357455a85eb2156399c79b8aab1c553bd66c08eff219232fc7d58e192012357c77a8f349aa3300c83a8ba11b023bfc8648cbf192e3eac7058e19201213fc6568679103e264c6618f371e6a2e3c63e8d5121de03fc3178a631abe0b1471284870b1a14c409e8cab1d0e379c6398cb71ca232cc7638b551d05300e77f8e191f5632fc8048c031e6a0b146c090c9217204f427f8dd9209e0f5469e8d430b8236546968bc1194e382c65082fb207a3be4769904f07aa3bfc6c090c91f5642e47ba8e19197e40246018f351776353469e8d430b8236546968bc1194e328417d89df058a04f427f8dd91c1631246448679103e3cdc7128e1f14bd32266c08eff21923eac85c8cbf1c1640246448ef91da6413c1ea8eff1b0243247d590b91eea386465f900918063cd45dd8d4d189234f46a185c11b2a34b45e08ca719420bec4ef82c5012e04f427f8dd91c3e297c836503da00a06a404290f91c4a2e7c79b881f207932265cf903d1e6d297e52f90f91a7632ac6e18c891b66270c5a78c6f1af23a7a5ddc2c5012e13fc6c08dd92192382c2578bbb112241b45cf4c039b023bfc8648fab21723dd427f8dd9197e413c1ea8d3d1a8617046ca8d2d1c1640245308a41132609248748f2f1826300c5fe8ef7200a277c77c8cc31e6e3b4c63b8b8f1c3e297c6a68d3b1b86320c4678db31386313c5a78c6f1f661bf46bb90991e3a209c5848c071d3e3c64409815915ee2b2a77fcb9b1b1242247ce4ecb9c323eac82783d51a7a350c2e08d951a5a2f046538ca113be31cc63890052022370a7d5d04f07aa34f46a185c11b2a34b45278faa9d933b2459b8eca94bf309c54590d705e63f0a87fc61721fd42e627f8d811bb2309c65f8a8b1c16386480490b91b6e3f1c44f8f371e6a2aec6198a671e6132fe5cd8d89211232347ce904f07aa34f46a185c11b2a34b465f8fab097a2a2c6c08e0b1c3240248648d5f1f8e3f1452f8c1101fe3bfa85ccd8109fe376485c8fe6997f32fc6c48d81173642248648f9c9a9335dc5324cbf897a32345458d811c1613fc7e38fc5209603fc5cf8cc29deb382c804899304923bd2532cc71211d317e636908c94eb3c4c66e8a749c3f1f6c7058d891c3e357455a8ea11c1a257270fcf05171e277c70581ad186a1f6c55c8fef097a36dc3908d891736354c53f8e991c3e2b4274ccde116a6413c1ea8d3d1a8617046ca8d2d182e30ac6168c211b86401413a8fcb1a4a343427e8dab9f622f6e68d830517b53a865478ea097b709d45a784411d8d383655c8e0c94ff413c1ea8d3d18863b5453f4ad19d562b4473c4e1f9b122e6c844863b1f3929266c48b9b211237247ce4e0d986a3e560d68fee9b93382c55a8d89173e0f3c27f8d811b9237642fa8e6101023e544ae86371c1a31dc82783d51a7a350c2e08d951a5a38645cd90091492382c2f58b9f09fe36046e48dd90bea2ad41e78e6101023e546028f9905b2257431b8a9d1326387c61a8bda94933eac7a589730c5e39444c786751492354c61a8fef219a3aac64c81ad142e32ac4ef8ef9200a34ec6e18ed318de270c6d58da31a9a12546418c491d32317c21f4e1f9c3e299456c80289b932e7c7058ab51b92413c1ea8d3d197e3d4c6218ed51a4a43ea65fce0d173e382c55a8dc9213e32fc63e904f07aa34f46a185c11b2a34b45e08ca71c3235247068b9f1c162ad46e48e9d18fa2e7c6e58c711e523a1c8428ed31df1372e82783d51a7a350c2e08d9513be370a6a4cd491b963e3c7438e8919561ecc4ef8ef91cb63b4c69d8ca11b461d3c2698e211eda39d25afcdcb16be2ee487089730c5e375c7288cb71d4d3d0e70c900901ce3d0a7c7cb9f000e))) (q (q (ReplayFast.packedGroup 6 0x31b45b88f4b1aba2d4c5cf8f851a2a41d45d08d811c1613fc5cb8ccf19863a2455d86791aa626747638b3518be13c4377836f1eae32bc84f9099081627a42ea509f9da64474705904f07aa32046a68a17183232ac84f8c911df234f46a185c11b2a34b46468ded03c2192c7fb8d710cf64012681cd7f19fa340c6928fca96cb2d945cf506f9b123d2c6ae8b9f1a2a447483a8ba11b023b2483782931b692e7e77c8d891e96357488e90751b0200345cf8b5318da3eec5968ded1a4a33f46bf8e0d18be36d25cfccbf13be29fa84fd11d197e427c6c48f4b1aba41d482783d51a7a2e6c5cf8d2115de36247a58d5d223a41d45a98b65001a2bca577cc4315de2f7c5ed8d52973f32fc5cf8d811b8636d25cfc9df14fd2bce7068fba96cb36247a58d5d16a644745c7907517422e6c68a8ec70882354a577d11d197e427c6c48f4b1aba2e8482783d51a7a29fc6218aef17bd370e6c48f4b1aba2d4c88e8cbf213e41d45d0904f07aa34f46a185c11b2a2e6c1498c5f1b8a13c40068a13166a3e146a98ccf19ae370c5b289e915e6175277cccbf1df2277c53f4ef99df236247a58d5d223a41d46c08b5318da2e7c88e8c6d1b123d2c6ae8b5320ea2e845cd800d1426345469f8fab171e31f47638e8916f6354a7d5d11d18da284c69f8b711956003468a836f1b123d2c6ae8ef91da641d45d08cb9197e3eac82783d51736360470584ff1b6a3c146618abb199e3a2460c8c811a9a354c21b8bff133a285c7648da1194611544a38dc11ede342c3de84f11d163d5c7a18caf03c12e7e7dd8e0d18be36d2706d11d18da36247a58d5d20ea2e845cd8b9718fa354c7068d891736354c88e8f4b1aba2e3c5cf8b97191a2cb46368b531da641d45d0904f07aa34f46a185c12112382c5bd84850f962dfc5c08ec71b460c142c682031a2a346c7888f1521de339c7a88bb71f6232b45928e411956359c2378f9d20b2390c6988b891c52038469285971f0207846868d710c963d9c6f24e0d9d121bec2988d151fe1333e6c4911d173615946a94b719b123d2c6ae911d20ea2e846c08b9b1d0e379c63e8b70976f44746368d891e9635745a990751742360400686fb1f763a1c6f38c7d176e36d270ccd77001a3eea88ec9df09fe36246c08dd9223a330c6198e0b157636d47a58d5d197e3eac82783d51a7a350c2e08d951a5a2f046538b9b1c32333c53f8e0d1b0236d46f08b9b1b12354c13a8cd69c1b370c5448c2b05e6354c7068d3b1b663f0c46e81431f2e3fbc6508a17033a29e475a8c091e7636247a58d5d133a32fc53f8de116a63eac82783d51a7a350c2e08e1920122ff479a8a6305f606a474690771e92349464d8d0d121231844bc8fbb001a1b0c7c54eb59e623ad253cc4ff1b0244746618c331f86050c7d58f97185629e46188c151fca413c1ea8fc3028638647d58d3d1a8617046ca8d2d1782329c650819d11ba2a247068f3f1e7613fc6c0911d19863eac70c90091e623cd417d800b0f823d245e4876b1fa636245cd90891f3a32347fa4f319c162aec6c48b9b2112183479889f11f393f0e1798c2b15123f0a706c2f31856382c70681431fa9335e634908d19ae423a5edcb8f17b5447665f911d1b122e6c6a98d891e9635746f08b531c3e36ac1798cb1171e413c1ea8d3d1a8617046ca84411d8e0c1468d908f1a9636fc66990faa23b277c53f4eb988823ae270fcdab05e6413c1ea8d3d1a8617046ca8e1f18d2277c6e14e1f997e277c53f4dab9b122e6c8448f9d1b122e7c6d58e1f13be413c1ea8d3d1a8617046ca8d2d18d231ac6e19005223a36448664e1f923a2e6c70f904f07aa34f477c8d3b186a3d2c6ae8b8f13be354c74c8db31bc22d4c2208ec7060a346c6cf8be31a4a36247a58d5d1bc22d4c82783d51a7a350c2e08d951f76423c6878dc3131e37946c88e8e9dff320c5c781450c6641bc7efcd151fbd36ae65f89df14fd433661690cc9a4336247a58d5d171e32fc5cd8d7f199e34845a98de1202e354c41782751b553d2e7a58d89173e2e6c8448eff0a0e3e7277fcf4b1b122e7c1e78eff12ba2a3c7058b9b211229f47ce4f4b9dfe25745478e0b156a32fc6c4904f07aa34f46a185c11b2a34b45cd90891b02386427f8cc31e9610dc61d8f030d9622dc7844f039bb23e742f58df7073a1c4c7848f031a16354c658849702263cf47a083c3128e2ab484f8d61194a404c5ff89df1df2401453f8dc31da634ec4e190011b2e19ec27b90cb1ae93d2e27f8d891b02330c5cd90891e960e747ce4f4b89fe36046618f090226382c77f895d1d6213fc6c48d81198636d423c8ab5197e3eac82783d51a7a2e6c8448e19201232c445b8dd91f3a17ac33c8d5318722ab42b28f031a163d041e18d61202613945208f4b13be3be45378a7f1da634ec655863d1a9a365c27b8de7116a3e8c37d4f0998623bfc4ae8a8f1c162ad47338e61180a30e479c8f091e0e397c37382eb1eed3ce66028ab5151e399c79c839710ae3fa27d1cd571f453bfe6c48b9b21123bfc7ce4f3198663cc279cca8f156a0bac7304effa0123bfc283839d1e6d3bfe7058a8f156a360427f8eff0cf2330c79c8113149230447ca4f39951e382c2f58eff201219e479b8e191f56264c79a83cf156a42ac31b8f390c5e3e644b98f0d196e0b647a384ff1b02330c2578f2d1e56) (ReplayFast.packedGroup 6 0x32fa662ce8b1989353e6a78cbea1572edc8554aeb95d632fa5f6cbed197d43467d590d09fb33dbc7ec50c39ede430a767cecf197d40c68188cbe9b5f3eac6d75021a04232fa875d0eb197d3d7e7af8cbea15342a465f4be997022fa284ecf6f213936ee6dd8cbea0d33c148344e2f9e0a38ba824d049197d41168228cbe9de73bcc65f4d4d9a9a3b4a5e9cf6f17a53d167d08f449c6738cc7a24f0b9e1632fa6cbcd971da534ee69d8f449a6b3a2c69a50479d16411a780cf01197d29ae7d58a6a97973dbc5e54df7976e37da703cf051c0d2f266e08bc895ab2e0456a4fd79e0a3f5a7eacf051fa92f9e7b78be699eb3dbc67a4beb97d605fa7e3cf6f1f8d3f167b78fc49d673eac7594fc19e0a3f02756cb7b1d593aae5928eaa9f7f3dbc7df4aaf9d1609326f8cb251be13a3e5928e8e9b433d0c6d04f9f970227ea73fcb7b1cfd39f65bd8e7c9f4f2e042ad4d0b97020ea273dcf431cf539e65928e789cef2c9473b4e759a1639d2739cd0b1ce539a65db8e689ccf2edc7334b3797021b525d5cb810051398e7d58e629a132edc6844e61976e398272ecfab1cb939567d58e5494cf3dbc65f8a6914ce3f147e38109205941f62b2907d18b13f464ef8bb71d163c9c5ca8b8f170a43c45478ac5172e2a1c7e88cbf1e8a2edc7938b8514fe2e3c8788b9517562e9c5628b37150e244c7d38bb71e4e2e545c78b8521e22a3c5628a87155a3e7c65f8bb7155a2abc5c28a7f12263c9c5c790f1151e2eac5d38bad158a2e5c59b8a8717aa39142f590ab1cce331c8898d6f1246316467090070dfa35dc6ac8d2d1e26337437d8d951f5a17042cb8d009f3f312c2e08d951a5a401c7cf4fa7a09a4094638892318b21bf46bb90991fde1bec7b38bf3195603dc7d385971ce238cc68085eb0b8242ac75a8a789fa33f442f5901321562ab46638e671ade1ed454f8aa5200e37847098d2d1916407c83f4fd1971e2e148788b951fa2312c2e08db294bb3cd452e5013976e3a2c2f590ab198e35bc54f8aa5202539c668581131ce13e7e5398eb5079e3e7a7c8cbb7151e0f3c41a8e609fa33c9c5db8f05150e125c54a8fd111c239841378fd69fa332fc543849717d928e651c8f911fa128e651c89bd1d6d3d8e37d80071f0a3d6c5e88b1b1ec5440e7b78c27151629b465c90091a8617046ca8d2d2206338452d5103997e440c8384a5b963a35545cb8cce971b2e145c68f1e95a734f45e183d50ac63c9a691cbb71cce2b4c6914d7f9e8630446078da0a02f376c80b4ed39da63d1281cd0190f6a357275accc31d6a4222694cd29173a40e267bcf6f19ed40e66ae9039198e36e27decf6f1f7a3f1461390771f3a0d342a890229e8b3d146bf8a5aa0ef2ef483b8bbd158a3cec87a50779b262e648444f3594a62964807500997322e748624fcf9ede138c7e74f3b973a422275acdb917372e7c6634e0d972238347634af3801a2bcc0be8b9b1dcd440654e910094f329cc6ca8d2d21053fbe5888b0f1e2d3e5e0898dac9f871f2c71b4db393be36fc6ca8d4a9bc33c148039097201a40447134f6798e2313c5b68e890aca1f2c7908c771fd53e065828c4d16223c5a714cc7d1d11416669e8d5920b20f545ff909714e541667a18d3d1ab20f5461e8a73153e3682592c37b197d2ede4368cbe9703251465f4f43854e32fa745c451197d342e06a8cbe9edf26bc65f4dc18d1a32fa782c147197d2dee1168cbe9f571c8c65f4dc3960a2c1c74f4d398bda34e25efcc7516422bba579c63d21192bbe6bb800d0dfa31f45cd825d1fd53486616808501ce39f27e5cb4d18e222646768fb315f23c5c37e4d719aee380260dca971835385e54d8ab51c2d394e4368723068e394a7fbcc59111e3b1a6c2c9df15d240d48678b131ffa2c446c2506b984e2a5c7e78a6d20d537b66868c4307ea418a84fcec71ab9330e5cc8b9d198e330a55dc3d51a7a310a667ccbf135e36e45de8db7198d382e6a185c097432db48214b9f972e332a869ccbf10da434a5f7cb910d1638f26c0cbef1b012b065608d80a18b43146c04dad9b5a360286dd0db1b0143d687a8d80a227444c6c04d939b263602661ccc31b01408e8118d809bb337646c04b719f721752882c07f22092e6e2eb8b451f7536a66308e4e990f30dc6434fcf984e2a5c7e3506d8c5e41b440f89faa207183461991029f37219c1d080b11fa23e6c7e74fdf9fbe3b1a812cd81204a36a46668a729dbf313c5a58ede96cb410c5b68f20947728fc51d5067951a419a536ca6d1f8d36d663981331d0d29b65368fbe9c1b1cfc3d78f209a0f37fc5134b2d965a3eea7f6c3f11fd936fe6df8cd321c2341a727cb451c9d344e12e8d129bbb28fc1338ddc9bc732fc4d78de29da3349465f81471b2a3b42837cb851aa541d663381051d113d2e58b8b15187d362657d8af71e352fbe65c8a5314b22fbc7d282cd17b944766348e011a070e647dd4ed995c62b9476c4a7f9992354a5f7cbef17fe425a827d04f163e36a46668d81204a29ca81ac9df162e2c5481a4ef98bf633246c08d5317322e748624fe19b2a32fc0a38d251a9637946865063997e26bc8314c1b983607947f04cbf997e3be44ef8a7e9df33be4681911d18da36247a58d5d16a641d46c0906f000e367c7dd8e0d18be36d2837d06f194636045b28db5173636248448f9d223a)) (q (ReplayFast.packedGroup 6 0x309c6468fc69ef32dbc6a550cb8fb62a246158fd497e734946df8cd30fb632e467e85c11bb6405c6ca8a8b1a5a352c70390071fcf028460e8c871fcd39263ed8c35201229fc7248ceb2136423c5f98d7518de432c7bc84711e4d432e8368eab1a5a432a7bccd251692402453f89131c9233ac688908f18de426c5f98d751ef21f6c61a8441193a33f46218ddb20fe28c469e8c4b1a5a34348658eab1cf232ec65b876b1d8e3df46a3858d19362bc432f8f1119d239d47398c41193e328c64c8b011189432e1fe90049c93402453f89130fb630d42208b49118e3b1c7248cbb19463c9c31d8eab1be2305c65b8fb106f23d5464d8e749aeb34946138c2114623432800cda117fe4012652c1db156639826b0ccf71e8303fc75a4c7b8cc231ea79ecc351d552de67d98b791f6d3b762788b4518c233965098e39001a3e1467281a50d862f4458d8edc9b9f350c2e08d951a5a2f02784ca531e12373c1ea90091aaa29cc793824920322a2c7794dcf994e2f046968d950b8234f46a14ef39f8e3f146088c0f01fe3ad40608ef315023c02784cca71e1241fc6ca85c11a8634f41ea8f27201229846e78f3d14c2373c2c78e09185a2ff403f80851cfd3cf68128c6d15e6277c7a54f099a5a2f02781cb4518d2244c5d14c3b95aa413a87dd0fb1a59311e6978ae896b72be457b8b5a95eb370c76b8edd15ea311c74f4d6b938641546b58e949d33247475a50cd972a3b7a754cb8b1f112bbe5ab8aef1d51364651890ae9a4b34946df50fb9c1636525c0c0e7170136ae54d8f45079e2ad40c28e689c3f41dc7ce4a5b8a0e296a721cab50bd642aa877ce4321dd3fd624b8de49b7f277c6df4df79bee3ad27e9cab9187219e47804b81a0122afc0428eb5123a2e0279fc5fb089643cc2208ec8962b2e2c5b94d078bd6444c58bcab51ccd38360508cf69e9329cc8788f491e4d341675a8f9c983b40246aa50d3914a434a769d0391f3a419c6944fdb9a5235747ce8bbd2042332a80bcc2b184e405a56acc1519a642f45d6900914fe2d4e5a98a6497e7334c6348c15217a2eb48048a7f211e2d4e66b86fd1e6b346c1828ff099a740246698e27200e35546dc8cc91e6a422c60a904f202631b45d68b5308822fcc6e28ec719564314663858d1f9232b46468f2708222b5279accd31c4e401c5398f35182e31b46359025200a1f6c61a83fd1d562b4475a89f11e4d3cd660a8f3519a6352c6ca85c118962e447ed8cab17e6409431d8f269fb7305479a8cd31a9636542e08c4b1722402471390071aaa33242208db913be2eb45a98c9d1fb6305479a8cd31a96402471390071aaa33242208a73175a2d4c3ed8c351da6277c6108c2d17e240143618e4f04ba163c00686ef14263e1471f8e3917a22c6c78c4ed39d562b4475a89f11e4d3f6e81290131b8a3b1c8628cc7060a1634463820318fa3f246cf8c851a7e339c7a88f27195a3eec7448c8d08de2dfc2428ad51c82328c75e8fda97e7404c8048a7f175a2d4c2208dc51d8e43144638c7d1a7e2fca669ccd31b2a170460a8bad16a640247698c11182e30ac60e902517e2404c727800d0dde345453f8d05088238346254ed38cc23852669cd2d19a63b4c8024cd39a5a277c72d8bc1194e19842c78a891fae06748288ca119a6295c6ad4fe59fca2c5c58a8d069fcb2c4c5888b0f1a0d305680490f1182a29cc7a48f2697d3401c7ea8e269cab15f472a4c15a01243c479384fb182a323480f896117d1305627d900d0afa323472a4f319c7e3d2c5f04f49822613ec5588f3b951e42ac7338a5b873a3ad275bc4fb2226399a679cae515c631a409480bd19e635a476e4ac18c7a175c5604c5198fe314279ac9df1b7d322e2e08d951a593fe66118ff8a02740242108a7e9ce31cfc3d790c494b3402452c8d55203237027d6d009190204cc5f98a7e9c7b10845c88e3d1d8e17344ce90ef1e41337633c9044a17b402485e4f13a0121d7453f4bada0122d640b68087158235527d0cc2b05e6385285ec27514fd3a2e0b680871e4136be3d38dae9e8740240c68a7ea20331dc6278c7118fa3faa617cc2f1bb64402517c4df145d3bee3ae8efa987f2e440a28ef91c7938b64ef80651c5a30fa769cc290cc23852643d025199e007c5cf4fb184ea3ec2833c1db106a3ad2807d00f15d141b683f908117e1394e1798c2b1c29385e61a88b70d963aaa690cb7b1a41306e7b78c1a976f2edc70b4cbf9ca632fa835cf6f20d52e065c0906c94db3dbc5364f059e0a419a592cb25190d3ce65db8f38a1c73eac8714fe79ede3f9a51dcfab147537767d58ddca20b441465f50c79f56431a70acf051c292b465928ad09d432edc75050819ede42027eecf051fb9368e6d18ed29a0b341465f4c019e863002564cf6f15913b6e76d8cbe9b6f3dbc6db4dc19ede357a5fdcbfb197d44268848cbe97ab2f5465f4b1f963e32fa826d04d197d29f65db8a7c96c32d8465f4dd39e0a374a819cf0520653d667b78f589d1b37047464e139d16384a60fccbf0a52307c116868d217a30247464e0f9b822dec7074e459c8a32fa6f2cf051bc93ac65db8eb09bf33dbc6fc4b2f9e0a2cba5b7cf0516dd42c65c090b094ef2dec53b4d839ede360a5facfab17e93d767b78f5c9b33366465f50119e0a4042885cf6f221539be6e08e6ea05b40b465f4b2b9656) (q (ReplayFast.packedGroup 6 0x3a1c5e38c1718da36fc7688f2714622fcc5458d4b1c1a3f0271ad0c50aca379c37d80071a2a43046cf8f611d922d8c6428c5f08963a02883cdbf1eaa323c3618bf31da2352c8348a3097cb3be451c900914fe31c475c908f171e35dc86286fb17c9440e12490a897e72fcc83f4e0b9ab2382a51cca391e4d2b065d68b5d15823072879cbad18e2313c63b8fd1174a36246e38f169473402473890f1151e32ec7e98cbb201239c487885eb156a39a451c8a73079e3ad251cd0091ce243c42f58cbb15422a7c6468baa95d733f46924f099e1240241ea8d3d1a853c262e08d949c5b293c6a185c0949f29546ca8d2c94ab29545279070945328a47164d459e1235126eacf091ba933065288d951a59409e8138cc0975b2eb453990091ce243c48128f271562402473890f1151e22dc65d8c7b1cce3a843608eb51db62bac3f980b11472385a80fcccf1f7e2acc5cf4bad975a3c9a551ca0f20992eb68128bad201239c48788a8f154632ec45b8c3515623aac73380850a221b047e3901f20fd2eb669689df14b939ee55a85eb1ccd2a8e65d90091ce243c445b8aa314a631ec5588a8f147230de3608e6694732ac48268a8f1cce39842f582eb147240b2551ca9f154630dc4488e7b181e3aaa738ce71204a2eb4879907f184e32ec5458c8d1f8d2afe1798e06a1e734b48038d251b7e2eb465d8c7b19fa402460e90f3204a2afc881910720fe376c6808c4b1e26051415a8e351a4a36fc63d8bad19fa32ec60e90f3157e2d2488191071bb6340462582b5028a3c4c83f902520122ec45d78b9f1d5e30cc2c682031e2233a453f8ab71ca63c046a58cad1226361c7aa88b5193d38d671a8ba5175229fc85a83051a2a346c7518c57211e352c61582f31c29441e8128c27151632347e35103983a43cc7938bad1976440c6968d9520fe17046678d43172e2e7c6ac87f3156e441a881cdbf19762eb47938c1d21e62afc881902514e631ec80490171a8634046ac8f1315b240946e08bcb20e12b6683f8ad9185635d46a5909b1a360c1477d8a7e95b336fc4488c37028a3c4c5a48eab199a0bcc85a8d4b060a244c68d8d3920aa34446428b631e461a7458988f517fe39fa80bcd2519fa376c6138a8b191a3f1a881cd25204a33f462585c11bb636546e08bcb1a5a41c255fcd25183a43cc8128a731e4e2eb465d8c7b19fa402455f8b1d1d6a3f445d29103202e36dc83f8c431bb634b46808ad918f6340485e8c4f169240248128f27157e2c747e88c7714e6277c5c08f2320aa31bc62486fd1aee3b846c48b091e2d2b666ac84af11222b644ef8fa7185a1e847918e3117852e065c0910517b12b662578891164a2b647d35017983a402487990251e4e2afc5398eb5175a405a7ecc7390f4e2f6280bcdbf1b6e3f5483f8d4aa0f329cc7938b81220a277c5ec4b89a20a41c27eacc2b15120bcc7ea51039fa243cc8128f27175a32ec6518563220640948048f27157e2e7c6b38b88a207440c83c8d251b7e31ec67e8cb1217a3c4c68085c11bb6405c6ca8fd91a9614445488df115b633da881cd25204a2f0c8818c42971334941018f5119ce163478883051e4e24446518c7b19fa2e246db907f1886376c6968ad31a02185c76181110aee32145b18e4116062c4a761c20319ce0c147618ec104c2026c5988b63162531ee63d8c1514e63ad465a8a4d1876334c83f8a8b01fe32347e24c15996a30547e98f26996b31ec60e8a4d1876334c83f90191e4d31ee5268c3b19a641fc8038c7b1c4d30ee5268c15201230ec55c907f196a30548278c71201229fc49181ad149a36542e08b4f1ce238f460a904f201229fc4918d1b14c938f61828f490dfa2f6c71e90c5133a3ae48458ec9194634d265ad0f102261d3c54c8e67196a40e47934f499246299272dcbe115d129366df8a4d1cb6352c6388d2d182a401c84590091d723d2272dcd2d1782329c4ef8e5b14a23284544819d0cc23f5a75ccb4f217a402453f8e711d71293660a8b1f20493c8e5e08b191e4a3c8c52690a31ab529465288a5720e1305660a8d2d201239248038f48982b392460a907f15aa40e47934ad59c9240248788ab102262a3c73384fb1e4d3efe5478c2701e63efc0c48e6097e737e45f84e499c924094809900914fe39c42208b4917e636542e08c4b17223b1c1828d1b14ca231c69f8ad520fe277c6428b6318f6389c8038c1d1b7235545458b97198e3c9c07f834d15ce3f126aad00914fe3d6c83f90c51ede2fc46fc8f269edf1b0c83a8c670d6e31547e14bf39c9240947389013201229fc2208b491a5a401c4ef8bf31ede36fc68d8a6518f6352a7b7c3051d8e2a1c5c78b1d18723dbc5c28a5d1aaa40647934f6f9e023c9c7b780c11abe41c25f9cd2513be39248128e7120262b548048a7f08822d2467e8ddb1462312c5c88ec7060a346c5228c8516c629946988661151206747eb4e499a4a402453f8cfd1c922e445c78c4b218a17045f98d95217a34b45368ddb175a335a724c7db1972402453f8e4904ea334c5b7907f1516309c7bc8e271c0e2fa47f34f79a01229fc724827519a62dbc83f8a6d9b6e309c5458c351972401c60e8a73190e3ad45368ab71e02299c8384b6f9b7e2dbc6a54e499b7e39247bc8dbf1c92334c3ed8cb92196352c83f8a8b184e321c5f48c1c9ef33de4669907f1516) (ReplayFast.packedGroup 6 0x426c7938f9106f209a48338a8f1b82333465187cb1cd23b3c7624dc1a0123f0c87890671e86426c7938dc11a3610fc6bb86fb0dfa424c5a18ccd15562f1c6c78bd921e640c458e4ac994e6277c52e4f91a0ce2a3c7c88e611e763ad40c48ac9208a17fc7e24ecf8a4622d47aa4fbfa0123f0c87888b71f7d3d9e6ca8d2d1ece40247e190f11e4e296c8038a729ecf36548048fc321e231ec7588f671a86340483e8bc29ecf36546968f671a4a33f46ed90091f8643c45478f271c8639ec75a8aab1d9d3d9e8038a72a0fb36fc83c8d4b1e862d0c6968a39201229fc48988b50a462e3c8128c7118b241f437e8d77218a1bec7e88c7d1f9231cc7b3867b0b2e2c9c6264b8f9862401c5394c31a0123f0c87888b71d4230c475a4b4987be391a806c913199941e68048fc321e22fb47934c73a01229fc6f38e870aca31f4862511d9b3e346c88e4f39a0123f0c87888b7156a3a846188eb5200e29ca618d0091f8643c445b8c3118663b6c3658f38a017415469c8f229b67256c5ec4fc39f8640948048a7f1b66402c63990791a5a2f6c83f900d20f234b46ca85c1189631ec68089df1f8640945a490211e4d2d2655c8db3201229fc2208b491ce21bf468d8fef21320c147638ec9171e328c2258b1d198a2f8451f8ae8a01b426c8368c87183a403484b907f184e426c5f8906d14060db41d68e6f179230243e48eaca0f3402c7e19025200a401c83c8d25200e30746398db3201229fc7e190251ce233f46258a6d199e376c66b90c497b739c466b8c69218a2f6c8474ccf9a4a312c63d8e3318e636cc8048a7f08823f0c5a48e7119fa2e5c7e88ccf1d8e376c1828d1b1e0531ce6df8c7320163f0c8128d4b1c4e36542e08c4b1e4e277c8028de1170229ca639cfc31f424092805cdbf1f8640948058c4b0b8233045278d951a5a2f046538c731a4a402c62585c11b2a34b47ea8db31e4e402453f84411f8640945a48e7119fa3bb468d83051d8e3b245c7844b218a335c6ed8a5908e22f2c7e7900e98e7352c6398ca0a01736cc793900914fe11047e18b4920162ae46d98f271f8640948108fd5201229fc2208b491ce23bb437e8d1b17b60c1458e8ec9153e2a94651844b155e277c51f8fef2132396a805cdbf204a408473889df2016307458e8b9f1fa2333c7638305148a2d8c6428c731a96389c83f90f7050e2ba46468911147e2a3472ec57d1cb9402e80690071c4e31ce5448c2b033a2afa7eacdbf1b663c9c8048a7f1f8640947388c7b1a0238cc2e090211b2a34b47ea8d4b18e62f6c8038b1c9b67402453f8fc3204a31ec13a875d1a0217047ea8db298e731bc8474fc3a01229fc2208fc318e6402c8098b491ce23eb437d80070a6234547ad8f151d8e2cec59e8b8f218a3ebc2b28f83190231240998feb14ea1b0c35b803d19253e0e6928fad000e367c738900914fe11048098b490df634547638b8f218a317c2b28b351d9235dc5328f851f0606cc7938fc32016440c33d910700d6112c8608e3517063d2c7dc85c11a62175435b8fdca207349467e8c7b1a7634047198d590b82376c6ca8a59220641c27d6cf27201229fc2208fc318e6404c5a48e7118f63eb48238d251f8639c46398fad1e4e402453f900b202633f463d83050b1a3d6c6cf90ef218a159462f8f6f1bce19ec68085c11bb637e468650479d8e3b245438b8f194643142b28de70cf6014c69d8d011c6634f46ac85c11a8e12bc50b8d9513be411c6968bd9191a42c2838cd2d20e13f0e7e18f26987b30f48004fc3a0123f0c53f50ef9e2a43ba7e1cd251f86402c6ea9013169239c467e8c7b088235fc6608a4f1b2a34b468b8d251afe365469684411f862d2467e8c7b1712376c6218d011fbe38d268bce331e8a312c6ed8df914b2343463387cb0d86345c69e8cab0d52351c650900520e21bb44ad8bfd184a39f268bcd17178e1adc37d90c11ec52e2652c8b8920093f7e2cb8cab1ab2401461e8fdf142e2ffc6d04d7f88823f0c5a48c7b0b8228c46a18d01189638d45458cab0b2e356461e8fdf142e3b3c6bf8d6120b13f0e8059013169239c463d900918da29fc2208b531f8617046a18d01189638d469e8cab0d52165c6a38d591bc230f47ef8a17183a30046bf8da118122ffc5ee8d41200a42cc8288d2d1c4e3e940ce8f05070a2ba47468f3f1c9e2fc27e1cdbf1a4a39c4809900914fe2d4c6368d951f86352a727c3051b3e393a7e1ce2f1da2343c3618e4f1b22284c62a8e391f85364663687cb1c9e335666a8e88a01731ec8048f2714fe402c8048a7f08823c9c5309013169239c46c88f491b2a17046a18c4b1c6a32ac2cb8d5913be30f47ef8a1716c63fbc8708da1060a1bbc5ff8ec7210e2e3c62f90c49e9336448048f4914fd402e6808d250b8236546968a6119fa3d248388a590cee376a81bca5920323d6481b4f499b7e34b458789df1e922954528900a9e933fbc6a586fd1e913f7e8098e71195a2a7c3f98b1d1fa231f47ef4e3598f6340471a8c4aa0174014808900a97db2a2424b8fd7156209bc5f688e11cc13646789867b18e6345c33d8f131ce240241498a7f0aca379c37d90c11c7d345e5a48e71201229fc86284411fa231f47638d171d0d421e8438f2514b2364271acef91472402453f84411c6a402453f844116922f9477c8a391fa231f476388c71a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x14c453f86fb1aae2c4c74a82f11fea297460e8db91fde375484c80071b3e28a468a8def16ae3c9c5a28efb18be3eec87890c5198e11bc5588fd118fa42ac6e38ca30d822ce47238fe49feb40247e18ef9158231b46398a7f0df6001c6cf8d1517b634b47138efb1b5243c47fa8bf096273be45608c6d18e6001c6cf8bdb162634b47138e2f1b522fc2589cfc31df22b046368c730a62001c6cf86fb1a2a40245898b510b8e0cbc05e8c3f2132297482b90f1183a29cc6dc8dbf1e4e296c5588ac117b63f0c5478da918be3b448628cc70b823f447e483cf1a8632b43198e611ab22ab40758c3c96273f0c77c8ac118da31cc298900914fe001c6cf86fb1a2a3c9c5bb8c1d1b722d1477d8c5f1f7643c48628cc702fa2ac463e8fed21561b045894c679b7e2f6c6338ed09de73bcc7938bdb1c4e308c5488cf7014241a2779c9df1e4e296652e8c1d203229cc5458a5917b20924779500b9bc636cc84e501788d2405a652c189194934e68048f6f14fd405e1fa8bd8a17b151c5ec501fa04a22dc80f4bdb97b63f0c63d90091e4e2d0c85e90171a86340469c907f1a5a2ddc60e8a731b72402c5808d110d3a13041bc8d1b19d60c140088f431c8e43c404d854b151e2ac45e186512071402e4ef8d2517b634e483f8d2d1782329c5188a4f198231ec80b8d01217a2d0c7938fe520162a345ed8d3920fe34b45bb8c1d1b7229cc63d90171a02350c85e8f27201209a484d83791a360c147a190f10d822ac481c500b9a1a307c8058379151a2f6c69c907f1a5a2ddc60e8db914e631ec80b8d011a8642f479390091a360c147a190f10d822ac48069038983f2f0465388f519422a348638a03183e2f627d2c8f50d823d6672a8ca0a073296c79d8e69215622dc3898cc7204a33345e185651d9d34e663d90171a0242f47938fc320122a2c52c8df91a7234b45f8909b0dfa0de468d8ceb1b7a0c1400890391e863d6487889df1fde42647d28be721323fbc7ac8c6304d22d0c5298be11632270c75c8a9f15421b042718baa9d733ae45744be794e62f9c58c8cff13863d0457486c109c63f140c480ff1bed3d06631826916863ae666c8b5b08de2c6c78b4d399e4e296463d90171a023f0c8048d391a360c1481c8f4321e22ddc5398be713be2f6269ccc7b202e340485e8b431e4e402c69c8f5914ba406460e4f439f8639c480e50399976407481c50179a4a3c9c5ed8fc319fa40242e08ddb1b2a29646fc8d2d1a1a318c80b90251e863074539901913be2f645f390f117223ae25f3ca8b17ce09246088fc520623d027a1c5c11b2a34b45bb50179a4a3c9c5ed8cfd1bb611c480b50bd9a4a2f6c67e8c7b201232c485e8f4318aa43c468090250b82376c80f8d95183a34b45bb4d119686402434e8d11122629fa5bbc9df14b92cb684c86ef1659337661c8cdc9b8f3fbc6e34bdb97b631546348b4b189e40245bb8ac116ae402437e8d77001a2bcc62f8f211fa231f45ef8dc696ef299453f4dc79b12371c78c4c55a012248c53f4bdb93be40245ed90f118aa3f445628b97201229fc8128c3518d22d2c5608b57189e22dc5588b771e863c0c68986fd1aee362484c8f171fde209c6e38c83191a3a3c6ac8ea1198e35bc5508a9f1b02270c6e18f271956225c6854e8f9a4a22dc6a18ce10b8229cc6868eb51842263c2fa8e8e97b7402453f90bd17b52dde8128ab1116e31545628c7b1a0217046ca8d2d14ba29cc7508eb498ab3154862900914fe31a45a58ac116ae313c489908d09e2069400686ef1f0a371c5e889df1e2d315669290c5201229fc8128c3518d22b0463d8c551226423427881a519ae284c1b78cb1217a2ddc7a18e3921e23d5c71b8d3b1a0234f42e08d0d18423c9c44b8e8f0ed6351c3f48bc30ca21c4c6844fc398f640247e190f11ece340471985c1156a36546968b8f1b7e2b2483c8c7b1ece34042e08d951a9634b48048fc321e238cc560900714fe30744918db919ae331c7218f26971f2e3c8124f6795922b045a290091ece409477c8c6d1f7e313c88e8d13000e29fc6398f0319ae19ec2cb86fd1e4244045ef8c4c9f7f36fc7df8c1d1b7241e46a58d950b82312c5648f67204a3be456090091f8643c46648c311b7e3efc53990791a9636542e08c4b1a863d9c81290091f8643c463e8c81163a35648848a5b1e4d30c666a8cc71c863c9a66acc6d18be159466a4fbfa0f2389c8034f679b7e41e47b38ac915822d145ab90091f8643c46348f431f7e34b46ca85c118962ad46188a73153e2a947098f311aee33ac0068fbb211a14047738fd11dbe290c66285eb1e4d3cc66348b45174634e47d983990d3a3eec5748f3100193efe7a18ac918d240247df8ac918d240247e190f1116e2b045a28b571aee33ac0068f391f764234625817d0a023b9c2e08ac51fa23b7c5918a791d6a2ac47504fbfa11e29fa7b3cd4b1c4e36542e08f3918952b268048fc321e22ac46928cfd18f62b247b38a311f7e40947b38a311f8628e481c8f26947331ec7b385c11a023be48048a7f1a8628e47e190f11d622f0c83e8523116a41b43e586c318ce3d547728f8b03663a247ad8c7d1ede3b9a564ce331e8a312c2e08ddb1b2a34b45648dbf1a4a3efc81290791b2a352c69690091f8643c483390811a1a3c9c7ac8f910cf640127c8d0091f8643c47df90251e86) (ReplayFast.packedGroup 6 0x3d146ea8d430b822cb46978ae91e462d146368d13189e2cb45ab911d000e2bbc627800d0dde35dc6228b8b14ca41547c48de718fe165c7c08fea95df317c7dd839917461bf46bb8fa9020e2bbc62e8e870cf63a12791cd3b1bba3282754c00d1d521bba600cd3d1a8617046008f22960b2c046278c6d168a1a747d98fcb160a2bba775cc4f073214047758c5898a3313c00686ef18a235dc5c58a651f1136d67438c811a993bae37e8ceb17163c6c5ca8eea98a32e4c6284c49990231246da8feb0a6135a644c8c4f18da2d5c82a867b13861bf46bb8d691ad6209c57a8d8915fa1da45438b85172a332c5ca8b93170a270c0e58b5b1622121c78f8f21031a2df45c1905506f234ac5e884f11d01332e37e9055031a226423982d32086354c6658bbd186640844f88d87195a3c025edcd3d1a86170482b8c019b2a34b255ecdb9173a2af46634bdda01232ac33d859718022f72779c4971be534066408db49bcf3a1c6f38c7d18fe3c842b28f8897d7330c5f54c01980235327b5cb851f11415e69e90091a8617046978f6b20ad38b669e8e2ca04f409c69ecd3d20130f5463dcdbf18f6402468085c11b2a3bcc8128bdb1f42352a804cef3204a2f6c8048a7f21e2277c5d68a5d1ba6389a5d6cbad13be3bcc812900914fe43c445b8bdb14e63bec5db8fc3152a389c52a8bc11e4e329c05e8fe49e4f277c6ea8bad1de640948048a7f21e222dc5398efb176e29547f282871e462e047934fc39b7e3f0c8048a7f21e23bcc8128bad116e3bec55a8bdb2122399c507904c952b402453f90f1175a2ad47799025116e3f0c54a8aa31ccd2eb64ef8ef3204a402453f90f1116e2f6c5478bad14ba389c6158be8975b36fc8048a7f21e22a3c4ef8ef3204a22dc5d68bdb183a29cc80f8efb1d22294452a8bc1180a329c5308fef19421bbc7038d4b20fe36a48268ab117e23a847338c211e7a3ad47cd8eda980b36fc8048a7f21e23a4452a8a5114e63bec7798c1d203e36e454789df204a22dc5ed8dd51942381c6a5907f180a402453f90f114e63c9c7799025116e1b045588f3a980b301461a904d15623f947508e611cce0a1c75a8cc705d63c8c76d9095185a29a47cd8eaa9c0f30ac0ce8e069d2329cc77d8a8f1de6409445b8bdb1c4e30ac703826f1562398277dcef3204a1b2c2fa8eb494ff3f0c6b3900914fe3f0c77d858d1d22321c4ef8fee990f402453f8fc31df634545ed8c871c4e3b648418dbf17b6321c7138d4b1b3e29646df8bdb190e352c6ca85c11a863f0c5c881451e2640cc8048a7f1df616347888ce9118e35945808bf9056a35647799025185a0b345ff8c8d1cfd2966791828720fe29647934d9f9b7e30746dc8a73201229fc7e18efb060a367c5ed8c871a9636542e08d431c4e3c4c5c88ef3175a4094835907f1b522fc46108c1f18d6371479390c5198e3a6477f898f164a356260fcdbf17b6321c6a5900914fe3f0c77d83051b3e3bcc5d68e2720d641fc6d48bf11782329c52a8fe514a23c8c60f8f269d23402453f8fc31df616344ef909897f32fe47484c879de640941798c2b1c2941ae5e08ca714aa3bcc8128a5d1fca3074643906aa0673c9c6df900914fe32ac7898ef3175a40945ed8fc31df6110418282031b3e40cc5bb8ef3204a30d48048a7f18560bcc5448abf1d5639e45688c8f13e232dc75a8f5514e60bc452e4b779a962ddc60e8a73206e309c6108a30a06f3a646ca85c11a8634f465590331de6409461a8bad1d5639dc55490371de62eb48128db7131e28c281bceb51e021fcc0608d59119e176c81b8d4720fe1dac61f4a31a0fe30fe6d48bf09d333bcc81289f11d3140ce7799025186a2eb45ed8d2d1c4e30ac17990331d562fc42388da920fd3bce6df8ef3187e41fc5ed8d4b1e4e40245188e7117da43c2518cd251b7e2f6c7798c3f20fe352c5188a4f198234b463d8cfd1bb634048028dbf1de630fc83f8bdb1a963c9c8048ac11a4a402453f8c7b1de633f461f8ddb1a023be45188fc31df6231c69f8c6718e52b065f690f0a00b2f04653867b200a40446504c3f9b7e3f0c8048c3f21e22e445608c6d202637145ed8c7b19aa34042e08a7f218a31f46c88ed0987f36fc5ed8c7b19aa34042e08d951a962fb47934cd5958231b466a86ef168a3eec3d5846f192a40242c68fc3187e43c46468c5f0a621d346ab86a90cf632ac77c8f27218a2ac45628c7d1d1232dc5bf8a9f14e6296c75a83cf215616047854b7fa01229fc7938bdb16fe37845398a5b1d6a342c59b8caf01c21e846518d471d7a365a66acdbf1aae165c33d8ef915823c9c5ed900914fe335460c8c7d0456437486290f118be06940068a13218238e469f8fef213234e458e8bdb1bc12c7658e90450fe635646a185c11a62125c7f04cd59f863be48048a7f1aae165c33d8cab15823c9c5ed8cd5218a2b147e88fc91fda32b461e90091f863be453f8ac11b2231b45ab8d570cf6165c66a90c51fda31347f58b391fa2359c6748f110d52051477d84411b9a0c141018d151d9a34fc6718f6119ce3d44579846f1d1239045bf8e851d7a36946784c3da1e22a3c55889df1bc242645398a5b1d6a0f3c7308497155a389c6988c3d1c152fe645a8bf8a1bb2b046ab8fc31722051486e83051b3e34548048c7d18be3b9a6abd0091f863be45608c6d18e6)) (q (ReplayFast.packedGroup 6 0x350c2e08e8519222a246f28c291b7e343c6008da918c2163c3618ce5001a1bbc50990f51f0a38e458d8f1715f62f4457b84410a462e546ae8d9721a63d1257bc6ef1e2e2be457b836f18c22d145ab8b6b1e3637446298a2a9dbb36a476e800d0dde34547f84fd79d0a277c6ea8d430b823f5c65d8df31b2a3bcc5ae8d2d1562422461b8fe518520a1c6004fd79d0a277c7eb828714673754600901119413f5e4ef8e851fae28cc7428dd51a8617044ef8c6d168a2cb46978ae91fae42bc5558aad217a2a4c5ee8e2ea17b31b45a28b2d1e8a402433d8e2e9467198469d4a939a8617045498a3f1b2a34b45978ca1146642f47d58deaa17b42f47594e2f9a8617045a28e2f1fae125c5538cb11fba34fc6d486c3111e003468a8f89170a2af484f4fd79fae30a41438c00985330a470a4fd79baa350c2e08c6d168a2cb46978ae915263f5c0ce8ca09a7f2d146368d0f1a1a3eec00686ef14263e1471c8d3f1636379c78b8af91b4d34f65478d069b9f34f46e750fb9a7a43ec82f4fe59c5a3f92692cd251a7a37b2812cd251b2640940ed8aba9b7f3f846df4b679a7a2d9a7eecfdd1a4931ee63d8da295ff34f457f4ed59a7a3b52621cd3d18863492804d0091be9338669e8ce09a9b40246a64bd7a04e38b45eb4f459a7a3d126ffce2d1bfd350e69e8d42a05734f48154d97a012365a69dcd3d1a7532868138e2d194134366868d249a1f343c6924d4b9a7a36fc6a185c11b2a352a742cdbf1a7a277c6ea8d430b823a146588dad1b7e34f47428cb1168a277c6ea8d430b8231b46988cbb1be6365431e8b5d0bae34b46a58ba10226422469d8bd50d3a2c147d98f450dfa390c7e98cc31e412f5669e8d430b8234bc5748bd51e8a36ac7e98bea9a6334f46368cb1168a2d5c6ea8d430b822cb46988c4f154e2aac5568f2316a62d146368b571602314462f8eeb1f752d4e5a98d3d20123d145a28c6d1a262cb45ab869d1d0e44747d98d4d000e1bf46bb800d18be0a1c6008f8117fe44045b284af1b6a36825a9cd3b02262d4c7f5800d1a922cfa5a9d04316a634a47ce4f239a7a2a9c6588b4518da37546a185c1165a34bc5748f2314ca34f48048e2d204e2d146368d131a8617045968b571ad23a1c6008d4d17fe328453b8d951a59299669d8a6518da2cb46468c449b5b41dc5de8d951c0634b46a58c691b5a32ec6f98e1f178234bc6a98aa90226244c8478d3b06f22e3463e8dd8971b2e345748b7b201232ec66c809b1b2e19445478e689b5b34f463489df1a8617046ca8d2d1c0637645de907719622d145968aa91aa6244c8478cd70dfa35dc68d90f5198e209c00683051f763fc46ae81131a7636b48878e431f3936b669e8b451b5a34f46a185c11a5e2ba454d8c8d18d2313c64b8b57172a36246e38f1718ba2c1c82b89c31d3e3e7465591130d823e7c56e8e689b5b3d147218f9c971b2a6c3608e6898fb40241e78713198e365c5d78ece96f73d145478a7c9fd734f471690271a762d147dd8287191a3fac5bd8c0094cb313c6368b45165a2d5c5b68a6519ae1bf47908c7d172a371a59fcaa7001a1bbc59f8d151f122e345c38ec6a1b7357455e8bbe94ef34f46928d430b82343453b863521792f5669e8c97022634ec6b48bda9d0b36fc69e89df1baa350c2e08e85197637cc6ca8d2d1a96313c6348bd51a7a37546a185c10c7a2d742eb8ba11a5e422486d8ae91b5a22647cb8d3a9b5b2d7431e85d7211232ec6d68a8f1cf52f5683b8bbd1c062ac46a98913178234bc70f8c3715d22f5469e8df31a8617046ca8d2d20ee2f045a28b570dfa312469e8d2506f234ac37e8e1f1be6350c2e08d951a5a41dc5e08b45172e2ec45da8d9317a232341438c391e2e30048188b0917b2383c7a74c499e4a43d25eacf031a762a3c75b4e859b7e34f44ef8d430b823a1469e8e2d204e2d145ab8dd51a8617046368b2d1a62313c5ea88991246077469d8b3f1f7632347f58c45050e30045bd904297ab402469e8e2d204e34945538c4f1baa350c2e08b4518da2cb45ab8d1317aa34f45a28c6d1a262d5c6248b4518da2cb464b8d6917b631b45a28ced0d3a11bc70c8fb2989334ec6248b0118a2317c7758fba989334f48048e2d204e37546a185c118da2cb46978ae9189e325c5ab8bdb151a31246a6886320923284540857d191a3aca5eacf4517aa35346408c491d0e300469d8e451942304c7b58fbb191a2bba742cbbd1b2a352c7018e85150635746a9818d1a762ac483b8a8f1d6e3e72792cba7174a371a61bca9b186d2f065e08f9ca113410c7ce8b6d21112e866428bc117423ba26d6cd3d1e8a36b45828d3a9783409c7168bc12146163c0948f251f4a3f92742cd3d1c06277c5a28c69165a37645de907716ae354c66b908f21ea331c37e8d771a3633ac00683051f763fc46ae8ab11d0a3e747218f4515fe1404866510f9a7a1a747a28aff08de443a742cd3d1a8617046978ae91536348c3608f9c9c072e645ce90f496f732841b68b7b1c053fae69e8d251a8617046874c459a7a38b48138dd51a8617046978ae9208620b472a8ca0967f4024553800d0dde3aa47c48b3f157a371c6ae8c8116c235327b5cc4f001a3dac3774aef94ee343a743cc4f1902165c74386fb0a623dae6bb8dc714ca3daa6dad009195603ac6da4f239a7a38b48138b4518da) (ReplayFast.packedGroup 6 0x3cd47c64fb192263ec27c6cc6916961bf43778f8c9b5336a41348d71001932fe4c18cbe988f37546a18c471d0a2bac6ed8ff91941311e7428c4713be42046a18aeb1bb632ec6a185c11b2a34b45458c8d1f8e3f148618c0f01fe2f6482590eb1a0942066a18e8513be2bac6ed8d4b188e32ec2e08a8b2102318c6a18aeb1bb631c48058cbb1516350c2e08d951a5a405c8618fc517b2246c51e8eb2a017402c5744c639b2a34b46868c6320162ba480b90c31f8e3f145ec810901fe28f47af9023159e40b2805cf45160232ec8408a8b1686313c6a185c11b2a34346968269201630046f486fd06f236f46958c8d1f8a325458d8f1715f22f446d38bb11e4231dc5d38aca988f3a146a189df15d6352c6ed8c4720ee2ef46a18e8515d6376c6178abd169a32c444c892303ba34ec5df8db915322ad43a78e671a46294a5a6cd430b8230bc6ca8d2d169a3a145758ddb213a350c2e08abd1b72419437e83791aee36f437d8f6f1aee1bec37e90991a8617046ca8d2d18fe418c5738ccd1f39418e54590631cc6343483a8cc69edf3c7c6468a8b20c6398c6868f6f198d41966a185c11b2a34b48328b9f1b66300284ed09d180241946bb86fb1a0235346468d430b8236546968e8515d6376c5e990a91a522f647ce901921852ef65de8e031bb232c45418b4721f537666a185c11b2a34b46ec8bbd1a962d348898d5d17261bf41bc8dbd1a562a2c84e8c0118de42246468df91f7a343464a80ff04d22c6c6638f1705262f425c9cd4b20ca42746005077988e350c74289df15d6376c6a59077157a2ef45c9892303ba3a6c37e8c8d173e2efa5c9cd430b822e4c6868c8d20c541de6238d431d0a277c5758ddb1a96170483b8d4315d6376c6a58bef1a5a3c2469b8bf297df352c5f78cb1124607746a98d5d191a32925f7cf451a962d346a185c117de350c2e08d4b213631c47a28b4d19da1a742a5846f1f663f2c1bc8c8d160e2c246de90631afa343284dcd3b213636cc60090651aee1bec6808b611a99426e6a58d430b82418c6868b9321362e645ce86fd1f2e2d925f7cd5d17de0c1468d906517c630046d9906297c7426c8148be2a0ef36547018d2d20ee2a0c6ae8c8d156541de6a185c11b2a34b483b8f45169a3a145758ddb1822418c5598d0d1aba426c67c8beea2272ef454c8c8d1f7a42248898a7d15be3374811509d9b664272529c1db173530be6a18e8515d6376c6178cb11132248c0ee8d3b1aa635743a78a5315322c5a617cc2f1a5a350c2e08d94985f2d346a18e8515d6376c6178ec71b66300483286fd21322b9c8444ec79d8e350c2e090631a1a426c6bb86fb19ea2a2c6f1910b17b204245208bfa99eb30046808d4d21522f6444f8cf52186419c7ce4ec79aba2f4e6a185c11d0a2bac6ed90631a1a426c68d830517a62e1c5c28ec697a7350c2e08e8515d6376c8318d0d1ace2f4c84d8d770df60de46de86fd154e340478f90ef1ede3c825e9cc01213b29745458c251bc642745e98bd91b7644147118f370bb92e7e6dc8a8b1a8617048318e631a1a331c1348b9f1bd2076c84e8c00982336cc60090650dfa42645738f9c95672a2c731902303b62acc7e390c318222f645338f00994b294c5458e631f8a32946614db39bc636ca623cd431d0a277c5758ddb1a9617045748c47177a36547018d2d17ea2a0c6ae901715892fd66a185c1188e36545de8e8513be352c5fa8dd51a8617046ca8d2d1bb22ef47428aeb1bb62ba454b8f451686349484d86fd1a3642641828ac3158a35745c88ec7052643947de4ac5952e398c8118ac503b6364c8618a3d17b1364e6c9902515663f1c7e281092059398e07f88351f89311e4ef8c471a9529ae54b826714d6099c54b8e6294d729ac5ec4ae99baa350c2e08ae91a5e433c6ce4e6387ea398a623cdd51a863a142e08c471fca226469d8ddd1b2a34b27f2cdd51a862bac6ed85c11b2a34b47f28d2521c6328c0c289110206365c87f8d291f39311e6ea8d431d0a2bac6ed8a8b0b822a9c6238cb11132248c0ee8d3b16d22af46ca8ee3177e34b46428fe515860d1c72a8ca096d3354c6ae8f091562294c6968b691ccd311e6ea8d430b82311c55e8d95172634b46924c47968637546a18aeb1bb62fcc6968fe51a4a311c7a28dd51a862bac6ed8a8b1fca34945c9909b0dfa346c84c8305158640746ae8ab114a6430c5ec8a671ebd311e5c9909b1a762e1c5c286fd1a3642641828ac31d8e32847148d5ca06b37546a185c1147e40d46234bf59baa350c5758ddb1a5a3f946928ddd1a76426c37e8d1b21320c145618bf51b2e3b2451f8ab5030a353a764cd5d0c2e01ac76450e3947e2a2c8718bd907ea39746504ddd9fca37746504e29868e39525f9cf0917262fcc8444b9396863d146388c4f21361bf41bc8d771b7a1bec5c98f1f0f963dbc7144b93a13231fc5c990751b8e31dc7904b69868e3f92692cd4315d6376c2e08fe51a1a349460d8bd894a720d45294e299c523c82666cb69199943ee6ae8d3b156a1d3c54c8d231cce076c8114a5383b6330a742ce852056294c87d89df21453a166ea8d430b82277c7428fd71b2a34b46488cbb1be63bcc70f8c2918022ac461b82871fc932467eb8e03177a3a144ef8d53192232c424b8d5d1a861704519858f1dba3f72648cfd71c062ef46a98b4513be))) (q (q (ReplayFast.packedGroup 5 0x244c1658d0d1eaa1dac24a8c7a997f0a1c6004dd59a761f6c31d8eab185a0a1c6004ae9965a277c5748cbb1baa350c2e08d951a5a32fc6a185c11b2a34b459689df1e8a31a45a58b57189e2a9c6238cb914ba2cb44ef8ae9151a32ec62388b71562398461b8db894bb29742c789c31e9a2e4477686fd1aee346c6e34a5d9baa2ba45468a5d194132fe69d8cbf18423e72745ce8b1e4a3f6a86dc69d18d22d2c86d8b590aaa112c8378d531f662e1c5384ab999762c7c69d8ab9116e2a3c69e8db91cc1359e81a8cbb188e2c7c69d8c6916962d5c6278aa7197237546b38daf188e37546a185c1116e36545db8d2d1b0936be7ce8daf16962d5c6278ae315ca2f1437e83791f522e2c78c8f1f08162ca45174daf95d224446d78e2d204e23d47ac4daf98023d346d7816d010e1bf468d8ee91f522e2a81ac9df206a0a1c6008c47163e34ec6d48eb7163e34ec5a5911d087e1a7465c88b7209a2a3c8698d071932365c1ef9043031a22d47254eb79d6e44146238dd51a8617046ca8d0d1a5a2f6429487c11a4230247378ca09a7b32e445b8d3c9b5f270c7768b7921b540d66a185c1206a277c5748a8d1b2a34b46d789df15d2311c58f8fbb1a7536be6468eb7122236bc51d8bd90faa2a745fd4cd981362c046348b4b16ae313c34e8cd91692244c50d8b1503953d364e1858f18d22d2c5ab8c4f154e436c489818d1e061bf41bc8d771a363d346958827061a362459a8ba71cca2ec45d78bb51d9e2dc27cecf9d21122d646944db9a0864224489818d1e0636e463e8378965b31a45a589df165a311c61a8aa720562bfc1438c01185a2d1469d83fd1d421f6c7558ad11d6e27c46618b9b1aba335c6a9502b9baa350c2e08d951a5a31a45a589df165a40ac7a28ae917b62fdc69d8c211c52335c8214e2997ee34ec7148dd51a8617046ca8d2d13be34a47ce8fd919412e6e5cd8db89d6f410c7ce8cd71a513a8665c88b715622a3c7508eb71c2e3ad47ce4b459e8a31a45a58b57189e1a742608b451e0638047548d0298433f646504e299baa32846468e2897ef2d2c6238d430b8236a46868fbb17ee30847a28c691aee346c0068305211a40746948d5d1f3a36e455e8cc71dce24744c78cfb164a35325fbcf031dda436a7ddc8b715623a8461b8fbb001a35dc78190429f7731a48468cc71b72422261bc897186d2d165808b57168a1bf46bb8d1b19d62e2c00680111f7642347238ee9122e2fda6e3c8271b112cae6238c8d165536266c48dc71e2e2e946e188cf1cd929765748a5d1e8a300453190569fb320b47ec8e54997f32fc6234a6394c6431c5ec4cd798d22d2c13a8cd71f62) (ReplayFast.packedGroup 4 0x405c60d8d0d04d22e8c69d90d1105a4222645cd4319162f626ffcd4319152d9e5878b671bfe17048578ca69da73b4c76acc4713be3b5433b8c4713be3b5405e8c6915122c346508d451c1240445978bd70eaa28fc2a38eb29943277c6348ca120223002586cc4713be3b5433b8b0d188e33847a289df1daa31a405e900898d3277c6a58ed5188e31a47f786fd16863dec7818c4116f13dee5878b11188e2d0c6348fef0dfa3dec5b18e3f202a31d47008fb71883311c7f78989017a19dc6204ed5988e3b548704c75961e311c63a8c69189e09a46038b2116463b8476f8b8516ea3b8a80acc471fde1bf44c485f11c02405405e867718812c365868c4694c329846234b0f961e311a63acc75188d2c465888c47988e310c61582f31c29310e6238c43151611c45cd908895172a2c6214b9b803e062c5cd4d839b062f6480b8a3d1b312a2e5458c47184e32347e34c439a96310c5968d67206a311c58f8d3b18d22d2c5ab8c4f197233cc0948ab921b62db47818e8b0df92cb67a28b2d13be2ba465d8c47186a3e746238aa7116e2ac45478e610e26365c66c8d3b16560a1c6004f9d9f3a375465f84c10d3a350c2e08c69025234bc5808b4b16ae313c6238c35154e30b40428eab1cee32c465b8fb30dfa0de46758b8b1b7a00448178e471e82)) (q (ReplayFast.packedGroup 2 0x2c3e5878b11188e29845a18fef0b1a1bf476b8a2718de2af45b38d3b20aa06340118b729a7734ec7a28b111daa289c5b38a3f1bfe29aa7a2cf4519163b5454b8b4308d2227c8618fbd19763b4c0ee8b911fed31be5888b0f14c23b546238d430b8231bc5a18fef0dfa289c6e78d95194e34b47fe8bd9152e) (q (ReplayFast.packedGroup 1 0x3d7476a4d4b9a96277c76a8c471802378c530ca611915311e1838c469a97277c6a58b1114c23b546a185c1161e289c6e78b671b2a2c646968c251b05) (ReplayFast.packedGroup 0 0x29846468d4a94c3277c5304d4b9a96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000100000000040080060000000000040460000000040400800400000110 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000100000000040080060000000000040460000000040400800400000110 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [4,8,34,47,58,66,101,102,106,114,161,162,175,186,224,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b50,b51,b53,b57,b80,b81,b87,b93,b112,b121]) rfl
