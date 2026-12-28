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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4292929)) (leaf 615)) (.fork (.fork (leaf 132503030849709) (leaf 53975463)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4506029) (leaf 461630923525)) (leaf 931005867666333555936184696888)) (.fork (leaf 4432411) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 85222151577731)) (leaf 105015105675311)) (.fork (leaf 57662313) (leaf 4358465))) (.fork (.fork (.fork (leaf 43756789853) (leaf 643)) (leaf 970605442699177659059233914888)) (.fork (leaf 140204713140347) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 16084238292916330507)) (leaf 4505993)) (.fork (leaf 822053845287203943693542834188) (leaf 4456919))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 46734412161093)) (leaf 250)) (.fork (leaf 132505178595533) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 970595771292620742025836265480)) (leaf 45631544647683)) (.fork (leaf 57105189) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4358455)) (leaf 55433817)) (.fork (leaf 100615985488007) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 396258910933)) (leaf 54303183)) (.fork (.fork (leaf 4276601) (leaf 4407779)) (leaf 4325717))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 457335431929)) (leaf 926053502972486242928262037558)) (.fork (leaf 52212482138) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 443375084243)) (leaf 62129454227497)) (.fork (leaf 1247920940039705221736103870584) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 450892194535) (leaf 464584073995)) (leaf 87421577486363)) (.fork (leaf 85214231748619) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 881482221023039860632889884708)) (leaf 132505178546321)) (.fork (leaf 4489679) (leaf 4506087))) (.fork (.fork (.fork (leaf 51681423) (leaf 62125695688749)) (leaf 56138415)) (.fork (leaf 4210975) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 123709085556937)) (leaf 629)) (.fork (leaf 127007083520135) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4260113)) (leaf 673482905652448238364382052360)) (.fork (leaf 132507057627309) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC false 8 17 4 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1158785629216065251710269030484)) (leaf 122606352326811)) (.fork (.fork (leaf 56548065) (leaf 109410601984131)) (leaf 428072395559))) (.fork (.fork (.fork (leaf 455724622579) (leaf 58219437)) (leaf 70927023743073)) (.fork (leaf 4358441) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 131403384938543)) (leaf 443509318355)) (.fork (leaf 464852542219) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 388607566527) (leaf 53332555702301)) (leaf 67626341195803)) (.fork (leaf 138003407855771) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 39058595863)) (leaf 99509627953173)) (.fork (leaf 812149115309177476872504115208) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 435992208065) (leaf 23641312026627)) (leaf 123709890928845)) (.fork (leaf 458543538941) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 107212249784323)) (leaf 4358525)) (.fork (leaf 1143928535577249675705230868558) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 141303419248833)) (leaf 39033669476355)) (.fork (leaf 106114751783085) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 3 6 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 123709085573325)) (leaf 4325759)) (.fork (leaf 47834058006599) (leaf 5021748))) (.fork (.fork (.fork (leaf 4227393) (leaf 4571571)) (leaf 56892171)) (.fork (leaf 4506031) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 69827243663455)) (leaf 439079592649)) (.fork (leaf 50601672770) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 58384705)) (leaf 732911280207620468745741565960)) (.fork (leaf 4440461) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 841863304062557166928214507588)) (leaf 134705812644067)) (.fork (leaf 4522423) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 443777786579)) (leaf 4440493)) (.fork (leaf 55073325) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 454113813233)) (leaf 4358529)) (.fork (leaf 128106594902153) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 42682916941) (leaf 1262776220732490710621275799678)) (leaf 70927023808625)) (.fork (leaf 114912858284177) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132506252353741)) (leaf 114912724033613)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 103916265447477)) (leaf 4522419))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 123709622460577)) (leaf 105015105904687)) (.fork (leaf 120406926319643) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 109411541508227)) (leaf 57730333810761)) (.fork (leaf 34636696870935) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4440525)) (leaf 4456945)) (.fork (leaf 4555201) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 441898509007)) (leaf 827006209981051255601953816590)) (.fork (leaf 141304224751841) (leaf 460288582399))) (.fork (.fork (.fork (leaf 55450203) (leaf 1049843277800703140339202981928)) (leaf 4555235)) (.fork (leaf 70927023611969) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 123705863954585)) (leaf 114912724066449)) (.fork (leaf 68727060930605) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 4292941)) (leaf 35736342700049)) (.fork (leaf 437603017411) (leaf 70926621139033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4374811)) (leaf 99517413531813)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4555257)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 4292893) (leaf 85221748859011)) (leaf 4596271)) (.fork (leaf 121509793800269) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4489645)) (leaf 639)) (.fork (leaf 140204578660475) (leaf 4276553))) (.fork (.fork (.fork (leaf 58384741) (leaf 54843921)) (leaf 46440415236)) (.fork (leaf 101716973658265) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4473337)) (leaf 98)) (.fork (leaf 96214716899367) (leaf 4424073))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 106115557138605)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4424129) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4358445)) (leaf 822024830477183337389646970892)) (.fork (leaf 1005271995260933923337441165334) (leaf 4243813))) (.fork (.fork (.fork (leaf 53017886822) (leaf 123709085573321)) (leaf 4506063)) (.fork (leaf 80814775779332) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 12 3 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 42280214599)) (leaf 68726792233005)) (.fork (.fork (leaf 4489697) (leaf 47832447000599)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 53598585) (leaf 4342041)) (leaf 101717107974313)) (.fork (leaf 4588027) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 56154801)) (leaf 4440573)) (.fork (leaf 127008828317795) (leaf 53401953))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4506057)) (leaf 4227357)) (.fork (leaf 105015105871919) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 51132727140421)) (leaf 1015176725534081272640691126410)) (.fork (leaf 70927023349823) (leaf 127008023109831))) (.fork (.fork (.fork (leaf 4407727) (leaf 35736342732825)) (leaf 96218475782191)) (.fork (leaf 53959077) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 14844950634499)) (leaf 131407277777123)) (.fork (leaf 4235779) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 1129071441495734758279226654792)) (leaf 4260225)) (.fork (leaf 51861669) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC false 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 478275953455)) (leaf 136905372803303)) (.fork (leaf 623) (leaf 4227441))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 34636696870927)) (leaf 55056939)) (.fork (leaf 18143888236565) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 55630449)) (leaf 136904298930377)) (.fork (leaf 1079557465668652625655670014100) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 49796268086) (leaf 1158785629363652716749034913876)) (leaf 58384669)) (.fork (leaf 1059748007188411278803332268172) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 124807791796355)) (leaf 139103322218701)) (.fork (leaf 55528894341157) (leaf 4473289))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4555261)) (leaf 455590388467)) (.fork (leaf 4424105) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 469148033815)) (leaf 140200686117039)) (.fork (leaf 132503030833297) (leaf 58384765))) (.fork (.fork (.fork (leaf 53565813) (leaf 106115288703129)) (leaf 4522391)) (.fork (leaf 1119166712108040132263515553860) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 54712833)) (leaf 434515632827)) (.fork (.fork (leaf 4325683) (leaf 926053502972490749277473914966)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 4538837) (leaf 140200686117047)) (leaf 127005875314855)) (.fork (leaf 4456905) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 40266702889)) (leaf 4588031)) (.fork (leaf 575) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 53926305) (leaf 4456841)) (leaf 1138976170883411369896696709196)) (.fork (leaf 50059209) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 101717107974297)) (leaf 29140078370853)) (.fork (leaf 21441483431939) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 50419701) (leaf 4325715)) (leaf 139105067163771)) (.fork (leaf 62127843385361) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1138976170440675999679115264076)) (leaf 4260161)) (.fork (leaf 141304358969569) (leaf 51140685))) (.fork (.fork (.fork (leaf 47814327) (leaf 437468783299)) (leaf 110510650499207)) (.fork (leaf 35737953558581) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC false 23 8 (by decide))⟩⟩,⟨⟨⟨(monoC false 5 3 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 141303956250849)) (leaf 49305453)) (.fork (.fork (leaf 58384665) (leaf 140204577906811)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4571575)) (leaf 861672762837928402911926845468)) (.fork (leaf 631) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 62127843434573)) (leaf 1084509830362490931464203714614)) (.fork (leaf 58384725) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4424185) (leaf 4374849)) (leaf 14844816416771)) (.fork (leaf 136905372803273) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 451026428647)) (leaf 1247920940039705215139034103928)) (.fork (leaf 100617059377319) (leaf 43085619283))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 68726792429613)) (leaf 671)) (.fork (leaf 56908557) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 72019286745091)) (leaf 110512261111943)) (.fork (leaf 53823291506) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 54499815)) (leaf 5218911)) (.fork (leaf 56531679) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 135805324288227)) (leaf 141304358772929)) (.fork (.fork (leaf 7194383321030331514884) (leaf 112705378295877)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 42817151055) (leaf 96211495673871)) (leaf 48933703852103)) (.fork (leaf 58384693) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1163730740281207899548793618518)) (leaf 136905775440087)) (.fork (leaf 64328477483107) (leaf 4325687))) (.fork (.fork (.fork (leaf 4538779) (leaf 4465183)) (leaf 4358451)) (.fork (leaf 70926084153425) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 708149458509379421723259224078)) (leaf 4587977)) (.fork (leaf 673482905652448238364382035976) (leaf 4235779))) (.fork (.fork (.fork (leaf 57285435) (leaf 5021876)) (leaf 18144022437905)) (.fork (leaf 655) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1218209169838954549289179250796)) (leaf 51944013910)) (.fork (leaf 136905775308983) (leaf 4440565))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 119311441666201)) (leaf 141304224751809)) (.fork (leaf 123709622493385) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53331750363153)) (leaf 62129453998121)) (.fork (leaf 42334217707533) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 54696447) (leaf 141303956119769)) (leaf 1109271653573455062324326301760)) (.fork (leaf 123709622509721) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 66528037642341)) (leaf 4530727)) (.fork (leaf 99516339658901) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4571585) (leaf 65427317907527)) (leaf 4301323)) (.fork (leaf 141302345244833) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 95110776004621)) (leaf 55253571)) (.fork (leaf 4571529) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 58039191)) (leaf 69827243728959)) (.fork (leaf 935920755438411884356153589818) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 53221707)) (leaf 461765157637)) (.fork (leaf 4588017) (leaf 4522489))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 136904835899561)) (leaf 15976151900248694787)) (.fork (leaf 138004481663099) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 72019286777859)) (leaf 48174819)) (.fork (.fork (leaf 130307497500845) (leaf 585)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4538831)) (leaf 140204578889919)) (.fork (leaf 47111585806) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 35736342749209)) (leaf 45501833335)) (.fork (leaf 140203907735727) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4571523) (leaf 123705863938201)) (leaf 470758843163)) (.fork (leaf 4325725) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 99517816152117)) (leaf 57645927)) (.fork (leaf 123709622509781) (leaf 475322802985))) (.fork (.fork (.fork (leaf 42145980485) (leaf 97318389293101)) (leaf 452368769771)) (.fork (leaf 16079734143533146123) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 67626072694811)) (leaf 130304007577645)) (.fork (leaf 45636067449) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4309255)) (leaf 4391281)) (.fork (leaf 1228113899115955198964373258352) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC false 7 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4522393)) (leaf 4301323)) (.fork (leaf 1119166711812874212685653246020) (leaf 452771472107))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 139104664461493)) (leaf 131407143362735)) (.fork (leaf 1228113899115946189564484649072) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 61027123585067)) (leaf 140202833862815)) (.fork (leaf 70926889607261) (leaf 56498907))) (.fork (.fork (.fork (leaf 4571561) (leaf 137997098901595)) (leaf 4522465)) (.fork (leaf 35738356211759) (leaf 47994573))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 58384753)) (leaf 70926889607285)) (.fork (leaf 132506789404841) (leaf 4424141))) (.fork (.fork (.fork (leaf 54352341) (leaf 46173003905)) (leaf 473980461859)) (.fork (leaf 48856629288) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 114912724066501)) (leaf 141304224555201)) (.fork (leaf 641) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 55614063) (leaf 127005338427527)) (leaf 476799378221)) (.fork (leaf 4424161) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC false 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 92919001391241)) (leaf 139100905971885)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4276581)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4506097) (leaf 15971647750865510403)) (leaf 111610833232003)) (.fork (leaf 70927023825015) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 35738356146207)) (leaf 693292364427837485998026178568)) (.fork (leaf 408608449269) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 140203907735783)) (leaf 44535523156043)) (.fork (leaf 4432411) (leaf 50239455))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 88521223397525)) (leaf 129208120270947)) (.fork (leaf 113811198697607) (leaf 53957525620))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 88521357615247)) (leaf 85218258313243)) (.fork (leaf 101716972740661) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4538849)) (leaf 663578176264681548157429039108)) (.fork (leaf 96214716899371) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4358519) (leaf 87421711769627)) (leaf 123709622067353)) (.fork (leaf 1129071441495703231432567619656) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC false 18 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 70927023743041)) (leaf 457066963705)) (.fork (leaf 53205321) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4489723) (leaf 56875785)) (leaf 4456953)) (.fork (leaf 105015642808479) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 66524279136309)) (leaf 4292939)) (.fork (leaf 53008689) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4538769) (leaf 135805726941411)) (leaf 4309293)) (.fork (leaf 4424149) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 802244385921482852506127581188)) (leaf 911196408632676376074215096368)) (.fork (leaf 136905641205941) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4571543) (leaf 693292363247137775041065943048)) (leaf 1084509830362490931463398277174)) (.fork (leaf 130) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 62126769446957)) (leaf 445254361817)) (.fork (leaf 99509359501333) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 33538661785629)) (leaf 43488321625)) (.fork (leaf 4522421) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 127008962797667)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 67626206978075) (leaf 30239724199943)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 673482905652448238364382052364)) (leaf 62128917192777)) (.fork (leaf 426461586213) (leaf 48551697)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 134702859460661)) (leaf 66526426865737)) (.fork (leaf 68725718556701) (leaf 4374825))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 66524279119897)) (leaf 53582199)) (.fork (leaf 4243835) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 55974555)) (leaf 53778831)) (.fork (leaf 469013799703) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 4325757) (leaf 55040553)) (leaf 841863303177095435342177665044)) (.fork (leaf 931005867408065628105368862776) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 438945358537)) (leaf 46843117578)) (.fork (leaf 66526426865689) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 110512261243017)) (leaf 41877512257)) (.fork (leaf 635) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC false 28 57 9 (by decide +kernel)),(monoC false 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 18 6 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 648721082183211673325238550535)) (leaf 4407759)) (.fork (.fork (leaf 136905775554777) (leaf 4456849)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 44535522664463)) (leaf 400957104865)) (.fork (leaf 95117218521101) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 49125207)) (leaf 4407783)) (.fork (leaf 1049843277800734667185862017064) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4342099) (leaf 47380054034)) (leaf 463241732871)) (.fork (leaf 48933703852101) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 55531042054213)) (leaf 48934106603603)) (.fork (leaf 44535388905489) (leaf 55777923))) (.fork (.fork (.fork (leaf 4325659) (leaf 86322064891931)) (leaf 136901614280857)) (.fork (leaf 88521223397517) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4325753)) (leaf 4210999)) (.fork (leaf 66527500738601) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 4440533) (leaf 1105924)) (leaf 106115691372703)) (.fork (leaf 86322065793051) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC false 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4391293)) (leaf 66526426767385)) (.fork (.fork (leaf 4374801) (leaf 390218375877)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 140204578889967)) (leaf 85214231765019)) (.fork (leaf 123709085556881) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 4522495)) (leaf 1143928535060736335292688089166)) (.fork (leaf 99515801968661) (leaf 42414448713))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 99509896421429)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4342047) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 762606125262424593148619816980)) (leaf 52229017165851)) (.fork (leaf 461496689413) (leaf 4522493))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4440501)) (leaf 52617555)) (.fork (leaf 136901614297269) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4243741)) (leaf 121510330736837)) (.fork (leaf 44535523123217) (leaf 442032743119))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 99517815234611)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4243763) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(endC h 40 false (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 931005867666333557035696324664)) (leaf 4227353)) (.fork (leaf 453979579121) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4563499) (leaf 577)) (leaf 30238650343447)) (.fork (leaf 4227417) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 127007486189767)) (leaf 1138976170883411369896697167948)) (.fork (leaf 134706081079523) (leaf 133))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 130304812884013)) (leaf 132505178595473)) (.fork (leaf 4391247) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 139105067032699)) (leaf 98416693764227)) (.fork (leaf 647) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 476933612333) (leaf 140204310323383)) (leaf 4473301)) (.fork (leaf 141303419248849) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 625)) (leaf 138004616012003)) (.fork (leaf 439213826761) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 85218258296859)) (leaf 4325657)) (.fork (leaf 52232775721031) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 137997233135739)) (leaf 4309361)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4243805)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 445120127705)) (leaf 66526426882133)) (.fork (leaf 464449839883) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 52642485)) (leaf 56171187)) (.fork (leaf 1134023806189555049689116655690) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 69827109511223)) (leaf 106113677910169)) (.fork (leaf 101716973494325) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 1238016210762704572061983604852)) (leaf 123705863938193)) (.fork (leaf 62125695672361) (leaf 681))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4342101)) (leaf 4571537)) (.fork (leaf 85214097530891) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 97318390276241)) (leaf 58384685)) (.fork (leaf 56187573) (leaf 55990941))) (.fork (.fork (.fork (leaf 4456959) (leaf 1228113899115955198962762645616)) (leaf 121510062301261)) (.fork (leaf 68727329169461) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 138004750229731)) (leaf 58186665)) (.fork (.fork (leaf 4243837) (leaf 4473257)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 30239724216359)) (leaf 52435179)) (.fork (leaf 68727597867061) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1257824460501553204927940493436)) (leaf 35737953542169)) (.fork (leaf 95115071037453) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 122) (leaf 132506252353737)) (leaf 792339655980340863884071403552)) (.fork (leaf 665) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1049828770395719859609753681960)) (leaf 4440531)) (.fork (leaf 4276505) (leaf 53746059))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4366867)) (leaf 140204444672231)) (.fork (leaf 4227429) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4292989)) (leaf 469282267927)) (.fork (leaf 25840603750407) (leaf 48990863402))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 931005867666333557036501762104)) (leaf 96218610196615)) (.fork (leaf 792339658304644129070137081888) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4440541)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 54663675) (leaf 4489665)) (leaf 55024167))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1124114240803434059977488121926)) (leaf 653)) (.fork (leaf 1158785629363652716749034520660) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 45099130993)) (leaf 69827243532351)) (.fork (leaf 137997233119323) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 47055545)) (leaf 1129071441495734758279361364040)) (.fork (leaf 48934106505241) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 140203773255855)) (leaf 464718308107)) (.fork (leaf 141302345474209) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4260209)) (leaf 70926889394241)) (.fork (leaf 583) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 46574649350)) (leaf 454248047345)) (.fork (leaf 4489725) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4489613) (leaf 132507057823917)) (leaf 4243739)) (.fork (leaf 51129237069845) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC false 1 3 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 48934106603545)) (leaf 4407703)) (.fork (leaf 92918464454791) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 58384681) (leaf 4522395)) (leaf 4391251)) (.fork (leaf 138004481728715) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1084509830141125496230477217846)) (leaf 955748349207967563039883952259)) (.fork (leaf 139103322218653) (leaf 405521064685))) (.fork (.fork (.fork (leaf 4506083) (leaf 70927023824991)) (leaf 72018749874179)) (.fork (leaf 139105067245805) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 50064736314)) (leaf 35736342749201)) (.fork (leaf 4587981) (leaf 56711925))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 50780193)) (leaf 25839664226311)) (.fork (leaf 58384761) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 141304224686305)) (leaf 985462536780692576485103419406)) (.fork (leaf 4522497) (leaf 437737251523))) (.fork (.fork (.fork (leaf 4424177) (leaf 657)) (leaf 55827081)) (.fork (leaf 4309317) (leaf 4489709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4309289)) (leaf 35736342732817)) (.fork (.fork (leaf 107211712913411) (leaf 473711993635)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 2163392811492445440261135065858036871672676356)) (leaf 58383297)) (.fork (leaf 4342091) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 139103322218709)) (leaf 51320931)) (.fork (leaf 4530727) (leaf 58384695))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53762445)) (leaf 52232238784583)) (.fork (leaf 47830836371463) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 43891023967)) (leaf 4506061)) (.fork (leaf 851768033450251791294590943256) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1247920940039705221737177874552)) (leaf 4596271)) (.fork (leaf 58399683) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 47240817) (leaf 4489713)) (leaf 4276521)) (.fork (leaf 35737416622125) (leaf 4407751))) (.fork (.fork (.fork (leaf 57056031) (leaf 66528305913909)) (leaf 435857973953)) (.fork (leaf 123710025162959) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136904298930391)) (leaf 53331750395977)) (.fork (.fork (leaf 130303739125805) (leaf 841863304062557166928214392852)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 649)) (leaf 99513654485013)) (.fork (leaf 437334549187) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 76424849481731)) (leaf 53332690018385)) (.fork (leaf 44) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 125909316690019)) (leaf 125909315919971)) (.fork (leaf 458812007165) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 51133264076869)) (leaf 58384717)) (.fork (leaf 58203051) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 56367819) (leaf 812149115899509319876720754696)) (leaf 4505997)) (.fork (leaf 30238247673863) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4440571)) (leaf 436126442177)) (.fork (leaf 4473319) (leaf 4456897))) (.fork (.fork (.fork (leaf 50599947) (leaf 732911281978543932467369508872)) (leaf 54335955)) (.fork (leaf 4309265) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4211039)) (leaf 35737416605737)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 56924943)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 50960439)) (leaf 55958169)) (.fork (leaf 130303739076653) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 136904835670185)) (leaf 58006419)) (.fork (leaf 48051224604) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 18144022454287)) (leaf 136903762026697)) (.fork (leaf 51132727140365) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4506059)) (leaf 132507192058031)) (.fork (leaf 106115691372719) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 53025075)) (leaf 911196409186092209084383756336)) (.fork (leaf 112711552868493) (leaf 4309251)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 87421577420827)) (leaf 47833655336967)) (.fork (leaf 58022805) (leaf 57826173))) (.fork (.fork (.fork (leaf 44964896879) (leaf 51129505521691)) (leaf 35737416605713)) (.fork (leaf 80823433846787) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 127004935774343)) (leaf 54494462076)) (.fork (leaf 4571573) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4260137) (leaf 4563499)) (leaf 48588161060)) (.fork (leaf 76425118900227) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 399346295515) (leaf 53286355050)) (leaf 123705863954577)) (.fork (leaf 14844279480323) (leaf 54483429))) (.fork (.fork (.fork (leaf 4391269) (leaf 141304224768237)) (leaf 49682331)) (.fork (leaf 473846227747) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4358523)) (leaf 40669405231)) (.fork (leaf 53795217) (leaf 4440451))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4268551)) (leaf 135805190037671)) (.fork (leaf 4497955) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 822053844696854088489839919116)) (leaf 673482905652376172523805573128)) (.fork (leaf 88521223381137) (leaf 4456873))) (.fork (.fork (.fork (leaf 970605443289473469417939566600) (leaf 458677773053)) (leaf 136904835915977)) (.fork (leaf 940910596906454227163330347068) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 10 20 5 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 4555259)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 120407060602907) (leaf 138003542139035)) (leaf 4538755))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 127005338443943)) (leaf 96214716899343)) (.fork (leaf 4325697) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 57072417)) (leaf 123710025179297)) (.fork (leaf 4440475) (leaf 4440517))) (.fork (.fork (.fork (leaf 4440523) (leaf 57629541)) (leaf 106114751766697)) (.fork (leaf 593) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 861672761804897222335639683100)) (leaf 68725718556749)) (.fork (leaf 4210971) (leaf 4243715))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 48934106112023)) (leaf 4358453)) (.fork (leaf 132506789388457) (leaf 123709890896033)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 119311307448473)) (leaf 4522491)) (.fork (leaf 443643552467) (leaf 44025258081))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4276569)) (leaf 57269049)) (.fork (leaf 57449295) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 673482904471784551806394269704)) (leaf 141304358985975)) (.fork (leaf 51407077454) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 46708883464) (leaf 123708011454617)) (leaf 4571547)) (.fork (leaf 4210951) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4522453)) (leaf 114912455172233)) (.fork (leaf 117111747322053) (leaf 4227345))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 836910939368709853920291733522)) (leaf 54680061)) (.fork (leaf 123710025212113) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 26)) (leaf 124808194449539)) (.fork (leaf 457201197817) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4587983) (leaf 69823216607263)) (leaf 74225826193411)) (.fork (leaf 123709085196433) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 43435608825863)) (leaf 123709622509769)) (.fork (leaf 31339638497305) (leaf 451160662759))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 7129)) (leaf 96218744414255)) (.fork (leaf 54532587) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 53385567)) (leaf 5014110)) (.fork (.fork (leaf 123709085573265) (leaf 55531042086981)) (leaf 172))) (.fork (.fork (.fork (leaf 470893077275) (leaf 136904835915945)) (leaf 53942691)) (.fork (leaf 4424133) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 123710025179345)) (leaf 127008023060679)) (.fork (leaf 4243795) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 120406926254107)) (leaf 139104127393965)) (.fork (leaf 70926889525345) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 47830836387863)) (leaf 54876693)) (.fork (leaf 444985893593) (leaf 4211015))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 141304358904033)) (leaf 132506789159081)) (.fork (leaf 52615425) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4227369)) (leaf 866625127531766708720460546126)) (.fork (leaf 693292364427837485998026178580) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 56515293)) (leaf 56351433)) (.fork (leaf 69826572574767) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 85214097530899)) (leaf 645)) (.fork (leaf 4358513) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4374829) (leaf 4325653)) (leaf 1049843277800734667185996464168)) (.fork (leaf 35738356228129) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 140202833862863)) (leaf 120407194820635)) (.fork (leaf 53330676293663) (leaf 478410187567))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 633)) (leaf 4268551)) (.fork (leaf 4538821) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4588003)) (leaf 57088803)) (.fork (leaf 106113677861009) (leaf 47245819920))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 54091759734)) (leaf 31339772813337)) (.fork (leaf 4555177) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 16084304263614980227)) (leaf 114912858317001)) (.fork (leaf 136904298930329) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 57465681) (leaf 980510172086854270676569718796)) (leaf 85221614641283)) (.fork (leaf 69825364418591) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f0c2938bc0981b2f0c3be8bc098172f042288bc298132f0c05f8bc0980f2f0c4c98bc0980b2f0c17e8bc098072f0c4e98bc098032f0c13c82a6950f2a1c5e14bff97860a4c5e04bfd81962f0a5fdc67d17852fe63ff8bc297eb1f741584bb9977215b41724be186b22bd45798aef17ba1dac4d1858314622f4c34c8be109852fde5b688b70cf614c45f6858d089a2fdc5dc8b6b17d20c8422d82e506ca15b423f8281023e2fd25fbc2d7076e0b925fac4eb03d12fb64478b6b17d92fce139876916ae2d6c44a4bf1848607a25f7c88f17db23e40f44be9976a27bc5678acd04ce05cc35f8bba97d72f445328a6314ba2fac5318a5d17ba0a5c5888b1517d218625f5c9a316262c6414b86190da602ca5f4ca2d0da608f45f3c98717cb160c4e24be39766222c4f18a6714ca01741f488db0986268c3d483c917c323d42024bdf9402298c52e84430c0200bc5ec4bdd97a20d64059876b0da6160c30c89c5163608f45164bc58b9e163422683b705c928b64ab8bb3111603a43d4807711b628b42614bdb97ae2f445ed851f130e160c42480b3177e271411e8077178a130c52b8b15052d2f16335851f130e160c059884917892f6e5e88bd71092147c0598a5b14c22f6614b8b110c312f5e3358bd183f22f5640f823d12ae2f4c5ea8a2d17a12f565ea82bd0e72207c193823d134601dc57884c297ab03a44458bb297a728bc5e8c9e31766236c5e7c7a911152f3616b83b708992f2e2218b1d162e280401786011793186452b8296978f10142614bc58c322efc58d89c5098608f403b4bc192aa2f025e1c63117831d3420f4bbf977e295c52f82971626268a5dfc61916222c6414b8a5913452ef621b8acb0ec12eee21b8b950ec12ee64ba8bb792222ed64f7834697671acc2d44bb18d8215025d7c50d0a812eb6489854097571d642a04ba9885e15025d3c3bb0a812e964db854097471a242a04ba1845215025cfc54107ea06aa5cec541055206aa5cdc5410f3206aa5ccc54110e606aa5cbc5410a8a06aa5cac541070206aa5c9c59f0c3d2e46106861e971f0f8430f4b8d80aa187a5c5c9db0c3d2e263ca86ab0a812e1e3ca833b0a812e163ca882b0a812e0e3ca84f30a812e062bb879496ff07ac3ca4b7d80721e525bdc9bd0f292de6348879496ef20543ca4b7589b21e525b9c2b30f292dc6238879496df1bb43ca4b6d8f2a06742344b6b8f2a0a642344b698f2a11742344b678f2a269c2344b658f2a200c2344b638a82070406d4b618a820e4406d4b5f8a82006406d4b5d8a82283c06d4b5b8f2a1e7c1be4b598f2a11bc1be4b578f2a037c1be4b558f2a21e41be4b5392d2187a5a8c2f90c3d2d3e3f7861e969b048430f4b4b9196187a5a4c58f0c3d2d1e100861e968b1c2430f4b4387a2187a5a0c04b0c3d2cfe1dc861e967b187c01a82a69677187c4d982a69673187c18b82a6966f187c26682a6966b187c11382a69667104406d4b3180fa036a597c95d01b52cb631d80da9657007406d4b298dc6036a593c36301b52c9642e80da9647116406d4b2181b6267c4374b1f81b60c244374b1d81b612fc4374b1b81b6235c4374b1981b616844374b1781b6083c4374b1581b60f8c4374b1381b6015c4374b1181b627744374b0f81b61e8c1be4b0d81b611cc1be4b0b81b6038c1be4b0981b622041be4b0786ae187a582c37d0a3a036a581c37d0306036a580c37d1252036a57fc37d0bfe036a57ec88906f92bee0e1837c95f328441be4af78dbe0df257ac37d11a20002579c37d040e0002578c37d07ae0002577c37d009e0002576c37d0d4a0002575c37d066e0002574c49b03552b9e45881aa95cb15d40d54ae383ca06aa570c9bb03552b7e34681aa95bb0c740d54adb80da06aa56cc2ad03552b5e23681aa95ab06ac512854095a706ac379854095a30dd40d54acf83560a6c2a04acd835626b42a04acb8356202c2a04ac988320a9a563c087054d2b164b282a69587191c1534ac185920a9a55fc7bb054d2af630b846895770a542344ab988d2169c3ca4ab78356048c4374ab5835623344374ab3835616444374ab18356080c4374aaf93fa0a9a556c15f054d2aae47e82a69553175c1534aa784960a9a552c745054d2a8e20b82a6954325841534a9f8c7e0a9a54ec2c7054d2a6e3da82a695330a9c035861e952f0a9c4a6861e952b188c1534a93854e0aac30f4a91854e037430f4a8f854e21d430f4a8d854e06c430f4a8b854e1bc430f4a89854e034c30f4a87888a0a9a542c93910dd2a0e309886e95030a244374a7f8f0221ba53ec45310dd29ee061886e94f3265c4374a778e1a21ba53ac3db10dd29ce4eb886e94e31a9c4374a6f867221ba536c86f010a036a535c86f12c6036a534c64510dd299e43787b901b5299643780f101b5298e437855d01b5298643783a101b5297e437802301b5297643789f301b5296e437834b01b52966437883f01b5295e437851301b5295643784c10001294e437812d0001294643788d90001293e43785a50001293615383230c3d292e0a582a6949308d41534a478e5e0a9a522c00112a221ba521c0010c5e21ba520c001056e21ba51fc157000128f62e88000947709140004a398e82000251bc001114e0df251ac0010ade0df2519c1e1000128c6000880d06f928be00088e506f928b600085bb06f9) (q (ReplayFast.packedGroup 6 0x2b426cec88f0a61366e5c28b890ba5365630a83411b2936166c0844d079e16344c788b71b0a0b926b4cca5144d2fbe4478bef0e7e2da46b44d998a5206d26cbc4db0f4136565aa8b5716b235fc6c484929b272fb42984d459a8a0ac26c8c5df0f7a08ba6a7cd4f116d363e43d87a50a7136360508437176a19326c5c3b500c13626673866c9b0f0b840284d85940e2e6c6c1c4970ec220e42154d818a0e099c16b83b705c935b666385cf08fe0d9433d845b0a620c844478d6d0e7d35fe2598b3d023534762a68d1c9a37068468d4bb99772181a5ebc25f17ad351e6a38290999f333c2754bbb8a0e2eea697c98f140e0b9267dc1ed0b8211d41b8878b100a0fbc27e8cfb1a5e0b3c39685830af20ac46788cd117c135c66b889d89afb0ac46bdc5790e5935e61bb85729aef12d40014d398d9612e469c4d75916601426b9c3b71a9d35c622a8d15129135be65d85929adb2e645cf843705ca22dc2f68707092e35ae503898e9a8b0f946a24d698e0e22da6b3c8430879359627a87bc9a4b328c6924cfb99f62f5a6b1c4770bca07c26b0c3770cf1357e24b8bbb885617b441c8bba9abb32743894c4195fe3102663ccc705c9356e3ba87da9ab30b3c3694d279a4e0b926abc4f5091535563658d389aa70a1c4cc4d518e0e1cfa6a7c44d0b1933e667c89429a9b31cc4554bd398922f4a6a5c2cf026a018c2f34d49826a018c4854bc399222f0a5e0c9a113bd2ba65718ae91787100c39a8bc3024a2f026a3ca1705820554667cccf17720a0269ac0a7108634d444c4d458bbe04442458d438d961d926a0c44306b20b3c696cd2d0bcd34fe36583e51a7b177c2454d3b9a2219e269cc26f00dd2ede1db8bb7014134de49b87ea9a6b177c480848b028e1b2c699826f055e01ba699c9b918b21a2a698c78b100934be4c3851f0922242c696c06310f604d43d2853908bd34ae22f813500c534a61ce81589a4f2e645cf8437179b22dc5da8bcd0b1933ee67d825e9a4b2c3c5ad8b610365348e4a18d218ea203442d789e4999f07fc08f8ccf0899347e65a847c9a3b186c68dc9a904361adc2108bd69a3332fc248875113ca16bc068894301ca1cb40f685790b8211d43d283710a721e2c22f8805026a0fbc031816d0bce25c4167802f0da6110c4c381190b062efc47a8bc71346271411e8cf10561345e44c88429a2b14a40d64d138f9e0c12688c377118d343e25a811c9a1b33ac2c44d0b9892069a684c2571a0f21ec0dc87a510c9341656983f696cf312c5b383690dce0c044ca87f50ae230ec57f8b03167d2f765e88bdd0da6268c58c861895ef14fc57b82a294f305a453c82549a072ecc44580e917b612443a889e50b5e03444a180e510f5340666889a299ff1d4443d89e501ca16bc4a180d099fb160c3b5829699f727942d780d1128633e6072887a99bb33745154cef86fe33bc0cf4cf799da231a67ac38902662372679ccb511f618544e54bd398d621aa5e3ca31178e2f4a5dfc3590d320f242c189870ed61b4c5df4cf195de2bcc5164cef926e06f2676c377145533ae3e7898899d3047425a85ac99cf0e742114ce5926e0e22671c5290a9533861828cdf8f9e078a66ec3770025336e5158cd986ee286a5f0caf515e6268c5188a5f17a6130c5f08405177e23d43698cd50d31335e4e289a297cf295c52c861913461b4c5f34cd5930e160a669cbd10a3e12440cc4cd1938a08f25ebc199114206145eb4ccf916e2e5c5cd8ccf19821d845658ccc999f099c16b83b705c9333621b82e5176a332e16b83b6999333043b04cc784ce0b5c1db844d079e16344c788b7140e2e5c662c4970bda10da661c1ed014e210c44c874b13be268429885cf17da11fc1b2845b07ca177c24586cb0eca04441584cc193de1afa5dacbb502e52ede5db8098997f21245eb4bd181662f425eac8c317a932f63598906997702444b64cb98c960b3265bc7bf091932d607a889a996715940eb4cb1875600aa657c9fb0d9d32b61aa88469957146c0c04ca9924e17f2653c2730ed1329621f80ae994726043324ca185da1f8a64fc4a9022932761e18040993726fc3494c99864a206264bc4e10299325647985c2992708e43994c91880201d2647c0e7110932361c780149917283436d4c8986b62142643c9330c193216142877a990706245e04c81925a2f0263fc603178131f613e8bc098f71dc45e04c798d6608b263bc6b30e4d31d635983f898e72f0420e861e98e32f04047861e96a72d4c5e04c6f8ac62f02636c1d5178131ae1d48bc098d300a45e04c6793f22f02632c6cd1781318e1a98bc098c321145e04c5f8a322f0262ec17f1781316e15c8bc098b32f043d38bc298af2f044418bc298ab2f040df8bc298a72f041c58bc298a32f045048bc2989f2f0436c8bc2989b2f044268bc298972f043aa861e98932f04214861e988f1acc0384c458c562f02621c2b51781310635989fe987f1acc4604c3d8d66160261dc6b309760df261cc701178530de1e58bc2986b01145e14c33938e2f0a618c69b178530be1958bc2985b2f0c01682a6955f2abc5e14c2b97861b441534c2993062f0a613c667178530961778bc298471f945e14c2189562f0a60fc1171785307645e8bc2983715fc5e14c1983e62f0a60bc3c5178530565e086dd1785304e5e0835d178530464298bc2981f) (ReplayFast.packedGroup 6 0x37e615e8df89b971e2c40283ef1b9529c60138d1985962ef60b38dd18422351e6a380c906ca374416b8bbd08fe34642e74d1d9a3a21ea54bc36508b5348e43d8d2319a537ee3568deb811a2f862b08dfd8a2e2fd63318d7a97db052451bca3717da2fbc5fa4d1997de0c8251bcd2717d935ee01d872d17c9340e681872d0af22bd41584bdb97b60662681cd0303312f3e67882b099a333446bd8bce99a32bcc1584bdb9bf212445ed4bcf9a0606625d9cbcf176535066a08cd1146e35ca6a0ca31176a268a6b9c9e314592ed65da8d7301b623fc1be4d739ae621bc42080da9ae7000448e837c976b2ed46b980010bea0df26b9c86f069a036a5dac0db02ca0df26d4ca9b191e2a1c4958c190b61369e65c82a0978f33c411e8af515e61a644e288f5178e268a5eec77317ca1cb401d86630a2e158404686ad162e2f74190830b127a369c24b8da913622db445b8bb505ae35cc29889a113be1d2c44c8843014e07b42e08b1119e208f457a8af310f61e9429c845f026a06640318d411a32179c08c8619059e37f45f089c509622f944788deb0f412efe6fc8bdb09220662660cc33058614026f5c98d08961e2433f8aa91bd536a66d4842a97bb2c44566843717ca1cb401d86630a2e158404686ad159e21ec3b08bdd198224f42f684971b4d2f7658b8b1516261ff418589df06421d2c53181991132186442180a71a312f1664f85689ba311fc6e88bc5116d2eee316837097df2b3c5668cc697c732ec3a34bd197a20a5a5e4cb011606174a65fcc2b01ee2a7410b4de79bce0664248851f197e261c30c8bd514ae1e24338829699a7066458e8b170922334c65f8bc89bdf0f7c23e4dc3953a30ac41e83df0f56085c6e1840a9a37039468d4d6b9972303c60589ea97bf29ac1044e0195821b0c45a8556998727142e34d8582e22b0c1204da195aa21ec6d080a7108622643a589df0ffa24f46c28bed0332052431683710f1620141f7816d12e2330c7008bdf092e04646d38d6b0a6237bc5f14cc39b42029c42188990e96277c56a8d851b0221ec5a38b9d0642268466185310b822fbc6b587a50eea125c29c87db1776117c09a80630332179c1678bdd198617046a08119177e23d46168abf18022d0c5a08df91bf62f6c3d0849103a2242c1b684a1152e28bc02e8bc6952f307c5a08a9713ce2d0c54b8137098e29c44bb842d0e4a200454a8103042d2f765188a3714b629844f18bd9145a2f742c1823d1626335a5eeca5b14c22f7414b4dad92ee1c9454a4daf80ba0fa44f18cbc94e3237c26382d9085a093c400821700be29ec5388a6897d716d42634da190f607b42e087a50a72117c09a80630bce06641678b4316822d1c5a28a97173a2e6c56a8da117d61e8424b8d811c022eec19088b713c636bc6d681ed0b82350408c8bbf11ea2f1c4d18cfb06da307c5438c2b1a0628b4396823d1bfa00ec2bc89c50cfe198c15885831c0e145c5b58561011a1ab4185893d17e21c1c3ba87db03a2017c400842d098e12844f34beb90f607b42e087a50a72117c09a80630bce2e7416789e31a062fac3968321007615e433182b10a2e158404686ad0616369c49e4e0d8ffa277a705c74b11313826543821c9c0f11ec2038bd8976f2edc1724e058d6607da68bc0a70e96345a6f7c67b07ca177c24586cb0eca2e7451a82b1022206642e08d030e5a15e4053884311321d2c4ef89a106422fac6f7887a9c07327c5ab8b5905a138065668acf177537fe24e8c0b0cad2f4e6478bd29bfb010c2738151178e0f244d14bed8b9e11fc1b280c90422059c16580270bf622e43ee876505621b2c5f6848b0a62177c33d83e49bf7330c4788d03033137e6074888b176537de65c8825092a378a663ccc71beb2f346644df38e760f9a6f8c57904652fa624b8ab1156a2b345678be91776193415280a1186606ba6f7c7a5059e37b629c8d2b9a56179a6f5c89d1bb92f661ac89870ed61b4c5ec4d7385ca35cc5f64ccb97d2332c1724be59a0606625f3cb21163e2c7458b8359177e2f9c47a8297178e1dac5f289a29bd3019c6068832977b2e745cc8bb584ce2ed46608bbc9a4703946914de797a2147c24881989bcb291c31b882e97a720745e94de388ca31544a34ddd992a30ac6ee4de18faa18940834ddf996a2e3c146895f139537764468c210b55376e64581069bb3321c54f857b02d1375e47887a09bab099c3264dd382f620dc4a44dd188fe333c5b481e89b9f2d545ab820a9b9b0c045108b6e9b9705b44b84dc9968632545a98a1b118e14d43d789ca9b8f32545a983b50a6934fe1bb886897eb0c846a3821102ce0b2c01385fb11722fd43b28bf71a7d2f365ca8b9b086e2f341724dc587ce370e39d830e9a2334444344dc1992a2d4c27c807f051a14d44e58dbf9a1e002a6dec491197e18626ddc0250c4e27626bac17b1ae936e667682189b0f05ec6c34d27973e22dc2c68d270899352622f8d4906d936de3b281109b6b0e740554d27973a349c565876105ca33046d9c3b704ce0b5a6b5c88f11f21cfc0f48b69116e0b946b587069b6330dc5134bf197e2071a6d4c5071b5136b65798dac9b5f2bd46d6cd7d1a05344e68989889b57125c2158da98bda20e45de4da796da22dc5b581c705ca281c0f4898f1b4b1c1c1214da38e9603ca6d0c1ed11e2340a6cfc2d90012))) (q (q (ReplayFast.packedGroup 6 0x130c46d86991b29311e5ff87cf0e56311a7bfca4d0f9e0ec46204f7d949a076c6204c77992e2d5463b4c75992e2d5463a4c79992e2d5463c4f7b81c21aec2124f79801e228c2914f778dd602dc3814f758a6e20842064bed90f606e45f6862d0ddd346e43d8d1b03712eee43d8bed177534c61b68d3107de13f25ebc36d17ae03442d74d598332356430c4dbd9b7a06626e5cdcb03313dce0cc82cf06b134760cc84910a3d36de14b87890c0212c25eac2970f121dac5ea4dd1852e180408c4db39b660b926f5c32109aa37ac4d08058952f0c8423f8a9697832f041904dfb9bf60c2c1904d65828e08bc6e88d649bfb051c1178dfd120203ca5f0cbe104a6051a6abc1471ba2355a5decbbd0c9208ba6d1c22f1b4637f268cc2b10e5234641d38db694e30ac40378a71124204426f8c2b10f4237c468e4d438562350c0884f71805e18626eacdd50141351e6a385a309a93dbe38a84d49c231ca40378d191c2135ee39489f7014d2fd65fa83510e51359e0378d671af53db60668a130f5a07126d2c8b71b4a07a25dcc8b70fb62ee42c64d519aa222da6cbc8f903d1333e66781e8946f28dc6cb4a958e7616f454a4a358e76273451a4a338e761d5c5194f6b8e760fea7b4c73b08153d9e39d88069ecb16d41104f638b6a273a7b0c5b50d513d7e2da826a974304cc4078ba096df04cc2a48b6e9ebb04cc5144f5b896a19840874f59896a06ec5b74b3f896a040459f4c3b896a1dfc61d4f57896a215a7aac4b5006d3d4e25a83309ea312d438d4f4f896a11027a6c4b5088d3d2e1bb82e7021d316e1bb807318b53d261bb80c118753d1e1bb879a9e8b0ddc0584f43819e04fc54a4a69819e20a45344f41819e269279fc0cf0d053cf6067821295a325ac43b8ad0982325ac2a78c109e7725ac4748a949a0b25ac2688d049e7325ac2784f3792d6077279ac96b047d3cce4b589c09e6325ac3404f2f92d60c42796c547046e316a795c5470f9a2cfa591c5470a5e2c8a794c547031a30ea793c54702f93c962a382749e47151c4924e1d873a007c70e4f21873a128c0874f1f873a1e145914f1d873a1b1a78dc39d087538c632a83611c613c6632a824f14d13c5e32a832f14693c5632a80309e27195440b4f118caa197a787c6550f1d3c3632a84e29e1716fc1c18ad09e1316fc00b8c109e0f16fc2ed8a689e0b16fc3278a329e0716fc1158d0497bf16fc4698bde9e0316fc5054eff8b7e1e5a77ec5bf053d3bee3c4827705e53be63c4844309613bde3c4898717a937e64d1867f07920542661c9a30cfe330c6fc4ef58f9e239c5d04ef38f9e00445b74ef18f9e254c62d4eef8f9e15c459f4eed8f9e0a3c5914eeb8f9e19dc61d4ee98f9e206a773c7cf08d53b963e7818e9dc71f3c3474e29886238a2770c8131a093b7e4758d049dbb050c6824edb8df2341276cc31518213b5e2658a949dab0e4c7184ed382522f7a768c7f717bd3b3e2cc8bde9d9b16e45ef4ecb82c629a2764c04914693b1e0e58e1c9d8b121470e4ec391263872760c13d17413afe18c8ba09d7b133c5d04ebb8146043a75cc87f16dd3ade1fe8c5a9d6b22a459f4eb3832a2c8a758c93b16453abe3078c3a9d5b071c49e4eab9086029a754c47506e13a9e22181189d4b020c24386c49d47245c4bd4ea183ce051274fc79d07092f5e4f28bd69767139c5d94d9591ea2ece2028bb29c2f323c70b4dc993a232d45c788091b9135d664d8d749b77326c6dd4de199163782660ccb9198137966438de494f3321c53c4e01996a38026c5ccaf1b15327e64f8d949b6332946d84e9d994a001274dccb513953a6665a87049d2f32d434e4e95996a0f32749ccaf00c13a4664f82d09d1f327c2494e8d993e1f1a745cc8b12f93a2654c88d49d0f293426e4e8597fe1e1a741cca9048d3a06654815a9cff321c4174e7d991a00ca648cc91117539ee648857c9cf3322c3ea4e779972140273accb90f2139ce65288109ce332940a04e6f994a0c6a736cc8b011539ae65381ce9cd3326c1ee4e6799362762732cc9b0415398e64d80509cc3326c2cd4e5f997227aa72ecc91029d396e65d86429cb332e430e4e579972035a72acc8b020d394e64582de9ca332940d74e4f99720d0a726ccb90d71392e64d80889c93326c20d4e479936259a722cc9b04a1390e60a884a9c83327c2244e3f996a03aa71eccb50aad38ee64382549c73326c3a44e37996a1eaa71acab910c138ce6438902946b28d44114e3194da2152717cc8709ed38b664385e09c57321c0b44e2995aa1f4a713cc9f0171389664f876e9c47326c3874e21996a011a70fcc87033d387656a89f09a9730ac6a54cbf992a32fa5efcaaf17bd2fa66528be89c13323c7044dcf9936373a574cc9115d134ce6528d329bc732e46f14c479612311a682cc2d1a0937a665c8de89bff322c6ff4e1b994a21c4607854297a72d2c5e94bb5976a0fa270cccb50659385e5438c2513cd38560a38901113137b625a85e89a97325402f82590b552f665e3858317b20b3c0cc4be799221f825e5cc9109492f3e691872d10f607b42bc85c1179e2f2c3d2823d023214e45f3845f1a96066266cccd910d12f2e43d8bcb0f4a37b43e24e1386ee1d9a708c3a704dd383e44e8a9d1bb92fc612482c517b9381e26a88990e2a1d2a67dcc3b073a1fd266bcc9f01f1) (ReplayFast.packedGroup 6 0x3dcc698890f1f960de46768f1d1e423a2438f8fac94ab29545278e9c966b280c72e500193c6417c62a8a970b9e2e0c6a78db3128241646668acb19922a642278d81186e3b6c667901302162ee44ce8b8f0cb632ec82d846701b22cdc5dd8bf71aee343c7e58e971a6232842078a411492386c5e8902b1f02330c2d98d1d1a92363c2e08d43177a23bc7224f2d89f23e3270dcb15162630ea82fca970b9e2e0c6a78db3128241646668acb19922a642278d81186e3b6c82e8ccf0ad6404c0858bb9133a196c65d905b054a2eec5fb905f1952386c6d88a5517fa2fec4f18f2d18da31bc6988f731fa93cb672c86f5000e06947a98f2ca0bf2a5c2e78b831a9e36cc4a09059199a2b2c6648a99089e360461b8edb20ba333c2b5901302162ee44ce8b8f0cb632ec82d846713622cdc5dd905f18da31bc6348d311bc63dcc37a8ea71a1e3a5c6509011081e290452489e317b63524828878d1fa628bc6618cd51df240ac7079000a0bf2a5c2e78b831532353c6c0894120be404c0858bb9171e196c82c8ccd089e30dc76d905d197232ec6d98acb199230b482d8ca518020a942338b3b16722cdc59a8c9b17762fdc72b86f5000e06946bb8d0f1e9e3d447a98f551b9a31dc2b5899d1d2e3284808840f151a2a2c5208a4913c63cb46d88e9d201a1ec40ba8a550346251429d85531e6e28cc534835f0e3e1e347cf8a6d05d63e2c4bf865d060614ac3084f8b99863e2c75283d902c13a967528ea31d423a7c7bd8629053a16da7bdcf7b1ef23ddc7ba8fcb1c0a34c48308f7320563db46218ef8a0c304bc1868191018e266a7eacef91faa2f527e5c90f1f093cb659d8b39166e2ffc6028f2d161a3f2c67d86b10d7a2f2282fcb65199d41765c18a99152e173c61c8d4f1b022edc3ec8fbaa0b72a5c2e78b831a9e360454c8cb12025416654b85cf1706353c6c08a99171a2ee482bc10b20253a264638a970b9e2e0c6a78d81166e2a6460a8ba716e63b04744819b1f7632c43ec8e970f662eda82aca5d14c635645e85053875a3e42828ca371b1d413e72b8d111c31413668e8dbd1dee2c444ac8bd0a09732ec8238bb9168e412630a8e9aa08f20f40e88df4a08b359c705867b17820f945e78d3d1aa93a0e6b48e9d1d06118c1998f0f19453a0e6b48e9d08c63a0a821cd5917a141062a888e1055e399469987d71a4940fe68e8dbd16222f42801cf73200540f66978d50a07730dc80650399c2a359a81bcc211ca940d63ad9033983e3e4a818c1871f2540be52f8e8b032e3652816c2f1187940ae7b98cfca0532a7c4d88723204f39fc48a8f96a04b11ec2038f7119f940867b99020a04736f468e8a5717a140865ea90191ded407e7538a011ee2295c6e8501d945e406e4f18f80a033295c6ac4dfb9c1a37ec7058eab179d405e45a8fbaa02b182c682501398723eea808c779201f292c2074dab8a0e36aa806ce9d1b62118c651500b99f23482804ceab1ff9401e4d885071e8233146ea8021185e3b82802cd43178e3fa45008a5d1b6e2c447f94fd99fb234ba801cef717aa40065888d589fff298c6de8a5d162234745e84ffd83da35f42e08ffb9a5a3f827fccbc71de53fae7f58ccc9fef29745e88fe914c63dc467e8bc71a8635647fac5c11a593fce7f48a631ee23bdc77c8d59178e3fc66958d431fcd3fbe5678acd1fdb37546c68feb972a3322578ca371b1e34ac5318a5d19aa3f7e7ef8d589987330c578867f0d320542578caed15e228b27f4cbbb1b953f9e2e08d8e9fcb31947c44fe382a62a4c47b4fe194c629745ec4fdf9ee62c4467e4fdd94ce29945da8fdb842a32f27eccacf159a141c6af4fd79fae29945318a5d1ee6356458d8b19162235cc67e8d009faf299452e8cd517a23f5658a8b131a0235ca6b8cc9b189235c25d9c05d0986236c4d1867f04ee1f9c37d8bb2997b278c02e8cbc9bbb17246438aa91bba37144174d9580ba130c46d89a3079236527e9c05d0986236c33f804317653f466158c95075a16aa6e0ccb5168e37026c3c4e51936361a679cb8d168e33ca71acc010e76003471a4e8794821cec01e8e869f9f30042da8a1d1c693536569813312f235327e6cc0312d616543504fcb8a8e24c405e4fc99806195402686a09f8f30042df86e91c693f1660185bf07a61a827e1cad30f9e12646a64e438f9e1b547214fc18f9e1ddc05e4fbf980206dc71a4fbd98020dac71a4fbb980206a471a4fb9980608143504e85949e24fc7424fb795a60b6c6a64fb595a6026c6a64fb395a6194c6a64e8997061fec7444fb18c1202f2660cc291981377e4048b471bbd37de21c88271bed33be5a58c8f18da2c1c6248c870d2e132444b8cef0545374e6248c8f09ca374a7d7cb0b19120ba27d6cb571932246a7d5ca87191e1c727d4ca87191e279a7d3cc9902193e9664b887c9abb2adc6ae4fa3956232ac4274fa1956232ac2924f9f996e28127ceccb70a413e6e6568ab309bd3e666158c9500bd3e5e6158c9507d53e565438c8f13cd3e4e5438c8f0b613e466158c95042d3e3e6158c950b553e3664a8b530a693e2e6428b0109f53e266248c8f10d5342e6478d0a95ef323c6248af69f0f323c62482a29f0b323c624853e9f072d746558736993b2d6464e8b630f0531065ac8c9d16c60a2a651cca314aa26ba526ca4d096a159c6204f8180ba)) (q (ReplayFast.packedGroup 6 0x2d5430284b71ff63c7c83a8d2b077a0fb46108d8f1a663e642e08cbb03da3a4c75581f51c16385441d8f6ea137182c845509998da074c827509796da353c6d98acb19922eec6e58d811a4e2f1c8238bb9212a2eec6e58bf707ca34f44d88bc715ea2bcc84b8d2b1b1e17040f684b71d62343c849908b19fa383c7b85097896e3fea84ac605096e41d2849cddf1af542266bf8d7aa0e33fcc6548b6b1d5a2f1c5ad8b551b2619ec69783e51a7a0dbc302818b096e3fdc7fd8d2b211a2eec8288dcb20ea363c61085c103da3aac7058bc116be2e645ce8dab1362423c6648cc5153a3e6465d80211d2637542d687191aa6337c6998e150f62411483883a5211142462278c371db5423e6108a9d1a9542265b58ead211234ba846c4b71ff634ac33d83e51a7a3fdc5ae8bc11c163aac0f685c11b1d422e5fc8a4b1d9942267cc8d4b199236cc66281d11ab5421e5648edaa10b302c76650839f322a8c6c78d48a1032e745cc907f9b6641de83b8ccc9ff72f1c83d8cd4a0fb41f458e8ffb178141f65e38cd51b1e34ac83dcd5914ae40aa83ccd8d1baa41de5658cc8a0eb28046db8ef914ae3dc2839c4c91afd419652589911d99331e54e889d1f2d418e6648cc49fe7112c4c68773162e2fdc1f28d3d16223fa47f98773164e2ca458b8be520c6364c5e08e0b1d5607b42e08dd7198e3db47bb8ea69fe73fcc8348ea71ee634ac82890651362419a838cb5716aa39a42578e60a0df2b0c3888d1e99c33384732506d822638b2835cb6b1d5a3f648324ea18a0e156c1a48d5ea0d32c4458b8bf707ca34f47f48a6b17ca2db47b690691bae41440f68d2b1d562f647058ea117821c8c6c98d811a9d3fce5888b1717ee0f9469e8fe91fe62f1c77c8efb1ee63db4695906920a13fce5008bbb1b95419e5888e0f1ee22eec6e55069978e41a47b98d2b20ca1c8c83385c11b1d41a677c8b1716da41a46108a9d162e2fdc1f28d3d0e4626c47508f8f1ef224542e08e331fe607b2834cd811a9e364c5e08e0b1d5607b42e08f791c1e37147505067962e2fdc1f28d3d162207b46bd8bbb1492372c6d28f70a0cb2c5c5b68d811a9e363c6c985c11782345e68b81ec9fe729246bd4fe996d63ab45e38a631fd22bc47f98fd91ee2308439189b11d4e3db45548f8f122a38b2663cc431ef138166958f729ef32c445e38cd51ab2363c6954c4395522dac7568d2f178e363c6958f731df2308475087230d5e1c5c6c08f311a963e646c18d9f03a2356c6218d0d1bbd418e5888bc716da353c5dd8d811b961c8c50090631ef207b47558b6d1a9e36044d88b1717ee0f945358ca916b62d547028d2b20a2308468987b11c2a34cc4578f4d18862ee45558d4b1f32074466350639df23bec7b98f711eda34ac8288aa914c2297c57a8aef1b2a07bc7164c4396b22d545c788090fd1344e6108eab1c162eec5b68d4f162e2fdc1f28d3d19522d5c5ad8b5916aa35544708f75115e34d4161883b1ede41845558aa3177234c45c7855f0fd2344c7304f6d95ea33c45778fd39bf228bc5188fd2a0c316b46c089b10dae352c7cc8cbb1d2607d45ee8cc91726375463d8fb29c0b1c8c57a8cf11ee62f647538a5f1d4237e27bac8e11ef53de65f285c11ef2375a7bbcf731b1e34aa7bcca6b178e2db46a78d8f1b0234ac4d88f7317b2383c77c4f7b9aa63d3c5ab8b5515de373c74fce6105e230fa804cbf707ca2f945f08e1520122f02750ca9f022638b26d2ca9f022638ca5b5cbe51c1a37ec70590089d5b3ab45b58b6d1b493a8e7af88009d4b09947c24f8b97da34ac7eb4f9f8aa220c47494a6996362c647754a339fd228045328a6314ba3f547b88b1b16322c446b98db71a013cde5e685cea01b2fbc2e7505d954e2aac8288d489c8b0ca42048e9294eb278c02e8bb51e51403e53a900ea0b719cc2ad8eda9d13278c06c8c9b17763a2417a88c71a2a2f6c69f8de30e16355c6a185c11b1e416c6a44e899d2e1c7c3c68e891a62391437a8e1b2056350480e8cc314924172722cbd719f235f47558de31bee32a43858e151aca351c1188e449d1331b44878fcb06f2345478e8f21000e3a227a8ca970b9e2e0c6a78a991b02066c52a8c351f761f645db8db3159633240858bb90f66333c4ce856b0cb632c482c8b3717ee32840ef8e9705ea231c6878d1517b634fc6908de319f21c2c6be8d571d56350c6b285c1117e363c7618d490732293e6368f849d1337dc7d6500185ea231c68a8d3f1bc6400482dcc6d1f9541763918a9f1dae1f44715505fa056263477c500185fe1c2c77b8d571a3a350c7f38d4894ab2e0c6a78d8110da2a646668cc7171a2ee45508753021637ba82cca970b9e2e0c6a78d81054a119c54c894120b233342278c372026042c5dc8b8f14aa113c4a08bfd202212246d84a5594aa278c54b85cf1706353c4a09059199a113c6c082a52002417c62a8a970b9e2e0c6a78db3128241646668acb19922a642278d81186e3b6c82e8ccf0ad6404c0858bb9133a2e3c32d8cbb20b6119c59b8bbb17ee32a42448de3081e1bd469f8a491aee386c7448fcb0f1a34c48158cc2a00336c45fd89e320be315454b85cf1706353c6d9894120b233345658cc91532113c6c08c371db64174667856b2026042c5dc899d171e196c65d905b166e326c5dd90010dea378c17f8df71faa) (ReplayFast.packedGroup 6 0x2fdc1f28d3d165232846548bc716b62d5413180fb1aaa36444c687731ef6414445785ad1a5634cc7b98e151df20b0c41d8bb717e23dba82fd08904f602d46b08d791a6638547928b1717ee0f9469e8ca9178e2d5c5aa8aef131a1dcc8288d2b1ee6417c3d88e9f1aa93b0e0f687731bad42d65f290b51b262c5c5e38eab1c162f043b98af0a16b07b43b98dd6a15709ec85580b49cd73584730502fa14e28048178e6b1ba140be5e3902f205642d47618b6b1d5a34bc5e3902f205634ac84b8cfd1eda3fcc6508ca9216e2eec7618d930cf60f9469e8ca91fe63db48308d7b16662cb458e8eab1c162dac7568d2f178e40bc8158d2b212e26c455490a7140232844648db718423e6465d8e171aaa3dd404085ad17e63a4c7b785511076385285bceab1c16364c33d83e51a7a26c48538f711fee42645e08b5d16be331c8448cbb19d61c6474950b583da17046c78d2a9cd7429c7538f731a5641ac4d88a01131a419c77d4c89907a40160e89062a0c32cbc5998eab1b2619ec1f28d3d19422d5c5ac8b5515de098c07d90611aa93b0e5b58ead1a5e2f1c817902b1a56425c67e8f6d1fe632846c785c103da3f846938bc7205634ac6c785c103da2fdc1f28aa91fe632a484f904796662cc46938bf707ca34f45e3902b1a56363c2e081ed16da353c6d98b6b1d5a34bc84b89b1214e28044648db71842352c7cc8fd1199232ec8238bed179a2ee40109093051a2edc68780fd1d85427e5978b331d5634f46508b5716b22d54577826301f63554830cd911a272324746816f04c242ae7928d611d3f3a7c7324fe19a4e2fdc1f28d3d16da353c6d989b11eda429c57a8af31d623acc7b88f4d1a1e42646bd9089198e11e48238ba121262ee2817cb6b1d5a34bc5f2902f1d56382c58b8bf707ca34f45948bbb1eda2aa45b58ead1a5e3fcc6508ca916ae2d6c5aa8fe11b262db46a78d8113622c5c5fb83e51a7a2c9c5948b111eda2aa48538ff3194232a45e38b5716b22d544c6907121562db46a78d8113621c8c6d98b1717ee0f9469e8aa918423e647c78d4b208e33245dc8bcd0042344c6108eab1c162c5c5fb83e51a7a2aa46508ca904c60e6c6bd90931ede343c8304d139a2635ec48a909ea1573be47b88d0d1aaa42ac6bd889d1afe3e3c05a8c23183e35845db8d31112e39827f0cbc11fc23f6469582251362363c2e0898d200a30847cc8cbb1c2e35547bd88af010234cc80482c317f620ec7f78e8b1ede322473582d51fa22fb2817c1ed1ffa17048178b6d1b26353c6c78d811a562634838502f9b1e34ac58b8bc11c162ca47f98ca119522f1c57a8b5b16b22d545778f7317b229848178b1717822ca47b68ff3194232a45e38b5b16aa098c07d9099208a368c283898d1df23dec45785ad1a662f84161883b1baa2fc46f5502f97ea35fc05a8d791a662f844c68ef91842383c5fd88011ebe40ba859cb5916aa35fc5fa50af983e3e525f8cbf1078e3a4a84cc723155229240898e7e97bb2d5c5b68b59177218546798e91117e2f72844cb5916aa422270bcb6b1d5a3aac7058bc11fb204ec7f08ccb17ee0f9469e8ca1195212241a282630f62104c70b8d5b1af640247f78d31168e2e3c63f9098a1571c8c52481131cfd34365b68d4f1b0226c46d98eab1a7a32845ac8b55068a098c1698bb91af636446638d7f171e3434825507193622f1c7b98bd91c1e3be284fca491cfd3fce7f9909f20e242ac85890ab14ae429c7538f731ee234ac58e8d8f17ee17041f281ed1a7a3aac70590af1d56382c85390ab14ae3a9c7b88b1d17ee0f9469e8b6b1d5a34bc7b98d2b212e2ccc5968a0119522d6c5aa88c91df61ec41cd8e151ede2fcc3208cdf215942be6aa909f16da429c8558a571d4e3dc458e8a5d1782364c6a78db316d63ab46978f731a56425c4d8822517ee2ccc5968a0120e232a44648efb17f23084745894f1ede2fcc0408f7b13562ee454e90aea1632dac7568d2f178e3db45548a4721461c8c38b89e1212e34ac7b98ffb15a2232477c4ad19e6229745fc8c2117be3e646a58ad915a142be8238f98a15b34cc6558551211635ea855cff320e2427c8538b6b1d5a34bc5e3902b1a56425c39189b1140237448548f6c97df2fbc6938bc0a1532aa45008bc719fa38b48368f71122a3e3c61088c91b6d429e5dd8dca951b07b42e08d8ea0e341c46959051213e2dac7568d2f1a56425c5468f6d0e46429c54f90a2a14f427c5b58ead1fe634bc6959097151a3db43918bc719fa38b45dd8dcb0fda044c7b850a58c2a3a3a546cff31776372c5008ea71ba2295c3f68f709c5f1c4471f4e2d9c5a2a34717509796d63ab45b68d811fb2353c6c78d930b8207b47558e0b17822e645ce8daaa0e33fcc5f28b6d1fc23fec58e90711fe6427c7b98ea71eda2f1c8158723153e428a838cd811a9e364c5e08e0b1d5607b43f68dd6a147291c71d509f9fe6427c69590a320e23fcc84b8bbb1b962f1c8509094a147062c82850a196da353c6d98bcd199236044d88c21153a352a84fc4b71ff5425e8388ff3213a425c69584b71ff5425e0c59050a13b2a745b68d4f1776372c5008d8113622f1c84e8cab212e3e647cb8c0d1816308476d8a931d9a33f46db889d03fa3dc284ec36f16da353c6d98acb19922eec6e58d811362349c5fb83e519522f1c57a8b5b15e6)))) (q (q (q (ReplayFast.packedGroup 6 0x37b48588f6d1b1e32845548a470b8217740f68eab214a355481a8dcea0e33a5c67b8ea49d3f364c5b68d4f1b02429c5008bc71d3e364c5b68d4f1b0226c44c690711a56363c2e081ed1fc2419c6508eab131a2ca46c98d2717ee0f9469e8b6d1a9e36044d88db31fe62aa45e68bb717ba42243368ce72156123c5468d55068a0b4c5dc8e031b2142ae05a8d7919423aac6c98d2717ee0f9469e8b6d1a9e360411290a7178e2d6c5aa90ab1a66355470a8d0d1ee23b0c77c5067a0ce3db27f0cd9316da353c6c089b120ce3db454e8d9316da353c6c089b10e46429c5e3906d1ee23be46108f8f122a38b274fd02b19fa37446958f711eda363c55485c103da3a7c6508fe09d3f2db46c98d4f1b021c8c8364e038c2a380a761cbfb206d2f766508eab1a4e2fdc1f28d3d16ae2db45aa817104c603ec5dc8d551b220e9425c8e61018a1fe469b8ce717b92a367058b6d1b26353c6c089b1044a349c5fb83e51b66429c50084b909de0f545db8f6f1c2a308c5e68aa91eda3a9c77d8f7110be2fec7294bcd9846352c7cc8cc900422f3284ed0ab2111419e8538a011d4e419c77d4ff39fe642745468a6b215b062c25b90511a563fea678cbc11b1e42de70590b70b813fce7f98b6b1d5a34bc84e8a8d14d6295c52c8a5d214e2f9457a8cf11a2e3fec7b88d2b1d4e425c6fc8a9f2159345e58e87ed1782345c6eb50b79d5607b27f9cd931a4e42745468a6b14ae3fcc85390b71a56363c82885c10fda07b47b88ec31d3d42de6c98d2717ee0f9469e909d151a29ac52c8ff3194232a45f28af519e23dcc7fd8ea70fda23246fc8dd7148e07b475590b70cda42ac6738d55153e429274fcea71ed9427684e867b07ca34f474f8b6b1d5a34bc5468a6b14ba3fcc6508ca9096e423484a8ffb184234ac84b8d8f136217040f68eab1c162f045af8b99173a423c6648cc5153a426c7cc908919762fc284ece9f151a29ac6c9909d214242568539095178d3a7e5468a5d1d3e2dac7568d2f1fe640a45e78bc114d607b42e08e05193e411452c8cf115ea37e47548ca119522fd45468a5d1d3e2dac7568d2f1fe640a45e78bc114d607b42e08e05193e411452c8cf115ea37e46508ca901f6368c6898ffb1b1e34aa5facbf51ee62cb47fd4bf59c162fd45238b5716aa34ac84b872302763dec85980b52156358481a8e649ef732ac2a88ecd17fa2f8281acaa9138639fc81a8d30965b2f047058bf519522f1c5968b3311923be47bd90ab010242cc5f985511bd620ec5f04d1396ae2d645aa8aef16662cbc6894c9f9c162a345358a591fe632845b58ead15ea33c46fc8aa9068a098c16990ad17ea368c6c090971ab634ac5a38b8f0c2a3fec5998b2f1c06327c85a890c9c0b3a9c6c78e04a05319ec1f28b6b1d5a34bc52b8a5914ba32a48538af519e23aac7058bc1163a2d745af8b99173a42047b88dab1d4e37e4813ca47155226c43918d3d1942409c5238eab19422dac756817101f6356c6c886151c06339c1f68e93197640a2813d08919d61c647498cbb204d42b6523872314b6296457a8aef1cfe15ec6ca508593622aa452390851f313a7e6c98a8d14d63a7c6c98d2717ee0f9469e8b6d1a9e36045468a571fe6328465490a714022d6c5aa8eab1c1642b47558d2717ee0f9469e8b6d1a9e360409d8bbb151a29ac52b8a591fe6328465490a716ae2bd45798b5519e223247fd8f711d623a9c6a98ded1bf22aa452390a51aaa399473089c3196242ba856cdf51ee22cb459990ad165e2ccc5968eab1c16364c6938bf707ca34f47f98ca11952429c5008b5716b62d645aa8e17165e3aac6c98d2717ee0f9469e8a8d1fe632846548b6d1552291c84f834505a642946bd8bb91b2224345c78b470c2a42d464f4e179eda3bec3d8839b1c2a3dbc5f980810c8237b466f8e8d1a6636442a881df1af542b66aa8f7b115e02045f98f6f215642dc7b68efb107642b470a4e9f83da17046c78d2b1ee63fec4648df4a16f3aac6c98d2717ee0f9469e8b6d1a9e36045468ff3194232a4523909f1af64224817ccab0aa23b345fe8e14a1572d5c5aa8aef215542d669b825b1d3537d65b68d4f1b0226c46d98a59178e2bd46788ea71df237e45fc8c211552291c7668f991a962b646fa50afa15e34c2852cb6d1a9e36043918d2717ee0f946508b5716b20d141698e7f1772364464290a4951b2a348538a011ba242d4817818b146e42da817d0a714022a346e890b5205e364c33d83e51a7a3a7c25b8ff69d3f3a7c8178d93178e2a348158d2b1782382c75581ed0b82363a85bca8d178e40ac6c78d2a9d3f429c5e38a8d19fa2c747b8902b1a562dac7568d2f212e26c45008dd1216a18147078db697e33a4c82fcceb0e3140be8538a01151a374485a8bc7213a42843028db6951b2a34225902e951b2a3422590b4951b3a9c7b98d2b0ee6414285acbc71fe640bc7b690b5205634ac546905f1b2642d46548eab1c1641f451b8eab1c1619ec1f28d3d19421fb449783b51fee2f045ae8b5f1d2616b47a68f7b2112098c822505fa14e2f1c85a902b1a56349c6c790510b8207b4761ceab17ee0f9469e8ca119522f1c57a8af30fda24bc75890751e9a3dec6aa82630f6235ec84485511c2942d685a8be51d862db46a78b1717ee0f9469e8b29194232a45ad8b551d56417c7558e0b162e) (ReplayFast.packedGroup 6 0x42cc52e8e0b1782409c5e750b39d5607b42e08d8e990b41d45fc8e551d9a40dc73f8c13183632ac83e8c8512462d0c859867b07ca34f45ab8b591c1636445e08b5f179e3a346c49088a1673aac85981ed04f617046cc8d091b8d427684e87ed1fe6429c5b58ead178e2bbc8158cfd1a563dc469790971b9e24bc84e4dcf9b9e41d2577c7732139373e5308a5f044a373a84ece9f213a3db454f867b07ca3fcc8538a0116d63ab45e38b5716b22bbc83e90a51942417c58e8b1116662cbc5dd902b1a5634bc84b8225027626c43c988c91b6e30847c78fd1013a05dc48a8bed1b1e17040f68eab1c162f045598ab71bfe40cc6988fdd1682099462f8a3f1c4e3644746816f1a2a3c94752902d1f11417e8528e9f20fa19ec1f28d3d214e28045b58ead178e417c8528ca11d3e41f45f7867b07ca34f47f990a7178e2d6c5aa8b17165226345ec8d2b20d633c41128f711ef23be42e081ed1d56422470580b5178235e481b8dff17f63f7480486e5148634ca82fd02b19fa3fdc6958f711a5e425c4d88e0f1b6e2fbc6958b6b1d5a34bc84b89b1198e32ec6508e9f0cf60f9469e85dd20be2f047058eab03da17046c7505f96ba2d7c5e78e9320be4222521c24d1edd2f665e38f7317b23be452f8a611c1e20047af8dcea0932e3c82450a59d3e42747b68ff3214e28045b58ead178e4294588902b1a5634bc84b88c9148636da852ce9f213a3db454f90a716d63ab45e390a51d3e41f484e8f6d0cf60f9469e8b1716522c9c4c68fe920d22f047058eab03da17046218f78a14b40ac67e8d2b1ee234bc84b872320d92fbe5f787ed17de429452e8e9f163a2f047058eab03da17046c78d2b1ee629ac7028f6d14963fcc5e3907d2162328407d82631b4641144648ef91a262fe461083d51caa2f843ae877917bd2a065fe87791d992fbe8528a6b14b6295c52c8e9f214e2dac7568bc719aa3dc46ac8ea71a563db469790970e462fbc8528a57178e33546ac8d2b16d63ab46979097044a429c7b88ea71eda29ac74f8ff321622a046958b6b1d5a34bc84b85dd204e07b42e08d8e950341d45fc903697df41f44979075042a2a7c823c57b1bc9409e52e867b07ca3aac7058bc116ba2d7c8409026a14b42948238bc7214a2c448158d2b16d63ab469790971d3e2fbc84e8f6d0cf60f9469e8ff3214e28045408263119236dc6108d8f0b8207b47558d5520c20f546fa8e1495032aa45e38b11205634ac5b58ead1a5e425c3918a491c75429674f909d1eda29247f990a716d63ab45e390a51d3e42747b68a49214e2dac7568bc7150234bc84b909916d63ab46979097044a1c8c5548ff3214e2f1c58b898d19e23dc47bc8ef90b8207b47558e0b178229945338e7f1bfe28e410a509999fa42647b84a81955229247f98bc71a563dcc8158bd9131a3be45408c21150a29fc7c78ea31bfd2a0673f8ddd00b62a047af8dfea14b41f43b9902b19fa34ac7b88d2f212e1c8c112892f20ea37fc53f8a9f1cfd33c658b8cf0a16f3714663507d97ca2f1c51b8dd715e207b47558e0b17822c5c83e4bef97de42dc6c7509da14e28047538dd11ee62c5c5888d2b1ee233c65318cf09d3f3a7c84e90a52096427c7b68af50fda364c6938bf707ca2db46a78d8117ca375c0f68d3d1af63aac5978b33153e291c650872316ae2d6481790890cda39fc673892321152bd68258e9f213a429484f8f6d148e32845358a571b26349c5fb83e51a7a2db46a78d81178e335457a8af31ab23ac46958f4d1b1e17040f68eab1af640bc844508b9d1a364284fca57214e3a9c7028f710fda28da825d0a5194242745358e9f1b26349c5fb83e516da353c6c090a7178e2bd4579904b1eda03ec0b88bb9213e1fb449783b51d623acc83a8d0f2116426c6558779199a33cc5c68d4d190637f284fd0a51d3e42748258f6d04c629ac6c98d2717ee0f9469e8b6d1a9e36045f28bc71bae41440f68d2b1d5635547b98ffb213e23241ea8ef91c2a1de4845504b94ae429c7538e051ee21fb451b506597f24192852d09d16da364c6a78d810e4642945238a9f1c75429684e8a571d3e429c7b68ea71c0a3dc43f68a36a06b3e3466d8ea494a3065c6ff4a43844a1c8c57a8aef1c5a37fc521857b14a2365284ece9f16da364c6a78d81044a3fcc8538a01178e2bd45779047213a364c74f8ff3178e26343b990511a563dcc5ec8ef914c2297c5b68d4f1b0208946e7509d9ff633f46e88d2b1ee2414452f8a61125e41d46ff81971b292f360e98ea49b9f37fc0cb82149beb08945fd8ddaa08f2f1c58887ed205641446954e9f9d3e2c446c98d2717ee0f9469e8b6d1a9e36044d88db31fe6429c50088c9208e37d47b98d2b1b1e17040f68eab1b9e3bec8588f6d19422aa45238bcd176e42746c98d2717ee0f9469e9034a13b35ec84e8aa919422db46c98d4f1b0226c43918d2717ee0f946d9834505a6429473f8bb91b22243448a8b8f1a6e412c7cb509d9aaa40bc25c909ca08f3a7c5888d931a4e2fdc1f28d3d16da353c6c089b10e4636cc8538a01178e40ac6e88d2b1eda363c55485c1208e2f340f68bb7206a42a26e7cd9316da353c6c0822517f240da81ad09f04c634e274fcd931a4e2fdc1f28d3d16da353c6c0813b0e462eec8538bc719aa2bd45798e9f14ae29ac7b88d591d623a9c6fa8d2b1aa6)) (q (ReplayFast.packedGroup 6 0x3cbc7b38ecb12321c5c6618c8d1d56309464d8a9b191e044c83689e3203632840cb81871d1637fc7648bfb1952326470a82af21be2c1451690b1161e39947558e15060a337c69a4e659cca30fc4c28cdf1a69437e15790df060a33ac86e50df9cca30fc4c28ceb21bb15446bf50db9a3a36f466a8a5714c2344c4f18a8c9a3733446818d7d209642c46b950d5953a42248308c9321aa341a630cc611a35424656490909beb2b2456b8fc6a05f141c8178dd5172a37d2577cdd518663314817844f15dd43665618aab0ea6409c6af830f1ed238f2802caab1a9640147cc4af38d622bca86bc88d14a141c662f9070a1ab317c57983791a99414e60b90529b0b29246c250d38f6636aa868cc231a963e640108d9ea12b155484a4fd1982e3f42867ccf917ad2cb65968ef6a19b113c81d50cb82ba356a864c8091c31431e3648e56965b33fc68e4bc19782382c7558cd11a0635cc59690b0a18b2b1c76b50c3953a4182746c10904ba13fc7464c9fa0f2308c7cc8d4b193d43064fa891f1de542fe54d8c1f113a3e3a85ecb7b1c4142ee6838d209c5f2b0c5508e2ea1730fc47464e05953e03ec7024f75a16235ca841cc8f183e420a70bd0b1145937ae0098ce319da342c0bd8dea95f72d2c68a8ced1b0e004c57d8e1ea15f1f0c70f4bc582122f1285acc6519e633b48554d8788aa398c6c38deb804a3ae2715ca9f01f638aa5f9ca9f113a3dee23d8f8e965b35f48254bf58dee33b451c8ec09d5335f48254c9f8042418a814c47b1b4942866328af697e330645f84cf58fe6371c67a8d8a979f2b3c5668bce97e324ac704508f88f6101c8214da3971e115c71050a5953e328409c84ff1ab636443ef871121492bce78d8db515e540ce8198f8c9fa30eb46d18fd09a1b34947374bc18cf60f9469e908d17822c7c5908d73216234346a185c0a16342c45188d00a11b3f5c6958d8f1a861702686ccd51a1a297452b8d8f178234ac58e8d589d872a6c7ca4b5595362d52686ce031782298c6c78d2b1fbd380e58b8d2d20553fe6546905516362c647fc4a8d962a2c4c7fcd0b11459425e39189b1212d36ee2728dbb1b0e3fe27efcfdf19a9389604b8e249edf32a466f8ee71d56382c1f28f6f1a4a20ec70a8d358aa234d2855ca1b1b8d337658384c90d2e337470f4bdd98360d9c74550679bfa3cbc38b8a9b208d3f8661e8fe499e7319467950a9820636b26feca9b184a40c259acc1b06ce2cd2679ccf31fc935367c48cf385e23e127a6ccf71f092bce5e58be7014a3eba820c3d52081422e60d85331d1537866108e0f1d463782817ccc50042375253fcd7d14fe3bda542ca571afa2a1257ac83520d93f066018fc096b72e3c5ad500ba016344a84fccff1a25412e66a8a7fa0163472542ccff1b7928e65c48b831ddd36564f18d9494cb18d47da50998af639fa6fac1791b05418660b8fd097c336041528d6918662eda689cd1d17a141167c78da38dfa3e42858d01d1a01330e80e8cc29fff33fc7ff4c43991a3fca83ec7b120f938ae3ef8e2aa0d31f647f4cac71f75290e40e8f86a0132b1c8094f79985a3b5a678cc25154e10d47ca506b984a3e4a5eccaa7013e3e52720c0a90e6204ac7204b55984e1d7c7ca4b5b8272157c70c502d8a220f7c71f4e27882a13b46d550339b7e3862597c1871f552cce6048c071dad417e60480f7020636b456d8d9ea14b38fc5498e329c4b1f7c3888e249b9f33dc70c4bcd968e34846098c23182e307c6ea8d07179a3522577cac91dc1362638b89e11e622f7c6058f98a02b182c5258c0d181640547684f3b9abe2aac6158f311e6a409c7cb8e3f181222b479d508998423e3a5acc77917fa2f7a5abc95f11f636aa5e7c95f11f6418a66eccdd1f11357e28381d1107a357a82dcac920b5409e2838aab1f32352c0e88d5ea16720047af8e5296d730ac39189b11c6624543e88b6a9fd736cc1a4855b1fd532165518c1f1a95428e6d9815d00fe41da5dfcdb30c7a175483b4d17971a3db663d8fc29c0b1f7c71950a7a14e36ca5b6cc2f16d9429e162824920ed3a7e74f8db29ff73fec6834a8194962a0274fc8fb12be41da856c2c317f639525b6c6c31db536c64a08db0a0fb25047234d939b2636ca69dcd3b1cc12f9655f810b1a3d364e20a84ed20ed425e7c789151cfd2dae7c78c091dad3fee6d48d48a12b2a7c0898e7e978f132470f4ff39fe62f1c84a8bf91ff62dac7568d2f212e08946c98be5031640dc83e4ffb978e2f945358d2b096e3fea84acbc714d642545f24d939b262db46a78d81044a2f1c5358be51fe642548568bf91842376a5f7c3d50aa234ca5e3cbc717de40ac6958b6b1d5a34bc84b89b117ca425474f818b20fa429c67e84b71c1e3dc25f7c44b17c93a7e74f8be5214e28045e38bef08962f925f7ccfd1b6e12dc5f28b6d1b26353c6c089b1214e3dc470790aca13b2a746108f989d3f18145f2cff317ca2f1c74f909d14ba2fbc58e8bc11c163aac0f685c11c0a363c7b68d2b148e2a7c7b98d1711922fba68bcef91a2e2fe481b891915a21d725f7d09d14d6295c52e8bef1d3e3fcc8538b6b1d5a2f1c66a8bbf1a423dc46ac8ea71a563db45238a9f1a5e425c391822521463284642892f1d3e41f4853909d14ae3dc47538f6d153e2f1c66a8d591a562dac7568d2f212e1c8c8518e9f0bba) (ReplayFast.packedGroup 6 0x17141708e629a4735448398d27178242046ad8ffd1a5e36745748cd31a42348c5a28abf1b2e380c644818b1bae437468c90571aae326c2fb8a1f202612846dc4e039aa2372c5e08d271b3a365c83990811ab63ff457489b1163a2c5c7018c8d0316181469b8d8f20a2170484e8cc71a8634647b88d5715022f5269bc5f715722ba46698d371a9231b47344e039aa242046ad8ffd20ae17046c78b21163e34ac57a8a2f1a0235ca82bcabf15d2350c68c8a711aae250482b4d37957e2a84436813b094238dc1348faa9cd32d146698b21163e34ac6a48af51f961a5c5178d010dee34545168ee308aa0b8463a8e689b73354483990811ab634bc6918cd316be2d7465d818b1912375c8288a711a92035434b8c6d1d2636e47c34c89973a2e6464450739aa234bc5ce8b9920f242f46a88b9d173234bc83c90811ab63ff45748b6316ba2c8458f89e3145a3d2485880b515ea34ac6c785c11a86355c51a8c9710c6287c8398a70a17b35448408d5b154234bc574886d173a2e646008abf186228d445a90bd1a6e2a84574886d16422c7c61686c31db638dc42c82dd1a323b5c2e08a771c063dd269bccc519922e062f88e7587be38da85ec8b5157e2a84574886d173a2e646f78e0120c539be66285f119913ff64f18ffc9fd3334c65884a1021629c42e08d8f1a922d2c57b4d339432394a5b0cda716ee395a518caa709423e527fecdcb1aa22eec7fe8d27178236746cb8a311a5e4204574813b173a2e645b08b5d16422c7c58e8b171dd628b461d8f490dee162429e90b1115e02d457a8d331a56325c6c785c114e23fa483c8c7f1cde314c6229075217a356c6788d311696247c7c28b811ce942f621c8b510d0a2e3c85e8e749fd335445838ae916c62d746188a350fb2356c7f48685171e16127fecab914622d845ae8b21163e278c61d8cfb115e0c7c63c8d32a02f066c7f450b99f1a0e647c24d8b95d226c45ce8b991b1533865a2823b0bd6342a6c5ca9d193d401657489b1173a2e6460f900494632f0457489b11462362c6938bc11b3a365c6a880d51a862f046ce8b9f173a2e645b18b5f16ba40f48408dab136221b451885c505c2338485c8d511a4e2f046ce8d97210230c42e28ce1192e0abc68c8b450f862b1c7f490171962356c731845708aa03146718d371ff942e615790791a3217dc3e18e630ff2354c67385ad21723a4c5de8cbb104a38bc6ad4d8b9aa217046c785c501aa349c6978d9d15d226c46918cd316be2d746cb82e119c2325c7c08e63168a27b422a8d531a2a16b46858d8b1d2635246468dd71976420a57accd5163a2c5c83d4ae99aa22e745cc8dab1a5d42ae5bd85d2946b2afc61890169f0335448408b9d173232c42fb876320f2356c6188abf1f7538be4528e2e9463372c06a8b5f16ba2c8458f8b1d162e3bac51687192162362c7498cd5191a181465d9075213a28dc8288e031a5640627fece1f167a3882670cb6116ba33846994fff971a3a6a6bcc6f51cad3cb65a18f2c9e8f3d1c6bc8d251a65330e6a08cc29d5b335486e8d211a39402e54b8d4f0b9d36be5308a5f0f82422c6028b351b5d2a165428d7d201538366688d03145a42c46be904a9aa30f3c6a88b691c1a3ab45e08d971b3935467068ead178235446ce4dfb963a372c58b901e9c1728046e5cbbb1b9538367068e0b1d5637ec7fe8ffe945f28bc4f18a311f013cce8728d3d1a82330c7998a3513c6406c5468f111b7a350c69085c121ba36f46908d8f21563522789ccd11a063dd251acf331a82330c54f90e51a7a295c2aa811313c6406c54681972016344c6a18dd71afa34842e08d551b1e352485587c1140628d421985f31e1a3c4c78b8e311be623bc26b8ae915ea3e6a51ad08b1bfe301459a86951be628d428a906ca15731945a18d071a1209948558f4519da3f82799cd411986439469e8f3313c6406c5468dbd1a8634842e08f11216a4372788cd430b8215ec54f8f1117a218dc5fc8de517ba3d7c02d4f119ab2363c6954f6b9ed60e3285acdbd1a42363c85a8d489e67326c6a08cc3153e439469e8a570aaa044c4f1901b151a065c8058d131a86375c69085c11b1e352485a8c1b0f82280c79984330be63c347888f171c6237cc5e189b520da161c7d34f339bfe422c6028e5d0d2a3ccc84a873b01d942566f98a35007e3b5484a906d07e62a2c2c384a7039a2b9c7cd50b59686341c68482652169439669e90e51a7a407468d8d3d21b634847328cd51a7a350c2e08ec914ae363c6958773205539966a18e64a03b350c2e08f771df23bdc6a0901d21c63b22872d0e51a7a437c69e8cd51fce412c52b90e1197a237c09b8f2f0e2e24646a185c11b1e34ac8158b15162635cc6be8d5514be2a6c7828f7705d6061c0cb8f171d4e37e42aa906d0a2a294265eca5f1bfa2ed465e50e59dee350c2e08f7721ca3be46a0901d14ae3f52872cd591b1e34aa86fcd411986437c87289e3151a2f446a185c11d9143966a090df022615546a08a9b13c6406c5468dfd030e065c80588df1e5e35f478b87171232355483685151bfd438e52b8d8f1a563dcc7ea50e194b629847f8cff11fbd437667c8d431bad34d673488ed1cc539966eb8cf89d9335646c78d2a9fcf35646958d431fcd346e6a08d1b1986437c7648dfd203539763e08e5ca1bf419c80d4ec9a03a))) (q (q (ReplayFast.packedGroup 6 0x35dc6bc5081953e2c8458f908113c63d22840cd512102349c6ad90751a5e2ba45ce8b9916c62d7c5ae80b504322c745388d7f1aa22c7453882192102349c6ad9075191a350c6978ae90e462e745cc8b5f16ba05c485e8e93097241e445a8d511a5e2e745cc8b5f16ba362c7379079097240147494d7f9a3223847498d7f0972325c51a9078a17b29244f48e0517792c766a88261143642046938d5b191a2c7469590bd1a5e2ba4391810b068a362c6449051169231946e38f81193e292471d4c9f9966350c5b18b5f1a3212043888bbd1062335a7c0c10b068a2ba443687231a3e2a4c71d4e6f973a2e647374d279aa241d46468b1d1a5642f46938bc11a5e2ba44d88b9d17322d347c08c9f1a4e2f0485e8f81169a41d46468c6520ae286c4638dc71b923a3453889ab0f5e3a5a6e4cdc91a31327e8288c9f18da415c10c88c720c22d7c5ae89ab09723a4a830ca711d1a3464864cb8f21913a361318ae90e46292471d50579a4e2f0485e8f81169a2c8458f8ced15ee3d2283acd51191a2c746958d2f15d226c45ce8b9920ea2744412905720a141d66a88cbb2102356c83a8d512102356c5568c8d163a34ac85e8d2f15d226c45ce8b991d1a32c445a907918da1a7c8289061162e2fb2746cd512102356c5568cbb191a2c746958d431a5e2ba443689b1173a2e646c58171012e34645de8e8d05f6431c5ce8b9919720ed46b750c7a0f21a7c8288f9702ee2afc71b507594e2042c1a28d8a962f42f45908b1f16823a9437b89e31dd53a365b18b5f16422c7c6f68e8d18752c765908af5145e2c7c6808d72a17b2eec59090bd1a622bd45178b1f1a0235ca5b6cac116d9415e5548c9ea17b35446978b9d173242f46e5905720e6349c5e08d9d15d204ec5908b1f163a2c5c4f18d731bf63bac8588aa50a7a2bd46959075163e2c846b990b115ea34ac6c785c120e637ec5528ae90276431c58f8b211ae642c457a8d2b13c631bc8398dfb173e3abc5f68ae9027636a2863ca710cb63e5460f892f20a141d683a8c25173e3e546cb8cb11bc61f2c6d48beca17b41e454d90bc96df095c7c64bf195362fc2802cd4315d221b46508abf1a3e27a43888bbca04b31f45c5904e973f35448408b9f1aa2372c57a8d2b1a5e2c7458b869f20a240948024b9f904a356a757cb21163e3bac29e8eaf173e3ff45b78c7d218d3ff63e585f71bc5415e6a88d2f173a2e6482b90791ffa36e46e58b1d162e309466982ff20e9334e5908b1f145e34046b94db9977634c45908af5145e2c7c6808d729ffb3ff46dc8ae902762a6c7ca4db997762c8458f8d3115ea28bc6808d729ffb2eec7fe8d51173a2e64697905720f212e432d8a710b82363c6958db89ffb34c46dc4dfb9bf62c8458f89e31a6f3f4c6b94db996422bd45178b1f1a0235ca82bcbbb20e637ec5908b1f13c635cc8588fd315ea34c455290bd984e2ba409d82e31f2941ce5908b1f20e634ac57a8a2f1a0235ca7c0cd9d04da365a691caa70276309c7ca4d8b95422ba44368abf1c7941ce6a890731a5e42045ce8b991b1e17046c58d5b1a463e040858a71217a12e483c4f819aa242046c58d5b1b1e170469190731a5e3e04644818b20a13e066a890811ab634645618aa11a5e2ba44368b9d173238f43a98a71217a12e483c4d239aa2349c6c785c11a860c4c6918d57178242046c58d5b1a5e36745748b9d17322afc61c8d971c0629c47c08b21163e415a7c0ca351f763e0483c84a113c62eec5908b1f1dd628b437b90b11b722bd2701cc39157e218c0858fba9a4735448408d8b1ab6363c2e090731a5e2e745cc8b21163e348c38583d520f229c4701827b13c63ca2701cae916c62d746bf819b146939be3618e6e9a4735448408d8b1ab641cc6978ae9173a2e6464b8a350e1641e26c5cd510f1a2c7c59089e31dd616247578b511a5e362c5e08d9d173e20946918e191d2e2e2c22b8b6e9a47349c21c8d969b1732340c58d8b20a141ce8398d2316c62d745908b1f1c062c1c3428b8f0b0a09ec4f18f289c0741cc68c85c11b1e2c846958af5145e2c7c6808d72a0e7348c3c68d27178236746cb8d2316a22c8458f90730ec6380c6a88d2316a241cc0c58c8d1a4e2f046ce8d970ec62e745cc8d2f1a6e41e45638ffd15d2334c6908b9f16422c7c59e8d8b21ba41446ab8d2b143e404c57a82e3145e34046a48a2d0d2e2bec6704e039c06349c5e08d9d1b2e115c6914e039c420bd44638f291ac2380a839cd271782348c5a88d9d1b2e3ff45908b1f20e635445638d2f15d22e745cc8b5f16ba350c5388d571282404c65887d91cd241e2839c5c11b1e34ac57a8a2f1a0235ca69bcb5f16ba10e4734c8251d2616b410c8d0f1a7e3a5c5bd8de2950331ac7c34d239a460c4c5908b1f150235448408d5b157e348c7fe8ae916422c7c6ab8e691aa234dc6918b0720e642046ad8cd316422c7c250810b14e217046c78d2b1a922bd45a58c6d145e34045168fe9047633b400987c31c3d39a682b90129503350c2e08d8f1a562bd45178d011ae5415e82b89e31e9202d269bcd511776349c5e08d9d1b2e42046ad8abf1a4641cc7fe8ae916422c7c26485f713c63bac5168f490dee42c405a8af51a56363c2e08d431aae30e482b8fbb094236e66988b4b18da1a5c7c3505796c62d7464b8a1f1afd374e6368dd29c07) (ReplayFast.packedGroup 6 0xf9469e8d430b82363c7658a99166e30041468d4f0ad62e745cc8beb00b604dc650878d1986291c6d687d11c652e6674b82f5118e345469f8fcb1bc6352417f8b9896c72d8c6a74b5fa17634725b1cff3058a3b2c695856b133a41d417a8589118e345469f8de305fe3bdc8108d1d14d235245a68af69733347477b4b9d9a563dcc574cef9119241ea83acb471d292b965f5880102763f6446f8d9f153a3b1c79f8ac51dc13b1e6068ad71f212a4609d8a6f1fb2237c6cf8c2b0d6a0cfc1d68fc9186a3cfc54881369f8b2a7409d8fd911be367c6978beb1002141c79f8137185640bc6ea9053184630bc8688fc91f2229ec8498a6f14e62a467848a911dc1424e7f9813b1b023f6458f8d5107ca34f46a185c11b1e34ac68088df16423c62551cb8f16ae3862517cc0d1dc13b4e4f18f75151a408a765cc6f18da3bdc6a48d1c9fe304ec7ec88df1b3e3fc461a813b1fb2237c6cf8ecb17f230845f58801026e237c61590c3213a3f2456c8f09151e3b4a765cff3027634046c08fd9163e35441f28d3d17d620047b38e0f1d953fc67f9813b1a0236047ec8b1f1aa20f9469e8f67111a2564765cecb1fe228ba590ca5f164142fe21c900ea10304ec6808fd917d6200446f9081145e323485f8ff32102278c546813b1b023f6458f8d5107ca34f46a185c11b1e34ac7ba8f131a5e2fac4008c8d190a360c60f90271ab62a8c7cc8cbb205e237c6cf8ac5186a353c2b58439212640845178fc4a17f42fc78c5093827636047ec8b1f1aa20f9469e8f3f05fe2eb46f18d550dea196c6878fbf0336424a840cff319aa04ec6c08b1f1a9e3f646a883e51a7a350c2e08d8f1a563dcc4f18c1f154634bc7b388e317d62004283908114ae3564534853d1d8e2b546a58dab12b23be4693902f1baa3e4461882e315ca397a763cff3027636044f18cd51fb22c7c6a883e51a7a350c2e08d8f1a56420452b8d5914d23dcc6978d83095a3b1c4ac88c91df13b1e09d8b1f1b02353c60f8aa31a5e2fac40090271f323e3c6ad8cbb205e324c4ce856b1d8d349e1248c7b18de0bfc5b04dfb963e36045b28d4ea1032fac4008fdf191a42fa680cff31b023f6458f8d5107ca34f48708d409eeb2c6c58c8f749f8b307c5438beb100204dc615895917f2430c7e28f08963f34bc5cb8b9b1b552c867ef8a2e975b26ac5d64bbb972a360c697502599ee342a5dccc4320c72b345679062956b2a941718c271f2942be2e290aea07b2e340ae8b4f1c3136766ce8b69207a2edc7f78d5098831de45fe8d6899fb29745318cfc94a72d0c5b484571dea2e340ae8e94980736a46834a6793da0b847ad4dc3992a32d46e150cd959a433281dcacd207537be5508cb51bdd41265a3834120912ece5da89e3176541a6618819b20d13f4654e8fd0948731ac5a58a429b2b2ed46ca4ff994ce3fe27d8cc031f613f265298fc89f832c347e04b87970e2c146204c9d970e2c1464e4ca3956a328a6cbcd9d1772365a6a7cd9d1a9e365a5c5cbb90b9d3f566a785ce979b363c5e65097953a425a6b8cc8f1ae1413e3a1904ea0e32d048384b6b95522daa6d1cb471b4533765a58cdca05b2a848164d2385c6348a715ca491c5538165248e0496b72d345ad501595924052842c40721093f2e5a08fcaa0a72a748294cf3969233ca5acca4b16b1345e3a18d169b97372c7ea4fe596923f926e5cdcb145d406e6a0901a951b35045464bad9fe619d43d98b9b175a2cdc5c5828d1d2e16244638ef31a7e382a5d6cff318de19d43d98b9b201e2eb46e68b472049382e2b58de2975b1ecc0fd81a51d322eb46f1500f8f6626742b58e991a22378a744c65b202d41fe753907f1ba141ee83d8cd4a0032c2c5868be69ea32bd42e78ccf199a2da46a74bc19b7a344c6c78d489b7b295c6c78d491b7936766ce8bc11fe732347f94a55943634fc72b5059984605e465f4dcb9df2296452f8db720ff2c447b84ea59682317c7524db1889e36c2805cc231f212a064e18a80a18b30048624a9782e238f2520c1871f5533f67b88cfc948b29145208ed6a0ef36cc3d9874320ed413e63d8b8d209d310e6218a97199e2da483f900a9ef3310c54b900b1e6e3de46c04d519886402a5facc4317e942968528d50a03f372c80f4bf798862a5c2e78bf715322e0c59b8d4f1b0236cc2338c01199e41640cd8a55185a2b2c61a8cc91f7632c43ec865b02162edc5dc856b171e26743d98f512002403c74450019ea22a5c2e78b831a9e2a646c0819b14aa30d47dd87d9176e36cc5658cc902162ee43d98ccf133a15ac32d8cb1185a41646008b3717ee3a2454b85cf1706353c54c8d810336295461a8fbb0fb22edc6d98acb1992042c5dc87b3171e333c4ce856b0cb632c482c8467166e2fdc52d8a4b0c163b3476d873d081e167465084271aba3a5c18390011e72256472d4d5b9ab635427eccfd91aa13bee7058efa9767382c5d94b2398862c8a758cc431d613c7e6218f1e9ee3372c7b84d31977634c25d0cc4317413af66218ebc9d83310c7604ebf98863afa77acc431de93ace6218eb29ba3382c6e84eed98863bb257acc43152d36de7058db69a5f34bc6a85073983e2a8c7ca50cb9aa236048658daa97b3309c5ec4c43988641ca804ca1f201141ce83985c11b1e34ac57a8b21145e2c7c6808d72a0e741cc8408dfa9af3)) (q (ReplayFast.packedGroup 6 0x2a74615830f1ed237846cf8ac11c6e0b746008e871529367e6c08e0d1ab62a746978d5f02160c3c7b481311fb2367c1ef8abf1c6d2a3e6468c769bc336047068d5b153a34bc6af810b061e3da40988fd91bc2367c1ef8abf1c6d37861878f69098a34bc6af8a9d18562b0471b82dd180230d454a8a771e0531de7f98d2f1abe2a74615901907ca34f46a185c11b1e34ac2838f99198e3e5c6068c0917a2040c0bb80f7177633145608e3712b63c0c53b8dac99030afc6634e0d9fe6141c6978e17193640147068d0f05ea432c2c48ee319d62f6c80c83e51a7a350c2e08d15179a32046628d7b18563aac6c78d2b18ee32ac2a88e15186e323430290210f622fec6f08e5517a210cc48c875d17be3cc454790c31f923c2263bcff31a5e2d5c70b8c9b1c1a343c17a85891dc63b94675850717b640641f28d3d1a86170468a8bcd190236ac66285ad1af61a145c78b070dfe161464b8c9d117e3a4c6548c770e1637548178c31158a1f646c58e7698ef37ec63b4d8b9f8e1c82640d01907ca34f46bd8685171e2c1c6978b5708f23ecc37f8c81190631da706d0b71c2f3fcc6688d031d52385a85bc78d1b0234bc5ab8b4520320f9469e8b1f1af62e3c74d84571a9d40167f9901907ca34f46a185c11b1e34ac7b98ea7162a2c4c51690051fe6141c6c08b1516263bac37b8d2f151a335468e901907ca34f46a185c1216e356c5e68a9d1b1e34ac5358bd1113a42f45ce902f1f220c3c6f98e0d1af63aac7a488c71b160b4c6c88b57209140162258fd2a16f3fcc80c83e51a7a350c2e08d8f1a5629ac5e88b15145a2c4c7b98ea71a5e357c2258fd308f642dc1a28d8a9cdf2afc71e4d8b9fe640641f28d3d1a8617046c78d2b14d62f44089847b1c5942f67f9901907ca34f47068d7b162a2c4c7a48809118e2c7c6c08da31a9d35fe58a8b131e51432e7f98b1b16323ca2869c74321a532d665a8d2f00fe432a839d08120e5406658f8d811fb235425cccd491a3a33545cc8a8d1a25372e7b98ef91dee372c7ba9018963b2f545aecef9151928be52c8a5f17a135167f98d31172e41545e08d511a8a1702572cb95172e17dc6a78db319922b7c41e8ae503163fcc5cb8d4f16c60f9469e90dd1a4239d625b844b20452b962fb8b971a9e2d8c1f28d3d1b0221b444b8cb115d217dc5cb8d4f172a36cc6648d8110da2b0c6588def172e17dc6a7817115ca2b4c5ca8b971b0221b46658cb115ea35b46648ccf0ec617dc5638b8b1b3a17c45508e7495cb0f9469e8f3f0b82363c6958cc30fda2b9279fcff31a85413683d8cc295d33fcc56190dd17ae2a9c68f81711d5a330a572c77320f52d8e6678ccb15e92e2e6ad8b8b19962bd2854cb19162634b6696907aa04f3fcc6be904b1e253b1e56a8dab1a5d3ffe7f98809171e2e5c47d84791f66343c7ac8e1916ea3ffa5cccd491b7a347458d8b1919aa385a765cff30dee0de47778db5160640047754bd19fbe2a345e88d5921272c6c58c8e169fe3356c7f88f2f95962e5c6664ff19fe62b3c5c58af507ca34f46a1504393c63f7c7ba8a8d208542066468ff30276360484085071a5e3fc45f5880120b237547ec8b1f1aa20f9469e8d430b82363c79790931c1e3b2c5cc8d5f1ab62e7465d8ad51b5631ec54e8d4b1d8e3fcc797813b1b0234bc7f88ad51b562e646af8d5b171a2c7c7ec8cbb0a0e2fac40090591baa31ec6a883e51a7a350c2e086f50a7a35dc7e182bb179a344a763ce5705fe2a42858c44b19853cbe7f9813b0a0e36046978ff117d6200482c8dd51732357c6ad8b9d15aa36ac5c68b1f197631ec07b8a9d21023cbc6468d4b2112304c60590b1148e3b446558f6d1f66162429e90751cb22dec55c8f58a1633fcc09d8b9d1b023f6458f8d5107ca34f46a185c11b1e34ac7e28b1b163223246958f731df23bdc66190b11a3a2d443c68a2d1a92373e6e78af697333fc45f5880101ee2a746468f969f8b29ac6de907b2042330c17f8d7914853fc609d8d811fb242046978beb1002237c6158d831b3e3fc454e8fc517322b64763813b1fb2237c6cf8b9915b62b6454e8d2f17d6200409b8c2b204e2fac400813b1fb2237c6cf8b9915b232346635027a12629cc53b8f97204e30248544ec79ab63b1c09d8b9d14e62d8a763d093191a331a5ccca9d027636047ec88df1b3e34bc5f588011ece2e64849889d1d8e2b946468b991fe604ec58f8d811fb2424c5f58801153a22747c78fc51a5e360c7f88d5107ca34f46a185c11b1e2a4417f8d4f1fe62e743d98d811fb22c7c6a883e51a7a350c2e08d2f0a0e15ac6f186f51aee2f345ed4ae59ab6357c5608edc952334ac7b98dca97333f1454e8ff1027636047ec88df1b3e34bc6c1908118562e647f98a6b027636047f88fd9163e35441f28d3d1a8617046c78fc51a5e360c6958f73080e0b145488ae51abe356c6a7856b087226745748ff3027636046978d831f8a2c7c162840714d6295c8408ff11fb235441f28d3d1a8617046c78ecb1a563dcc17a8589118e345469f8de305fe3be4810904d198629a46a48b5115ed2ba683a8b371d2e1e345748cc297332e6409d8d2f17d6200479f8d5f158228bc8134b999ab62d8c5cecb1f1b0210e46a74b639fe629ac09d8d811fb22c7c6a883e51a7a350c2e08d8f16c63fcc1628a6b027636047ec8b1f1aa2) (ReplayFast.packedGroup 6 0x3aac6958d2f163e141c6448ff320320f9469e8e171af636046a185c11b1e42f45cc8ce31a2a0bd46cf86f717b63484676801308aa35dc41683791b6a29a46758ee5168240146aa8a9d1d5634ac697850709922c1c70f8c8d1602156424080951e3e364464e8b0d21aa3fcc5858b0920320f9469e8d430b8234bc2838c6b200239b46838ca90cea27544678c1720a637547038e15100230cc3b68f651c9943568108c2121aa42dc18788011ab63da47af8f650e2237cc7f9901907ca34f46aa8e0d1d56350c2e08d81163e31b425c90011ae2398c68382af1a9e385424f8bfb1c0e3dbc6994df39baa22d471b8cc11532385415788c4a1ab322c86a4c899bc241b46448ff320da40641f28d3d1c2e35ec6c08d430b82363c85e8b9919c6345417a8d9f08aa40146aa8e0d1d5634bc283909d061e20047b48df31ebe42947c08ff31b0240641f28d3d1c2e35ec6a185c11b1e42f45cc8ce31a2a0bd46cf906d213a0c3c6f98eab200a35547b490a510023d7c54e903705ea1154706901907ca34f46bd8eab163e36041578e231a9e368c4598d5b1b221c4445a8abf1c6d40de70a82c317f640da7c0cdd51f02383480c8b1f1b022fec81b8ca91076398c703849f1a9d3e0670a82af0b2e399a644d021191238547c08d891b2235d465486751baa308c6198f9910023d9473b88b51a9e368c6ad4d75963e36046ba8d4e9b133fcc7c08d8120320f9469e8d430b82363c85e8b9919c6345417a8e17200a35547068b411af634bc6c480971546356a6c4c7df1b1241b47164d899fe641b480c83e51a7a385c6bd8d430b82363c85e8b9919c6345417a8d9f1a561c5c7988cc717a2291c6c44f81a0320f9469e8e171af640144708d549e233fcc8368a9d20320f9469e8d430b82363c6958f3d1e8238cc6638a4717a1322615788cf11c2399a7dfcf431f7d344e7f9901907ca34f46a185c11b1e34ac7b990211df2424a85ecff3183e40641f28d3d1a8617046c78d2b145e3dcc7538d0121a23652671cff31c2e40641f28d3d200a35546bd8d430b82363c6958f731d4e38347528ce3162a2c4c5358b11151a42f45168eeb17a22b440988801144634847868f5f1a26341c7e9906d1912270c6d78ef8a17b3fcc6c08d2f217a356c6af8a8d19aa3474690901907ca34f46a185c11b1e34ac5358bd1113a2c545898eeb0dee2a748298f911a0e307c7528b9899c73fcc80c83e51a7a385c6bd8ce305ea367c8028d551c1a3a946a185c11b1e34ac7888a6d212629a45e88cd5144634746898d211bc2341c829830f1fe637cc523906d20320f9469e8a9d1a8617046c78d2b145e3dcc7538d011cfe15ec6ca4f119fe6385c80c83e51a7a40146aa8e0d1682350c2e08d8f1a5641ec788890f1f96342c63586972042330c2e48ff320320f9469e8e171af6338c17a8d9f1b02350c2e090051aaa38347528ad11a42341c82988011ebe0c3c6f98f6902623c345a08a9d1d56363c6958d2f0a0e243c7e58d0b18da31ac34b8dd5204237846d790a517a2368c5238d5b1cfe2afc45a850f1c6d3c466c08b1f1a9d32267068b41163e3604685890f1a9d338e7f98e1720320f9469e90051aaa38347528a9d1af6350c2e08d8f1a5628bc7b98ea71a5e340467190cb1a26420c8368c891f96304c6368c6b205e3e6409888011e1a3d7c5688d211a0e35fc8108daf1e223652644cd81163e353a6bfcff31afd2b4668e902319aa2a32824cd21204541b67f9901907ca34f46a185c11b1e34ac23d8a95880e2f42689cb4109921a5c5838e1f0ab2342a841cff3219640641f28d3d1a8617046c78d2b198641348548b151e51383658f8d8102f6353a802cff3153a40641f28d3d1c2e35ec7558d811a8617046c78d2b145e3dcc7538b1f1a5e340428390051c1a37848418bd11a2611ec54a830f1be641b46ca834505a6356c6c88b5720920bd468a8bcd21a22e646c58ff31c1a2c7c6c090051bc240641f28d3d1a8617046c78d2b21062f4423d8a9d145e385c6bd8d13152a0c3c6f9906d068a356c75582d31b2234bc5ab904905ea34546808f731d4e36542838bcd21a22e644008f5f02623c346908ea51a9e341c7e58daf18d62c726c5c26d1a9d434654e908120612a567f9847b20320f9469e8d430b823604697850717e6331c6af8d9f1ab60bd468a8bcca1073fcc6c0901907ca34f46a185c1200a420c8118d211c1a37842038d8f1a5628bc54e8a952186341c5238e171af63dcc7538b1f1a5e34047ec85071b2a15ec73f86af0e2e27848688d8b12b22b426c5cdd51b96318c6c48cbb1abe367c6ad88c705fe2d1c4048b9d1a7e413c6f18c779a9e417e2b58daa9b1327843578a9d18563f647cc8f9720be362254acff3061e37cc523901907ca34f46a185c11b1e34ac7b98ea71a022a52841cff3200a38346f08407148e2a7480c83e51a7a385c6bd8d430b82363c6958a2f1ee63a9c6808a690b12367c841830f1be62a52841cff31b0240641f28d3d1a8617048498cd51a3a34848618d0714d21bdc54e8d8f1a5e141c8418f9917322f347528d5b196231da54ace7f0af636526cfcd811a5e32ec8178d5f1ab62d1c5c78809173a38626f0cff320320f9469e8d430b82363c6958f731d4e330c82690a9151f2c6c7e98a2c9c1b36047068d5b02162a3c6c08e0d1ab6042c6978d5f190e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39dc50f8e811b2a0bac0cb8c8d1da9419e83390bd15862eec1ef85f11c6e173480c83e51a7a350c79e901907ca34f45418d5513c6385a79ecdf11bae3ab46aa8f3d0826330c3028b2c950740641f28d3d1a8617046c78d2b082638a649787730fda40826b5cc3103363f1a833c5f120cd3cf685e87531e7a29246ec901a99c72abc60090bd0cde30c47e38e7719c6287c5fc8e809bd3326c5dd85f1217a2b0c71b807b1eca3d8c7af8f691bd2397c6b58e2918660ffc5418a7d1d163a027a6cbbb217a2b0c6e1901907ca34f47a68df321ba3ab46908ed29e9b3d345dd90bd1586370c6ba8f8118f640641f28d3d1a8617046c78d2b1ee63a9c6808d331e9a2eec85e8ac31b8635c463d8c9f18da362425c8e56993f40641f28d3d1a8617046c789e3173134ce6f590b71546395c72c8ca90f6e278c8138a2f1d5635546ca8e070ea6135c6f78d331c952a8e85b86f51e9e35dc80c83e51a7a278c5ed8d2121ba2d247c3818b187937ae80c83e51a7a350c2e08d8f13c62e626bad01907ca34f46348c6d21ba2f5a6c4cc6d20320f9469e86f5000e35dc6cc8bdb1a4243745a48cf307323e326e9c6f51aee2c7c6c08dd31a9d35c658f8d811ae13e065dd90bd1586370c7a6901907ca34f47c090b717ae362486e4f819e9a3e045dd90bd1586370c6ba901907ca34f486e82ff1bd535d66908d1d19aa3b4a6c4d01907ca34f46a185c11b1e35246f3cc8b0b16379a6f5cc6f18f6395c0038d990dea35dc80c83e51a7a350c2e08b430b163e3433883991f0a2f026e1c0f71b853fce7f98dea9e673fcc79950e19fe643826d7cff31b5d2a167f98a849d5b3fcc75650dd9fe64372872cff321c943067f990c09d533fcc754508d9fe642326c3cff31b0d29fe7f98a7e94d33fcc5344a759fe629d270dcff31c353ca67f98f289e933fcc7a44d199fe634626a1cff31a853ae67f98eb89b9b3fcc6e64ef39fe63bca7accff31eb130ee7f98c3a94e33fcc5384eeb9fe63baa711cff3156e2ac47f18d189afb3fcc6be4df19fe637c27c0cff317760f7c85e8ac320320f9469e8cbb1be638dc2e68f41197e43747568d211da53d367f990bd15862eec1ef8f4d1a3e34bc71b8d5f02e240641f28d3d13c63e0486e8ead206f34848498ad09f031dcc0c58de09e9b01ec5f58f9496bb2d746894fc197263f0a713ce271a5d42f64f190bc9de33f047784d718bee353a5d1cb1f1b021d8c6a74dfb9fe640641f28d3d1a8617046c78d49174637ea699cf3500a53dbe2728d0a9cdb3fcc80c83e51a7a350c2e08c21182e2d7e5af8ef699c73c2472f898b1f91434e8698d2e97473fcc80c83e51a7a350c2e08d8f1a42352467c865b1aaa35f2833cc311ced37ee8408c1f1f2933ee1248f6ca17b3fcc80c83e51a7a42f467d8dfb21ba3ab4690907ba126408a6fdcff31a5e37ec6d584f919f624bc6898b43217a40641f28d3d1c2e35ec6a185c11b1e34ac7ec907b125e062c833507b973231946e386e714d241ec0c58f329bf73fcc80c83e51a7a24bc6a185c11b1e37ec5cc818b20cd43566128a9b1f29312e62590d4a0cf3fcc67d8d13217a40641f28d3d1c2e35ec6a185c11b1e34ac5178f731d4e34047ec8de121ca29b45e890671b2937ee70b8dfb19f624bc6898d81163e2e8c6a78c651b022eec80c83e51a7a35ec671826d1cd9338e7e58d5b15420f7c55f901907ca34f46978507216e05ec6ea8d55185230c42f8841319c639da5d1cff318ca312480c83e51a7a385c6bd8b9319f624bc6898b4316a642f46a185c11b1e34ac7ec86f71aee29a4005907b1e662c1c7778b030a123ac47c68b09161a2e8c75b4ce399c638da6fdcff320320f9469e8e171af636046a185c11b1e34bc58f8dfb1fe632c46c0901907ca34f46a185c11b1e34bc58f85071ede2e646328d331ab622d46ea8df31e5a002c6bb90a49bf736ac6fd8d711a9e3d345cc4dfb9fe62d0c80c83e51a7a385c6bd8d811a8617046c78b1f1bf6353c7a68b9909423ffc6ad50a59f96353a699cb8f196a36fa7b7ccb11b0234bc28384a11ab62e3c65a8dbf18d20b8c6ea4e63993a23127a6cff3196233ec4978d13168642f480c83e51a7a385c6bd8d811a8617046c78d2b1a5e3f642838c651cda3f2c4878d5b0dee35dc08588b514d2002c6aa8dd520f637cc7998f8d09023372736cc6517262d0c65a8e6d1e9a3e326b8cd2f0a0e31ec1718dd49cdb39b40054f4d8f5e0e647a68e949be734bc31e85d51b5542de58f8d811c9b247c6a74e6d996a2e3c5a18b1f1b02343c74a84571a9d36fe5a1828d1e5a36fc74a50d58dce2d9c78fcb09161a3bc2644cfcb19ee3a526cfcd151d75401655f8c311c6e397c671cf6500f5368e09c8da2a157286c709800b1ea62d0c12b86bd21562f2a67dcff320320f9469e8d430b82363c67d8b99217a2a347568b111c2e35ec7ec86710176439267dcff320320f9469e90bd151a3ab458a8b1319f619a41bc8ce3163e36044878d4e99c733cc3388fe5017630f285ecff320320f9469e8d430b82363c85e8b9919c61bdc8028b1516263baa802cff320320f9469e8e171a8617046c790bd1732338c6bb80ff0dee29a48028d55192a367c34b89c31cf9367e7f9901907ca34f470b8d7b1b02350c2e08d8f217a2e646718d1505ea367c22a86f714d240146aa8e0d153a) (ReplayFast.packedGroup 6 0x41d2836d01907ca34f46a185c11b1e278c5cc4edd9b022cfc6ad8ec7217a1de46f389e31ed32e346978b5720320f9469e8e171d56355470a8ba313563c642c48b471c313a862838d2f1baa308c7c98a9d217a34047ec8ea120b23e6444e8f0b1e0e2b246178a731e052cfe7c98a9d20320f9469e8d430b82363c6958d2f217a34047ec850715862cfc2e68f691e823b7454e908120320f9469e8d430b82363c83689e321622e6276ecdd51d42416444e8f0b185e3b743058b211e0d41b64f18e171d5642dc54890bd15863e4c54e901907ca34f46a185c11b1e34ac697850720da3edc6aa810b2106385c80c83e51a7a3e4c85e8ac31d5642dc8368fb71aaa042c59f85cd1e8234bc86c901907ca34f46a185c11b1e34ac5178f93217a34047ec860b1e0e323466350d99e06303464690d8a10733147a68c212106372a5aed01907ca34f46a185c11b1e34ac7b98b5c9e7742dc5489083a0be1bd40038d771486420a59fd0bd15863e4c54e901907ca34f46a185c11b1e34bc2838b3f13c6409c7558d5520da3cec5cc8dbd217a2b0c7c98a9d1fb222d47378b811e1630d47818859202936f67068dd51f6f40fc6d24f3ba10242c660f84a11f5141b6680901907ca34f46a185c11b1e34ac7b98ea713c628bc6ca8a9d1a5e42f4524817120da15ec8588ac31e7542c638b8e32a07f40641f28d2f217a141c60a8c7f18f63854662844f1e0539d680c83e51a7a36946aa8d7d1d5233e46618d211ce936966368a910972395c37a80071ba635dc841869716963e1a7c7d01907ca34f46a185c11b1e352468e8cd51cea330a80ad0bd15863e4c61a8fc69f2713146c08d2f1f26356c6af9015191a331a80ad01907ca34f46a185c11b1e34ac80a9042952334bc16282491b55417e58f8d8120be353a7c9cf9321a62e7480c83e51a7a350c2e08d8f1a564054548889d20852a465488c1f098a2a746468f8e9f2740641f28d3d1a8617046c78d2b202a131454e8ea1113a410a5afd01907ca34f46a185c118de318c5af4a91a0320f9469e8d430b82363c6959015098a2a447079042952340641f28d3d1a8617046c78d2b202a2a4444e904295232a447c98b1f1b02323480a89e1098a2a7480c83e51a7a350c2e08d8f1a563e3c7508c131b4a40fc5e88d49169a2bdc6bb8d4f0dea417a6d2c2ff217a29246978da51942098c858901907ca34f45d68d551f6d42c66d58b47209d2a4680a901907ca34f46a185c11b1e2a427c9d01907ca34f46a185c11b1e34ac80a8f731f262f5477c90b09f273e4c536901907ca34f46a185c11b1e34ac736c605131a41327c9d01907ca34f46a185c11b1e34ac7ef90030c0a330a750cd2f0a0e3754817900aa02b131480a8c8d2185405680a8a9d1d422a748408c1f1f26296480c83e51a7a350c2e08d8f1a563dcc7538d01030e3652750cc8d1b0234bc8178d5f1ab62c7c65d8ea11a9e2e745a38c21182629ac80c83e51a7a350c2e08d8f1a5639b480c83e51a7a350c2e0905f0dea35dc7e588c91b7939b67368d1320423bdc1e087cb00d234746a48f8506f235dc6da86f51922313c72c4ea19b0234bc8178d5f1ab62e7458f8ea1197232ec85e8a6b0bb21314615901907ca34f46a185c11b1e352c5f1860b15ae278c8138b991d5631b47678bf917fa344c70a82ff18fe395c37a8d7721493b3e85e8a4b1d9e3b447e48c011821417e17f8d2f1a4e417c6f150059b0240641f28d3d1a8617046c78d2b1a5e2c7c4f18dcb1732353c802901907ca34f46a185c11b1e34ac6e582ff13c62e645ce856b1bc637a437a50059b562e3469386f51a1e40126f4cd77164540562628c8d20293cd67ae88dca02b2a7469790bd0a0e3e647cb901501ee2eec6624b3f953a34bc85e87530216357c7374b2398da3f2a7dacc691e5934367738cdf1a19316e1a78b4d1c31379e3ec90bd1b02379c6ad8ac3170235ac4ad4de79d8e2e344f190bd033630c43ec8ac71f8e131482c87211b022c7c6a78ec720320f9469e8d430b82363c69590371bce2b7462d841309062a6c6e58fb51731379e65a8b4f20320f9469e8d430b82363c6958c13184e30a460e8b991b9609b46f38d211a0e1414811cf851bf7345417a900497032a845c0500584da2d3422b8e949ad72b1c6b55037a0320f9469e90dd1d5a40da56ece7715ba393a62dcd811b86356c62d8413177642f480c83e51a7a40146fd90231a42437482c8d6b0989316e2418413177642f480c83e51a7a3ed477b8d1d1a4238a486e90591ad613127dacb4d189234bc5ab8b8d18d63ed47558fb7931a23245424fb598e640641f28e151906221c6228fb31f6a3edc62d8b0d119226345918b0315fe2cfa811c8c9131a408a6fdcc9b20320f9469e8d431dee2cb468e8dfb1bad40162098e289e33320c4438fc29c5340641f28d3d1a8617046c78d2b1c51419e80c83e51a7a350c2e08c6718ba2d7a6e1cbbb217a34bc2838ac307be370c7a68dd50be238dc03d8f6520ce326c5dd85071a5e3d346ea8caf217a2b0c1ef85f11c6e01ec7b28f6312b618e478c8ce320093c665dd8d01217a2b0c1ef85071a5e3d346ea85f11c6e18e480c83e51a7a350c2e08d8f1a562c847ec8f1912de326c657807b1eca3d8c79a895b1bd225bc85e901907ca34f46a185c11b1e34ac7b98ea71a022b8c3378c311f8e)) (q (ReplayFast.packedGroup 6 0x3dcc7538d011d421d4c68f807b17d63d8452a8cf1216e357c6f54ea19b063b1c5508dc30a0e34bc2f88dd519763e4c80c83e51a7a3a846fa8d451e8237c283ecf931aea31ec80c83e51a7a351472b84b91aaa409a6afcd5f030e365285bd0bd0ea62a846e18c1318f640641f28d3d1a8617046c78d2b216e417c72b870b204e372c755907d1c2933c664d8ec71542370c6098f931c52322c6788aa31bd529567c989e3206d3d066e98d549beb2cfc7638aa11b86304c63d901907ca34f472b84b91aaa409a6a2cf9320320f9469e8d810ee61fb45428d451b123552750cc25209340641f28d3d1a8638a46eb8b2d131a40641f28d3d1c52232486e90489b0732ec7c9901907ca34f469790bd1fb2141c6c18f0b0d8637547508df5163e36046a7856b20320f9469e8cb10942409c6aa84b91e82378a6facdf5143e278c81390371d5635546348e151ae231fc52a4f41800e374c5e6cd991f69374e80c83e51a7a40dc86e8dd317ad295680c83e51a7a278c81390371aaa3ed425c8a54a05f2cfc80c83e51a7a350c2e08d8f217a29244f19027173236946aa4b3fa0320f9469e8b3ea07312e438590389d433f6478590bd0216066c6fa4d5f82162a847d54b3f9ae242dc6aa8bd71afa33e27c9ccaf164236046978f931a5e357c59f4f939ab63e4c8178ea09f273e4c5e68f4115224204590901907ca34f46a185c11b1e34ac7b98ea71a02409c6ca8e991d5640145ce8a91217a292c80c83e51a5e141c4ac8bf916b22f7c70a860b18fe331472b8b8d1bb940168028c1f21a1377678c853c9e8340641f28d3d1a8617046c78d2b217a0bfc38590271b963aac4ac8b591c292f366c08f93164234bc6808fd91e0e2f3465d902f1abe356c7a08d0116423e4c7ec8f07113a40641f28d3d1a8617046c78d2b1ee63a9c85e8a49022636546ee9005183e43425e6cb21179a3a827a0ca6d1b0234bc8178d5f1ab63d0465d889d1f263bf477f9081164240641f28d3d1a8617046c78d2b1ee63a9c85e8d011fb2278c8138d951d32372c75582eb1c1e22346fe819702622e647188ae11b063c2c80389e3173a40641f28d3d1a8617046c78d2b1ee63a9c58a8b131afe35cc17a8fd30f1a39ba803d04d0f1a401c7c98eff203236c453f5007a00e31fc70a8a1f17f6433253fc3e51a7a32a425c870b104e35546b38e151c0e29fc5fd885f1842383c44690b29e8340641f28d3d1a8617046c78d2b131a18148264f3ba0320f9469e8d430b82363c5cc8f3b16b92f366c08b3f1ab62e748698d0116423e4c7ec8f0714da420480c83e51a7a350c2e08d8f1a563dcc75390bd13c6409c6ca8eab1d322f348408e991b02409c7558d01164240641f28d3d1a8617046c78d2b1ee63a9c6ca89e3167e356c5ce90d31f2634bc85e8507097226ac7a089ab0972420474c8b9d168e413a7a0cdab198a2eb45648dcb207e37f472b8b990dea343c7374bcd9aaa2f345dd8b8d18f63d047af82eb1b022cfc6ad8a6d20320f9469e8d430b82363c6958ca10e3e1e346c8904d11de3c441d98e409ebf3d7c8268b51209e32a417f8dcb1c1e3a8c86b4bcda1023a646c090271d5629b44f18ad1167e356c5ce90d31f263bfc80c83e51a7a350c2e08d8f1a5634bc85e85071b563314564903f1b62395c80386f519421e346bb8e1b209a2f345248bf31b8a40a27afc89d153a2924131847b205237147cb4db1a04e3aac80c83e51a7a350c2e08d8f1a5642f465482ff0e16372c70a8bfb1b61401e5ce90d3163e360472b86f51a1e3a5c4ce8d4e9d333404590901907ca34f46a185c11b1e34ac7b98ea71b2a278c6378c6d1b9637f45cc4f419c360aec7d94b21a0320f9469e8d430b82363c6958a5916413a8685e8ac71d423d042838d2f1baa42f474c900714ae20047af8c231b0234bc59f8d5b16ae3e4c780901907ca34f46a185c11b1e34ac7b98ea71a022b2c7638de7171a36f48418fa113c6409c6ca8b991aaa2d345d189ab1c320bd468a8d7f15022f54446819717f60b0c7295083967e379c7638d811ab63e4c4f18b1f1b0230c46a78b8d1a5e2d5c80c83e51a7a350c2e08d8f1a5642f470b8b991d5635545a6826d1356386417a85891a2a3c6470a8a1f21062fec5408dcaa00f2eec6c1900715de32ac44e8f311846360459f8d5b153a420480c83e51a7a350c2e08d8f1a563dcc7538d0113c6409c6ca8eab05d6385476e8f93217a1f646b54edd9aaa3b745a68a571a5e2d5c80c83e51a7a350c2e08d8f1a563dcc5d189ab07aa39bc17a8d0f1a2a35fc2d68a811d262f546568197191a3b5276ecb9905c63ea274ccea10a0e36046978dd5167e356c7c98efd1dfe42f46808fd91e0e3a647638de71dba3edc6f388011eca3d8c0988c231f260b8c6188ce31cbd3ede7db8c1513c63da450f8c4117fa3a727dbcd81167e356c76390bd149629ac7db847920da360459f8d5b168e3b1c5c68c731bce3e4c54e8c2b20320f9469e8b1f189242c417a85891a2a353c136890f1802342c6d68a891e563dfc11d86971aaa385a74ccd2f217a3f645dd8f0b0c16401a74bce97166e3a62737cb4d051a3a5a6decc23153a42041718f94a1b318548385025969a26ac27290251c31420e77e8eff1ad23a762858ca31d393ede5c68d2f16ae3f0c2c4906d21632e346c08d2f16ae2c7c6a7826d08ae) (ReplayFast.packedGroup 6 0x363c6f38c6513c62e626f3cf9313c640da5ddd0bd158e36045dd8de71b06356c5c6901907ca34f458f8c37169e32d48138eab1aaa2e8c5ab8e151a9e115c74a8f190b112d5e5ab90bd1866287c7e34df19a1e3eca61bcf9313c640da5abc1371b02360c6ad8b8d1f2634bc58f8b57186e35f470b8df1169e2f5c81181371536309c7ca5023a19e353c41b826d20452f5e6be8cf91f2637c46328c6717ae43545964c378e4204dc5dd8de71f2640641f28d3d1a863aac6aa8c37204a43545f890671bae31845964c379b02360c6ad8bbb1bce40641f28d3d1aaa26ac5d18eab1a5e2d5c3ae8b8d186e373c81e85891e3242b470a50259b02360c6ad89ab174634bc5ab8b8d1f2640641f28d3d204a304c6978b57171a2eec80c83e51a7a350c2e08d8f207a319463385891a923c6468e8e151dee0b0c6198adca04b40dc86e8bd70bd64092856ce29191a30a48564dcf9b02360c6ad8f9320320f9469e903721ba2f5c5a68dce986f04dc54d8c271f29360e69790bd0a0e2b0c6c1895b186e2eec8178c3717760f7c6c1895b026e2a8485e8ac31f2640641f28d3d18f63d3473a8def1c6e1d4c65d8fbf1aaa2b9425c8e571ba643548244dd39f2635146e94fbfa17a30dc5dd8ac31b06256c73a8def02e23e4c7df502f9baa22d45c04e75986e3d3463d8d8313c22a847c984a1021639d41ca902f152234e46f88ea90316330c6468e3a9ceb042c2508cb1186e3d3463d8bbb07be360c4ad8aa1217a2b0c71f8171152234e46be8e75219d2a46548810b094230dc7c98d451e8130de6978507198a30dc36188b51dc130de6ea9027186e2a446978dab1b06256c55090bd15863e4c80c83e51a7a3aac6aa84b91ae23f3c65089e91b221c4468f8edf000e2f347a04fcfa0320f9469e8c371aaa35c425c8eab152234bc6d58d8312b62a8485e8ac31f263f3c80c83e51a7a30dc6aa8d7109722a447488ca51b0234bc6d58b1f1f7a36046978dab117e35c425c8a91217a2c7c37a853d1eba354c77488dd1d262ca47c18e451a9e22cc7304fbd9bc615ac6a74fcf9b2222943888d1f1dbe001c7a08d991f693b7e5488b1f1b023b7c6f14c378a0e34bc6628e91186e42f42278d8312b604dc5508ac31a021d4c08589411a3e1c447e78fbd1c6a272425e8f0f0c42357481d84e918162fec52489e31f523cea748c5071b0234bc6628dab1b06256c09b8aa1217a2b0c80c83e5163e34047488cbb15ae2b643618dd51ace32ec80c83e5163e3604658810b20723d0c7c984a11aea001c7a08d991e59359e6b387531a3e1c446a7819b1f9e38d44e484bd0c4235747f190271d3236c47558e151b2231fc2a888bf10622d8479a8e929acf360c4ad8aa1217a2b0c7c98d671a3e05c459f90bd1542360c4ad8ac31ace347c452817120320f9481c81371f2634f464790d517e22d7c7df8eab1aaa38546c88d7118fe22fc72b86f51eba3d5c6f688dd1f3e38a45c3903715d2216c04a8bc4967f2cfc7c78a8520320f9469e8eab1aaa385463f8da4950b2a146f84e918a0e34bc6628ee11a5e36ac7c984a10a0e34bc45a8dd51aea40641f28e910a0e34bc45a8dd5152240641f28a851d56385463f8d39000e36647964e919be23d047558d3918fe38527dfcdf11d52062c6614d67a0320f9481c8d83026e3e4c58f8d8119661c446a7856b1ace1bd47ae8f571bda23747df8d3d1d56355470a8d91117e27a44598e911f3e2e1a7dfca851be1359e7c9901907ca34f46f18d71167e359c6aa90d517e238546f8906718fe2d827a1cde31dbf15ac6a74ee1985a360c4ad8aa1217a2b0c71e8e37180230d47508ee11dbe3f3c37082dd1e853a866008ac3154238f4750839710b23efa6c1cd2f0a0e360c6c48f031962128408588b51baa40fc713907ca07f36ac54285071a5e22d46ea8c691c4e42f45618eab207e34e40038d991e593c0e6c48d83154242f45618fd91e063c2c1ef8e3700f62fac7b090d51c513d867b085071a5e3c0c6628fd91e163e746ea8d891c4e37d2542c7ed0ee62a126facd451be93d866c190bd15862a847ec8f031e160f7c71b807b1ec22fac2838d2f198a3e746ea8d891c4e2c8480c83e51a7a350c2e08d8f1a563dcc7538d0119e242dc6af8dea9e0730d46978ad31b56141c7ce8dd51b12389c6c190bd158640641f28f03089e370c03d8beb1f8e066c81390391d563ed481f8c691c4e286c69f8e57167e43547144dc39b062a8485e8ac31c7a21647e34f9d9b062a8485e8ac31fb23e746c48aa11a5e141c6e18acb1b1230a47144acb9b062b2c6c08d2f15a636ac85e8c2f00f63d946c48b1f20320f9469e8d430b82363c72f8e77196e19446a78d6b13c6409c5cc8eab1aaa36840c984f9121e31947038e0d093e3c546e34dc3998a370c6148e289f3b38f45c08f0b186a3f1c42c8c2f1e053c566cc8eba959730bc565807b1eca2fac31c8f15184e2fc472f8e770ca23e726c4cf9313c640da750caa115860b7471b4f419be240641f28d3d0942042c7a04d39952240641f28d3d1962042c69c8e569e9b2a847c98c131aea12847a64d839f2640641f28d3d1a5e141c65d8d831d8e17c46ea8c7b1d4232c4250810b1aea41f486e8df117ae355425c8d891cad3a862838d2f1b0617c46ea8adf1d8e32ec55090bd15862c8480c83e51a7a350c2e08d8f1a56))) (q (q (ReplayFast.packedGroup 6 0x3e4a682c6871f253ce609d8f92982b08947c94d018e463e4a857c4c9160e42ba7b7c5eb1edd3b1e6388b25204d42f631e8f2ca04f35dc00586f718f63b6412b8ef098ef2d2c636889719de3e1c5808eeb0ded2c7e6bb8cf29bb732346ed4c179552305a54bcaad15862a5a6b9cb4721913f4e4f18cc31a6e42a48268fd3162a35ca54acc231552330453d8a949cdb2324736505f9a0e437420390c2973b3a546ad4eb18fda3ac26d5cb97173633166648cc49c2f0f9469e90dc9f830ca47e04ed39f2626c46d98bb720b2332267dcfef19f63d42651cd430b8133365ca8ccca0df3e4c436906e99af2e3c3428e189a5f335c6974be997d234ba831d0631a5d2ee65dc8d2e979f2f3c6975079a0f234ba6c6cd8d1a5d33166628d2e9fdb3fb46974dd59baa34ba832c07920c93ece63d8b9308f23eca758c7731d613b662ea8b431f19394662e8b6e9983308c5548f989ed7182c843cc2f210d3e9643383a3015a3e947b58fa29be337c474a4d9da0a234ac7ef4fef9a5e3fbc6ce8ccf15e93ad66248b491d6940c654f903094f729ec7cc507b98de049c72b4a7b94f63e42739c7430f663bd2692cdf91459343666f8ee71a1a34942698e7296632cc47c64d1d9a3a3354546907a96df2d0c5b7503584ae40d26ecca4904c637625ccc56b058a378a707cf931362383a7fdcd211f2604ec6c78ffa9d9b3e4c4d88a9d184225647668ad91f312ebe63180fd1cb133fe58d8b1918752f865818aff1ddd335e65c8a5d14c62fa47b882c317a9400e6328cf307323e327faca6314ba32e46978be909060b0c5388ff52005329e5758aed1d61406669e83e519520cd4413824d1aae34bc5f48af52032333c6ce8ca71b021f647e68cd7158a3cda653cd3d07ca32a419a8827049a355c6978be915ea333c5b48d511b663674277901914e217046c78d2b194e28d45c58be11a7a0f946548335104e09346ab8d2f17d22bd46678b691aa240646ce84ef194e28d45c58e9f14e217046c78ad3177233fc5d74be19e6e33246e58ccd1d3e17046ce8c3920320dec6148bfb15ba2f8465882e319562e346c7845720ea0bd42c48d151f8631547e589e31731329e53885c11b1e34ac6978be915ea333c6ce8c391802329c80c837b054a089450f8abd21a6335c66089e318522fec79b8ad9145e393c6168e5119463b627e6c8630fb2404a651cca303463f343198e7899ff278c80c8d9d17f6363c6958ac51362404c5f08cb105c60a0c5cc904319b6383c6eb8cff1da52ebe6958dca99af34bc5f48af5199e2da466b8d511d3e36cc6648d9d187240641bd8add183a30a46138dcb08ae34ac6988d8f17da09b42e0907110123462869c86314e23fd46e54d8396c6353a66bd01910da34bc5c58be9157e35446d98bb7199222d45c04be997d22fec5194b05960a2c0466b4ce992be20246ef8ce91d25360680c90691b3a333c6978fef15e93b4e68e8cd51da534de4f18b1b163234da81bcaf51ada3cdc6644c378bee2d8c6978d4f172e2e6c5dc4f7b9b1e3e4c09d8d211a922fc468350c39f2626c48614c17982e07647bd4f939f2630dc4f19036986f30dc6c08d831ab6434c6978baf000e366470b8fb51b552ebe5d78d811b06356c61b90d3173a40641f28d3d1a8617046c78d2b20be372a5d7cf93175e278c81b4baf9b02360c6ad8c3721a634bc5d78c3718d236046c18d5b169e434c5ce8b1f0016286c6878d3f18ee2e3463d8e951cb22dec6a74c77986e31a450d8d3f18ee32a46c08d831ab6409c75590d3173a32e47c9901907ca34bc85e85071b563b1c6628ac91a02396460a8c7f1c2a113c5fd8a1f1ad2252c79c8d05195e396a5d7ce171f6a36aa70bcc3718d236046c18d5b21a62e7458f8b9518f6353c70b8d81163e353c61b8d831ab62e345a790d3173a2dec74a85891a1e345c0498bae9c2f396437a853d1a1e294a680cd81186e2c7c2b58d4e98ef36046c18d5b186e434c5ce8d2f163e395c6f18c7b18ed2ebe61b8c691b02360c6ad8b4f21a62e74697800b0dea3e3472b8de318f62ebc6d54b219aee002c7c64c3793c6141c6c08d2f1baa30dc6628c2f217a2b246d58d831ab63e4c590901907ca34f46a185c11b1e34ac7b98ea7163e340470b90371ad634bc6d58cb5163e36046a7826d19b535ae5cc8a9b184e0b8c6a78d6b1aaa2e8c7ca88df026e2fac7b38fc700b6365450f81871e122d746028f0d1b02360c6ad899d1f2640dc65a8b4f164240641f28d3d1a8617046808fd917f23c1c53682eb032e39745688f171a423264683890518ba25cc7c6800b0d7a3d6a5aecb5d1d0a292c6f08a6f21313c262838d811a5e30dc6628c2f163e0b8c85e8ac91f2a04dc7e38c971a022c8480c83e51a7a350c2e08d8f1a563dcc7538d951ece17cc6c18d5b1c2e2a6c6b58d55174636ac6a7899d184e2a1c7c99037196a3aac6168f091f72381c7c99037191638a2703cb5d06ce39e465481c91c0e26ac24f8d3b1d2d378653586051bc13e561718c2715363e526b5c2e3184e42f46b581371f51379e4978c3c99b731947968cdb1f9537ee5c68dfa986f3e4c61b8d81163e353c6c08d831ab632d45a78de717760b8c6588b8d20320f9469e8d430b82363c22b8e9505ea34547e58d491a3a33547694c3793c640da644c4571911379e5dd82e320320f9469e8d430b82) (ReplayFast.packedGroup 6 0x32bc6404ab59e722ad2862d0c51f2529165228f92a12342447c95009a0123e4a691cd231f2541a68348f92946b28d47c94e039c063e4a682cf3917b139766828e5c9b0b35ac6c24c1b9f2614cc60d82250d0e422c6028e5c9b5f341460a8daea02f405c7c94bf19e722fc2717cf951c5d3f466578fd0a0d73ce48354b559e722d525eecc1517b92fce6578bf29c5734047154e059a02381284bd0971f2537f679c8dfca11332bc8444b359a0a2cd2599cb331f252dae5b58f92a05b3e548164e8397463a0a5f2cf9517c932166578c84998f32bc663505ba0b63e4a842d0851f254276657909ca137426c7c94da99e7236a2809d0131f253eee7dd8f929acb35947554e159c2a3aaa65fccaf197d352e6578d4a9af735ec7894e119c223c4a6c8cd911d5535566aa8f129c4735ac71150119ad6404276dcedb1f253b5e76b8f9294f3340453c4e019f2a3802704cf391c112f0e6828bc29d1730547454fab9e723eaa7d4cf391f513e666578f989f2f32bc7cb4e7f9a0239fa73ccc151cf139de5f58e769f2332bc7c84e5f97d6397a6b4cba31ad137fe60a8dfe9cab305472a4e53982a394a727cbeb1c9d396e72d8e4a9c93396c7244e479cb6391a71fcf951c7d38f67ca8e3c9c77340471d4e399cb638e271bcf951c6d347e7ca8d1e9c6734047194e2d9a0238b2559cf3915422afc55981d11ea23f5c69884a1183e3ea2559cab31f2632bc5508d311fae3d4454c8caf154229cc8218c8d198d2a6676d8c0d191a3e62539ccaf1f2629dc5398f971f32040c599504b9f26350c5cc84b90e16412a543cf95195e2a1c6988b3715422a646588fd71ea2074471b8177191a3e5a6cfc56b1b3e293a7fccfdf1ff12cde7ca8b8d17062e2c5698b9515322cdc7f788b5170233246b68a5d14c6278c5e88d2b1b1e17046038eb11f263e546578c0717262e345c18b8b15422e9c5d28ad3172a2a646ce8cc91b6635b46a7908d1fae34ac6988d8f0b8234648048d571af23fbc0778c231c6e05dc7c84eb19a6228dc7ca8d6b172634645c68b8317162b4c5ca8a991fde36045c08a71199236cc6b68d4f15622adc4878d8519e61bdc5348a4119fa3ac259bcb831b062e9c5d28b3713c638944878d79123e293c37b8d770dea349c5848b5c9c4b30544f18d1d180e2e547128db31992332c5c18d83171a2e2c5c98ba7174a2cec59c8fad1a6235242e08d1917ee29c425c8a6d000e14f46cc8a751e0e2b448288da7125e2dbc6e58ef1191a2ffc5ee4ad1995e2a8407b883d191a3e5a783ccaf18c63c1a536ccaf16c23ff4783cc6917da28dc41e90529c4b2e0c6c18ba7174a2cdc6a88e25180e34c47eb4e25921e31b448f8a4f1aee1bd466884b916c13ac60c58cc29af3247c5918c6d0e1635e26cecf9515420f7c41e8e36980f2e345c18a871715369e8288bed1b1e31745b787cb0b82286c5388d3f0972369a543cf3909422a9c5598fa91f263ce45438a99180e29146ce81871f5536764f1901b176a01747ed8c3b14b2297c7588d9c95673ce455384a1183e3ea2597cf39165d412e5388e031aad3ca637a80071ea63c8c5e490011e513dae7c98cb91da633340108f6a95bf3e5471e8adf1a3d302e5d18c0d181635a2867cdd7219d36ee3f988e11b753aae7558f12a13f36ac84f8fd4a08b32bc8224d7da1463862789cf131afa412a65accb51a7a2ef41f28af515662adc7124fdf94ba298c7ef4fd99d3e26ac74b4f8b972e2e6c5dc4f0d9a022ab40b88a78a13f36cc76ccccd199139ce5c78e731d2942f600590bd02d63b6475e4aaf955e427a78ecb6908ae2e3c78e8e94960b2bd46c78d2b20a9290658a8b131dd53c763a187b31d7933465b48fd50dea33445b48fd5195224d438582ff1e3a29046be904b1e2533465cc8cd118da3f1c75e4cd18dea2e645b48cd104923af2668c9e30dea2e645b48de316f633445b486f51a863af469e8d27160a0f92668c5c11f5a33447d686f517322da432d8f0c99a33af47868d270942356c6488b47171a354474a83e50b1234f46aa8cd0a1a71f2c5e54fc798f6092472b4b0599222bd2786cf391f5a1bd475e8c7b1cae304c54d8fa89f5b278c68e8d8f1a9129065b48a411f5a0f9457a908d1aae287c7b34fad9f26278c68e8eab1a7a38546a18d552012170432d8d8f1a9129067c98f391d56278c6488d5107ca34f470a8d431af635542e08e031ab635cc17a90cb1afe29d45e0865b15362902648cf391fae28cc7ee8dfd1a613c7663682ff104e1c2c49a8ca916d23f5437a82710bf23f2c48786f706f2345478e8ce713c629a47d78cd11a06356c5848b5d189e31ec1118c911d7a064c75d8fad117e3c3410f8b051dd62ed46468fc71ece305469e8d5707ca2bd48698f8b17f62f727e3cf931d5635548468e031f8d3c3637a893518da3f2c37b870b05fe2c245ae822316d231ec75e819306f23c744138d15121e3aec7d688bf19b629a467380ff12122c147758b131cf92d766368c4916d239642b587cb1dea31cc7784b099612311c58a8eea9e1331ec72c4d0398da3f2c68a82f5126a115c4848e969ecf34f46ab8f6707ca2fec5198af499a333446818eea9f8f38546a883e49ecf2e8c69e8d5707ca30e457a8ab11ad12fae1bd8f929f2b21b47c94ba3854a3e4a65ac7931f2535ae2338f929cb703647c94caf9362)) (q (ReplayFast.packedGroup 6 0x32dc3b68e951e96351c2c48c9915f219647728ceb1cb6392461e8c9d1942325c58388c495ab104c6e54e219f16360c22b8b47118e3a541b98e209a9734846118c1d146e341a7b5cd6917f6372a65fc83d197d35460e88ac11c6d411682280f7213d2bce3858ba69e3b3484755856b1b7e43746a185c11f1635ec4878b2316821bdc1bc8d771a2a29a437a82f51e3a2e2c0e890a71732414c72c82ff1a0e313c5794eb38cb641ca576cc311ced2de67c38b791f112bae5758aed1d65377e27c8b4318ba339284dc4b91731339650d8e1300163d4c67281930d7a2f248008eb299ff2a7c6e08a5b14b2411c6ca501f9b8229ac52d8a59125e062c810904d153e411c6ca4dc19b8229ac80f8ea71ee634ac3f690509b8329ac80f8dc119fe426c4648efa99ff29ac80f89e319fe1bd46ef8d3d07ca37047c58a5d1aa23dac7f78a9d15ea3d4484f8d4b1df6349c667509b92b2426a6a5cc2112b2352a6efce731d4d37066468dc09ce7350c2e08d8f1a563dca6e0ca6b203e3a9c52e90c31b8232ec7398d3d07ca3e2c6a88af518823dcc6d98d2b1b1e2fb42e0833d1a32377c68c8f8b1aa2310465d8ad5190a20f47f88c431a622bdc67f8fb29bbf427c66481d1095a03f45c58ddf051a38740fd4e739d4e3dcc6958d8f1a8617026e0ca6b203e42744648efa9f2703f473d4fcd968631944878d4c98a336fc6c04ca3994634aa795caff1606312468a8f2b18a235325facd2d19852f1e5808aff178d409e5a9902717e934866908d1c9947328c6c750199aae35525b8c9d11b26356a7f9c4ed1b1934764f18d1c97433d745cc8d27174142be2fb846120ee115c74b4cdd8f8617ac5838cdd18a208ec2f58b41215e31245118a391fe5390e5b88e429d573e2c6a8506f914a41ba867cc271846433a6dfccfd19aa3f7c8518f8b1b06369e6d38b2296c333546328cfd1fbe428c7c58d831f96369e66d86f71a2a0bd45294cd59f1633546988fd71aa22d8c6d38bf719fa36047128c6921462d3c22b8b611b7e3a545dc858901263db26d3cf8b19aa34c47eb8d511b662bd46d38d491b1e17046a18d3d19fa34647558c1318d231746338fef17da372c3ec8c310826393c5f5876d213e33246a38ac520323f347c950199aae40640fa855119d13aae67e8da719aa35246c785c11a322e3c6988eab19522d847f78413125e372a755ccfd1b4e33546a48d8f0b8234645c78ab921462d3c7558cfd1b4e33546a48d8f0b8234645c78f8b1a623f5c6a88b6308ae36cc8518b4f0fb230c46e089e3183a30a45f68dcb0d7a2dbc12b858b00161b9c50d8f531c36384c5e490011dd937065f58cc910123702755cfef1c4a36fc5dc8c7b1ffd2d867128f8b1b06428c5a784571b7e3a545dc88c718f634fc5b04cd599aa363c2e08cfd21462d3c7c58eab181a304c6138c191fde2fb47128b6f00161b9c6878d831d12115c7398d189d57196c7614cd59a5633547558dca99ab34ac4f18a2f1ee63a9c32d858b15363eac0c3901b1b2a33545308d5899fb3e2c5c58cfd1d0e31a48164fc39f862c6c58c8d249f87413458a8b131a493a1e7438f731d4e3e2c67e8d511b66062c5c5810b157e2d8c701902d177e3f0c2e08fd3155a0d1468f8adf196633247da84f90ad6286c1b48e1d0e2234fc45f8f171ac93f0e7c58b8b19fa40b47018d431aae35445df8fc316c53a1e67e8f8b1aa22e2c6958d8f0b82350c5b18e031aae40b45df8fc39f86286c69f8f169f87350c7c58b8b1c06355c67e8d5116c62efc7da8c43166e221c63f8fc30a7a3c5a816cabf15ea042c7f78d81154240b45c08e87213e0d147004cfd83163e2c5c58c8d0ee61fb467e8cc3068a29bc7ee50999fae3ea4698506389da10548314a6f8af638b26f0ce1b19fe33f2742ca6919f93c5e63f870b16c13e8e6a485c11b1d40b60858503157e2a848168e3d073e427a743cf8b1aa236cc57a8aa10216300455f8e031702427c66486c316da38dc16e8f7914ee3a1c1c68fa297ff18f42ea9062989731f46254da793c63472568ca710b813c1e2e08d8f1a55434660f90d0a01f20245c788251c4a403c6f18bb90a7a11e468b4e259f1610e46c14ba79aee1bd468a8f8b1f8e3afc5cc8d8299031d0c3d98bb895ef2d1c7c58fdf18da2bdc6bb8d1505ea3c746c14feb9f16298c6a88feb1901386621c8b8f1c323a542e5899d1a2e3bd27efcf8b1fbd3ac67c587631b05428e7c590a302ba01fc8318d50980f309c1718ec29fbf09b46c14a999f1605ec6c14e4b98e631246368c7b1de12abe6158dd7155d35e663f8d789b471d8c6d14f13971e04e461b8e189877278c02e8bb518753c366e5904d155a29240b88f0d1c7618dc8214ecd9c1e410c5258bf91d993aae612865b1d85422e32d8d309ad71bd466884b91bc531067f78ed30042333256ecf8b1b063ecc2b58bb897b3074441e909e9f2b41448298bec995f0b8c6138ec29bb730c445a86c31ced305660a8dda982f32bc60b4a979f2a2a5a79ccf3917b12a566578a94998332bc6604a7b995e29ea818cf3920613a867ca8ea0a0533404814500b995e402a6eccd011bb1421e8438f92a0cb41947c950479a02411a761cf391d852fae5f58adc97033e545c05053995e414a601cf3918053a267448f9297472e8c6204b6d96da3e4a518cf391461416665790589903) (ReplayFast.packedGroup 6 0x41447c58bcf17162afc68e8af5196a3e2c5e78b8b15423aac6d988b5197638f471b8b81199e32cc38882dd213e33246008a35177a2db45d48f79195e22cc53b8d491f4a2a645a0890f1bb63aec6098d151f0932d67c58bcf171622d465d8ac31702427c6188c2d1d422db279cced321462b0466650639f162f3c5c58fef20c63f5c6959051116a2afc8514acf942a28d2566cd1d11c22b34567909f1fde3e2c79c8cb51a92042454c84e5168217ac68586f71a2a3b9c66f84551b0e41046dd8ca917d2355a74fc2e31c11419683290429f53309c54d82e31f512f3e5e78e9f1d553ace7598e2115ea427c6938a2f18a233548288a9d01ee32347cb4e21945e363c2e08d431a4e38848488d571d662b4c6218f8b15562e2c6c08e2520ee2fdc3858d83133a2e6468890749a4f3acc7108d2715a62b2456c8ad7188628bc6288f8b15562e2c6c08e2520ee38845fb8af51b1e170464d8ccf133a41d417a88c71a7e2e64654908a9a4f3e2c5558b8b1d6636047128cb920ee38845fb8af518a228bc6c785c11a8634f47a88ccf0336115c83a8589118e33ec78c8d3f1956355c6938df71872351c744817513c634c46b48bfb1df1360671090691fdd41de7558f8b15562e2c710907720d23fba759ca2f18a233548288fd71d6634c2555cd1d145e314466a90511c42042c561875320ba2b7c71e81d1213e2bd484c8fd7183e34c2628ca2f1b1e17046a18e211f16360c6288ac720a22aac7108d8118da3e2c6c1891f033628bc6c785c1169a32046f38e211b023e2c6c1891f1a2a2c8a6f3c2f51bce1bdc6fd8e19177226746448bf71d2e32847114aab9716042c3a98e031556355c71e8cbb01de35e47f74de7923e2c8a850cb4d18ca062c8508de71f0d29866208eaa945f34745178ca914c23bdc6ac8d4918da34ac7108fd717ee3e2c0cd8c891c8e1d4c5c54a2f9a3a3bdc6ac8d4918da34ac7b98ea713c628bc7108a5b1b2a37647e18b4514ca243c48f8ba7149d29967c58d8294c3347477b8d591a9231b46958e211fae2fdc7c5810b19122e2a6accd2b1ee63a9c4f18a2f14b6365454d81870cb63eaa52bcba71f0d32265a68fdf1f16360c6408c889def38848348fee9df33dcc58e8ef91dee295c8498d5894b7296c53090429c433e2c7108b8b14ca34ac8168d211a3a29946958f8b1c422e2c5508e0302162afc67e8d8319f23f5c7558db3214e29145ca8cc91b3a43746eb8d571a3235e47d98d49219e30ea522cd1d14ca34ac7eb8eab1f16388485389e3145e3dcc7538b8b1542380c0858abf1b0630045dc8f51185a29146ca8b2f1a92247c6368d791aae3c72816cfd7205929967c58e211716042c55f8cfd1b0641448518fef14ca247c6df8e2119fa41447c58b8b157e042c8518fef158a363c2e0904b1b3a074484f8af51c06350c6ab8d8314ca247c5438f190a7a349c648504b9c4233f48288f8b1b062e2c55f810b21463fbc532891f150e2b147018d8f0b82350c6ab8f9518c636fc78c853d1e2d428e5508c2301de3e440bb8e3694cb3e2c7108b8b1c06363c2e08d431aae346463f8a651c4233f48288f8b1b06345459190a3049236fa851cf8b1b0634545918e211716380c6c785c11a86355c68c8cfd20a2042c8518dbe94cb001c5628a651b1e17047c5904b1b0529965dc8b3714c92b1612482c5177136fe7c58e2115662e2a851cc7f1f162e2c55f8d9d172a2b4c59b863519923db46b6853d20f63242710ce211fde38947c58d831902115c5a390a31b1e170468c8b8f1d2a0bd468a8b23118e34fc6878dbf20a2326c7598d311fae3ecc7a88ac5186a3e2c6c18d1516463c8c6c785c117723d442b58de31952340c7ca8ad921171c2c17f8d4314e2355c4f188631ad2432c6bf8fbb17f6422c8104d038d7a2ebc63186b1189e434a851cd1d1c423fbc6408e251f16360c22b8b472146340c68e8d1516463acc6a44d0385ea001c74a8b8d177215ac7598de31a063522851cd2113c638847f78c811c4a36fc7c58d8308ae2d1c67c8dd7146e34645c78e9505ea345453a90cb1afe2c8c5e0865b1536433e0c38faa9c4334847c58d8319f238845c78b8d1a322ee42e090cf1b1e3f7c6958a7b1bae428c66d4e218fb232e47c58d831c4209b466a8b5520a22a746118ad51a62382484c900a95ab3e2c6c18e2104da33545aa905114f741646118a9d186232e47eb8eab15ea310484f8a7b158a3b6c539904296ab34745aa8d489c4334747108ad51a3a388466a87d919722d846a49051153a308c62090991d552b5656a8cd520a22a746118c8d1f312b565aa8d4896c31f6454d8c271f51433e6908d1d19aa1f6465c8cf90b82375c8678d8f153a34ac6a48e091fae402e04e8eab1882402a710c7d918623e2c6c18e2119da3a947e58b611a9631ac56a8e5b197231047558c9d1f162ae46c18457168e32ec74a858919d6326c7108ced1f9631ac72d8cb918823aac7fa8c5518a63a945b08d4b121e342c3ec8c311a8634646ab8fff101215445dc8f45195233a46864f459e8a326c7278cb71e96326457c8e49187a325c58386fe993b17046c78d2b1fad2b567ca8e771a562b52674c1f519d1396e6908b471f16360c4878e2119da342c7e58c6b1d4a2d846a58f450fb230c422b8c9b19f243746eb9051146e34f468c8d2b1a0e2b5473b8e4f1976)))) (q (q (q (ReplayFast.packedGroup 6 0x3fba801cd991a2a400a750cf8b15fa2e2c45a8ac3170230b484f8fd715e930b67c58afd171622d46168c2f16da1b0c7504b4795023dbc77c4fa994ea0bd2715cd2119f217046eb8d8f1a0e383c69590c31f5b25645e84afd95fa3fbc7c58d831f5a38ac7d48b471a5637ec8288fdd168e34ac6c785c11d6629c47d68f8b1b06115c5e78d1505ea26ac74b4fdd9d4a3e546208eab1fba28cc8288c231d4a2fb47ca8a0306ce0eb459a8bc3180a1f2473c4b479a423e2c6c18fa9121e38ac7d6845715fa3fbc5a38cf91d66296c52f8f731b963f5c7538eab1b2a3b4c6fd9059146e375c5388fd905ea345468586971fa6292454f90470af639fc2aa90429da734847eb8eab1f523eb47c58d8315fa3fbc5e78cf91a3229ec7698dd719b62ee282ccfd715ea4164766909e9bf72f3c66d8c65177237ec7e54ed39a4234647598e111f523eb47c58d8308ae2bf45a38bcf19f22e5459b8ed31d2a375c17a8d151f993ea668e8fa91a92363c2e08eb314e2350c6988e2b1f5a3e2c6c1845715fa3fbc5e789ab1d2e0bd42c48d9913c6372c64890cb18522bd46608d8f0b82346479b8ecd20a23cb480f8c5d191a410c6d78bec99832ee459b8f191aae2fec1618c149f532bf46038fee9c6715ec7194e9f9536309c0c38e9e9c5738ac7d6cf8b1b062bf47f78eb304da1d8c53885c11f523eb2715cf8b1b06115c57e8bcf1c5626ac74b82f51a2a31ac7f78cc11a622a6c6138e9f030e29d2660cd1d1fde3ea46a48c8d125e263473688c920a2330482a8a609c5734747c58d8308ae2bf47f78bcf1d6635545388e110b82363c6958fa91a9231ac68a82f51d2e1c7c5de8e2b1cd931ae6358fca95fb2d1c5e78eb31f16389457e905b18de2ae46c1845705fe2e846888fc1077e04142b58b99175a170437a853d034a35547088c791b1e343c5638d2b1d2a3a5c59c8b3b19421c7c3c68bbd20220bfc6378c7f188a3bc473886b1075e3872808cd57143e40448158e2b1985416e759905b14e217046c78d2b1ee6355469e8e111b4e2bf47128cb9179e3e2c6c18b8d05ea16244638d0f1e46345469f8cd1164637dc6658d471a2e34746818ffa9a2f2ee459b8d171e3232ac6ab8c39143e3dac41d8bd517fa3a0a5c6cd211d66416c7088ac71f16360c22b8a710b82363c6958f731aaa2bf47128b47179e33e474b8e9519421e345c68bb90ad632247da84f914360da470e8d3f113e378a644cdd719121c2c6ab8a1f202240ac5ea8cc3149217245b54c899a3a34847c58d83179e115c7128b471d2a2e345dc856b1d66416c53885c11b1e2bf46448b991a92001c0d28f5d1e463c9c7e88d210ad607d45d884ad15d6300c7d78c630d7a39ea7e8ce1d0d62300a7b5cc391ed5416e7128bcf1f1626ac82d84b91fa238945e78c889fa3347425c8bcf118e34fc7c58ab91b063f047fe85c11ff5416e74b84571b05369e7c58d831a42369c57e8dd11c4a2d1c5e78cf91d66115c82d8d4114b2363c6958fd11a42416c6c78d2b08ae2d946d38b4719f23acc8328dd721ba29c47a88fc09fa338446bd8d191bae3f447f58d0718c61f2c35e8f291a7a32a43518d471b2a372c82186e512b22fe46108e529e5334447fe86b10dea299c79450659fd641946e54f518b2e32a46ab8dcb18723d4450f8bfb1ad1416e22b8b651b4e2d1c75985c1146e350c5388d191f822a7465485971aae30e47a88a1f20b6302c8228f669b4f2bf47128b47179e3acc7c58c691572360c22b8da71be217046a18a711a323f0469e8ca90d46165c6a38d57192230e47a88a1f1d562e8c6058d69180a2fec5ea8db71b963dd480d8d2b1a623dc40c39031070e330c72e90af16de2fb26f8cd1d1a422f3c7128f8b1b06369c6348d8f1be235225b7c2f51b322dba6f8cda91ff6342435e8b6f1be2286c6278e1321a537c663487cb16de336666c8e589ea338945e78cab15621fc47a88b3718f637c257ecafd157234747128bcf1cd63f046448fa295fb2ae47358d1d191e38945a38bcf1f16360c22b8fc10b823fec63187cb0d7a34446f186b10dea001c7948f5b1e462bf473d4fc19d6629c47e08d189cd7347475984b914e217047358c6d18c63fea735cd1d1d6612e453885c11b1e3e2c6c18e251cd612e44c68b131fb539ae6a48fcb0dee278c5204fdb9d6629c42e08d8f1a562b446c98dcb1bfa3f6a688cb47179e3e2c6c18bb908ae2cdc63d8e951a22395a7e0cc3717fe3e2c6c184571f823e2c6c18e6b08ae2d1c61b8bff166e3a542c488c71dc6345c6b08d3f1bc62dfc4d58e61110e31d27e0cbb90ad6378c37a8d0f13563a5a735cf8b1b0630dc5ff8b8f027242fc5dc8c7b1cd604e437a853d1a1e354c7e08e9716fa3982735cde316fe2dec74b8589118e3f047354c899f16360c6368c891f962e346bb8bb90dea382a848c1d1212132be31b8bd097ff418c12482c517712efe8318bbf17fe3aaa5d4ccf91a4132d665a8f8b07ca34f46a14cb58b82363a568cdc11a7a0f947598ad114b1370652c8d430b81296652f8d8f1a55297e52f8a59208541fe6e0907e9ba337046e84d939a8217048708d3d07ca3acc5384d4194b6363c69550e1a1c23502831d063211a34848318f8b179e2e2c7f788b51d563ce46c990dca0c7418c7558d931a423fbc8318eab1f162f3c5c588b51d6633e479c8dd714e2) (ReplayFast.packedGroup 6 0x28dc6958a591ee62d1c7538abf1c3e22d45508afd1ac62e0484f8b6d185e1b0c67f8fbb1cee3e9471e4e1f9f861a5c5b1890f1a1533767558ff91a5641440778f949ddb2bf44708dfb1f161bdc6bb8d1501fe16b417a8eed1716337470f908d19ba3e2c68a82f51dda2e2c5a08dfb14ae1bdc6fd8af1214613947424a579986295c8068a6314ba3e2c68a82f51dda2e2c37b8a991bf613944e18a4114d23fe47b88b051a562f5451b85c9218642745f680ef18be29e47f74a5794ae2b348519050959b2bf46958acd1ff1387e7558af5157e36cc70f8fef20c642f445a8b81213e33245b688bf19563a4c4f187f3148229a473e4e1f953231b453c4f399fde22d479c50a39f16345417a8eed17162d0452b8fef116a2afc8514cdd9f16345417a8eed171633b400986f719be2d0457e88e11bf62c1c66e86970c0a387c5e38a4114d2295c04a8eeb1fde2c3c85e8d2f9fee34bc6ab82af17dd42f66908fef116a2a847558af5157e3ce45c090dd213e2ef436187111c6d306e54f90471406306c5e84eed95fa2f3c5ad4e8594823a12598ca690dce2cc271dca5f1ee63a9c71d4be194822f826fdcdfb189e31945a48c491f163bb45df8b531f161bdc6bb800b217a3ed477a8b3718f63b1c5f04eed9646360a5f0cbe11e3e3bb2627cf8b123e360a6fdc9e31f1637ec5c58c4f166e2b4c5ca8f8b1b063fbc6188c6516922efc5a98c49116a2afc5dc8a991f9a40d437b8be114d23bac5208f1f1906397c6ab8b81199235b44978d2e9cbf348445a8d43211a170457a8d07213e30744c585f11cbd37ee7c58d831fbe37ea5dccfef157e22d46278ad31d6629c42e08d8f1a563fe457a8b81213d313e6278bb91f16360c6328b49177e2d4c624890f1e5a13e40c9800b0dce3d4c78f8bc913c63baa627cd2117723e2c6c18fef18ca2efc7598c4f121e3cb427c819319b61b9c50d83691fbe2ddc54c8e431c262e2c70e8bcb14e217046838c1d146a325c57e85510ee612b40fa8b051e8e3cdc6548dda95fb3acc7c58afd17163db45388e110b822b0c6c78d2b20e634747c88a331d663db453885c11b1e35246328c491f162efc5a18d83121e247c7c290352172336c37b80071dea2ed47258ec7125e1c2c6235073a0e63fba7b6cf91177e2d0c7c58f6d1fde30dc6348cd11892400c81a80071b062ed47e68cdb0cea165c37b8ef51c963b1c6234cd19a3a278c6688eab1b6628cc6a48d8f1f223db47f78c37177e3e2c57e8b8b15722d8c66c8cd11eda3fbc61b8f91177e31ec6218fb5143634fc84d4cd999b2310c6648ad3166e12e453686f50a7a062c4978f4f1eaa354c67d8f19187e31d43a78e6699b331a47da856b19b133465198d311fad3db668e8a331eda3e445df8b4316a63e2c57e8b8b18ca2a646688d2b1b1e170468c8ac3185a2bd45588ab71b0a37846bb8ced00163e3479685091d7a2cdc75a8b2703163df26f0cc65168635347b78f8707321a5c7c68cc31bc2002a668ca991f2231947c58cd11f2231947c58afd171622d45df8b4316a635dc676800b1d423e347968d1902d6142475e85c115a62cdc75a8b27160a427c55f8b8099a33f2c6c14f6d9a9234c46c785c11d4234627c8cf8b15fa2e2c55f8d2119f23acc7c88f6d146e33447f78f8b1b063acc7b685c114e228dc5198afd171630dc7178bd915ea12e47eb8d3118da2e9c5914e2f9d663db42e08a71186e3e2c6c18d4317fe2bf45c58e2f177a367c29688b31f2a1f2c35e8c631e423aec7ad81a51cb23c8c63d8d031d793e467088d190b82375c6c78d2b1f2234746908cd11fde28cc6c78d4918da2a647c58afd17162f648298d0714f23a927c8caf513c63fe2657c52d11663c8253cc4b9174d33467c58afd171622d48514f6d9a4234745ff8a331f162bf45c58cf91d66363c6958d491eda41cc6c18fef123e31b45918d770dea2ed425c8a711bae2f6457a8ccb19a138ee7e18171149238ec53c8cae9edb363c7c58afd17163acc7178f6d1a8629c46cf8bbc9edb363c6958f6d1a4233e46eb90531a0e363c6168fef1f22348468e8c2d1fde3e2c7ea8db31466352462f8cf91bae2bf45c58e2f17fe30ac65983df199e427c6648d79123e1f2c84886b121723b1445f8d64985734746908cf91bae30ac5198d491a563e2c57e8b8b15423acc71f8e3719623f745d38af3157a431465484b905fe0e5c6aa8f6b1aad3db67eb8af49b3f34745198d4915322d046958bff1f16360c48788b30a5a41cc7f78c6d149e367c37b8d7717721bd459b8c7b1eda2ed45ae86750b2e2cac6235073985a3f5c57a4f919a3a34845198d8f1a9231b416e81031a563e2c57e8b8b15423e448298e371842341c6588dcb1d4a0bfc5d34c2d9f162bf45c588b5170230b484f4a57953231b425c8a56946734847c58afd171633e475984a1146629c48398d1d1a463fbc7598a331aaa38447c58afd171612848048d571b06323c53885c11ef6318c5ff8e51143634fc78b5073a0e6375a519cf8b1b0628cc6098d231fde30dc57e8b8b09422a8425c8a75030e3eaa5dacf8b1b06378c72b856b18f62ee253ac9e314ea01745da80071e922e647e38ec094673e2c57e8b8b09423b0a691cf8b15fa348c5c550b997fe366468a8b411fba319485c4fdd9a4217047528d071f162bf45c58cf91bae414c0778d831646)) (q (ReplayFast.packedGroup 6 0x29c42e08d8f1aa63fbc7ef8c071a913e2e6a98fef1fbe3e2c6b18b8b13c6418c7fc8d051a61418e83189e31aa63fbc7c58d63171622d47ef8af51b062a5c57e8aa71a62297c7b9905d1d4e02ec7e1505d93c637448318d531fde3e2c6b18b8b116a2bd46c18a9714be062c7e14afd9a3a2bf47c58d631716354c7f79063116a360c5618fdf20ba38f450a8a34954f3e2c6b18b8b20c62b0c6a98fef116a2bf45538acf1c79418e4f18d531fde3e2c6b18b8b116a3f7c55090631ff234c46139098a0c734747c58d6317162a844f18d531fde22d48318fdf1d562bd479c8d831b46296c52f8f7318623a9c5358a411b2a1b9c7048d4920a2394451a8abf17da2e0471e8c1d15da427c7d28b6c986334747c58d631716368c52f8a5b15ea360c6a98eab1e7236cc55089e31fde22d47ef8dd11b2a38246a4905118622bf47c58d6317162bd44708da31b063aac6d98aa113c6354c7f788b51fbe2d0c3f68ab5178217046a18c01146a2afc5c08e371c7a427c66482dd0e222db427c8f79177a32ac52388bf1f4a376c6338cf49bb7376c6148ef8986330046188a35157e3f0c5c08e371c7a09fc84f8cc905ba3be45b68f79185229dc7d28e769c13309c0c38e089b472bd46c18aa11aa63fbc45a8fdf1a62309c7048269157e38da6c1cd531fde1b0c2f8909e9ac72bf46b18f8b1b062bf46d185891cc62a544f18a40952b3e2c6c18afd1b46343c7ef8a951a62329c82a8fdf152a34c46208c3f1a3a3f7c54a8d491b1e17046a18afd171e04e47588be91f16360c6d185891dca33ac4638d61160e39841578d571aa63fbc61482c317f6323472a4c3f8c0a3be2620cd1d15ea3f7c54a8d491a623104828892f1a3a3f7c54a8d491f16360c57e8da305ea354c69888c71ac23c946c785c11a862fa475881391fde3be461f8e67055e3f52731cf8b1b062bf46d1858913c629a2730ce631cc13f567ea82c31aad2a566a98fef05c6309c7614c419ee63a9c52f8d531fde3fe47e18eab18822a525f4cd1d19523ac457e81391aa63fbc7ef87f307aa3f5457a8be91aae350c2e08d8f180e35227eacf8b1faa304c60a8f8b1faa36cc6a98fef1862360c57e8b8f20c60b8c74f8beb199226747d49074982b34746a98fef1fbe35246988d8f0b82350c6ab8c1514f6414260acf8b1faa304c3f6877320422fec60a4c139a3a2bf45c78d5320c63fbc7ef8c13184630746138c291a9234c477c905117da2d3c6be90331a1e178c3b98ca69cc722cc7314d539a3a3e2c6a98d1d183e3f7c67c8d4920a22efc80c8c691d66363c2e08a71186e2ed437a8d0f15fa2d3c7894d539716307c7ef8cf91a9241446348bbf20323acc6c785c114e230dc5da818b0dea354c7a78f5d15fa360c6a18d310ee624bc64687ed15d6413461f8d3511662ef404b8a6f14e933e66908d1d2032307c7ef8cf91d663e2c51b8eb31a8231a45df901915fa3e2c61b8bb50dea360c61d8fd71a562a6c6d4818717da3eac3e584a11b253f5e4f18fd7146230944978ef89a8329c42e08d2120322bf47c58d4114b2363c6958f731fae3a9c7558d95146230646838b630f96403c5c58aa70942061c7d54a379bae414451b8a711a56350452c8c371ee63f5c7538eab1b2a429c6318bb50dea343c7fd8b63186e406457e900f16f63f627fdcb8b20ba12840c38faa98c734747ef8c631ff528c67558c6920322bf47c58a3116c62e2c5c78b4f1c4a202482790bf1885364e8078b8aa03334747ef8eb319520bfc41384b92032364c5688d5514e234f42e08d471b1e34ac6a48f731d4e372c6ca8c2517f61b9473c5033971e2d3c4049032983f34747ef8eb3183e12e46c98ad114e217046c78d2b1a923dcc75390d11b29307e7c58c1f1716389457e8b8f179e360c8078add16f6343c83a50198e1612e480c4c1f983e3f7c2508d3117fe2f647eb8af497ff34745ff8eb31fbe307c2508d491b1e170453884b9157e3e2c6c18d431a6232c464a905d1f2a1f2c35e8ffd034a32bc5de87111c7e025c4f18e6d1df232fe7078fad2139307e7ef8c1f1a6232fc7eb8af4997f3f7c65f83df213e2b4c5594cbf9a3a32547ef905d17b22afc71b4e2b88f638aa6a8c1771aa1307e68e8c951fbe417460f8e09197e09a484c8d51206d3f7e4f18d211f163f7c5c58eb3153229c42e08d8f1a5637ec67c8dd71ff23aac7b78c4f1e713dbe6908eb3153229c42e08dfb19f2375c7c58fdf1716363c6958ff915ea2f648298d0718be3aac57e8f6f0dee0de46bb8d1514d236d478d8f3904ca429c5d38fb305fe209c75f8faf0d623e4a7b7cd211d662a6453885c11bf633e46eb8f8b1fbe2e2c6c78d2b1ff22bd45ec90531d4a341a715c40717a13f7e6908eb3153229c42e08d8f1a5637ec67c8dd715fa2f3c7ef8b4d21920bd468a8ea51a0e430c4f190cb1afe38ac8478e6d1df13bb62aa8bd095332a6457e8f8b16823bb47b78a811a963fbc8318cdd17162e3c86482f50b12432c6bf8cdf1b06243c7958eeb161e34bc6908b4115fa3e2c7768d4b19ba2e2c54c8d83121e342c34b8f6f20c6432417a8d7f21963a946fd8eab199634ac5a3904d19fe2f447078555146e36bc6834ccba0a231047ca4d4b95323e2c5918d8299bb2d0454c8eed1ede3a946fd8fef19ba2a647768ea51bf63fbc6a58b411ede332c79c8af520a2) (ReplayFast.packedGroup 6 0x350c5d48dd7153a37046908c7d1d4a1bdc68a8a6905ea423c5ad8d5b157e29746638bd114e642125c2cc7d1d4a35545c28b830dee345453482f5211e3a546ca8d6b1ab52fd66e88d430b82292469b8bf49c0b37446a18ba91bae34ac6e08d211bb2355475286f71a2a29a417a908f1c0a36447198a49158605c45b54e339ab618540328e96a053292454e902917a2101c7198d949bb337046ec8d949ad70d145374b239af632d46a78b230dee35dc6b58fb31f1531f65a08d7b18da312475286f706f235dc6da86f518fa3bcc3e58d031e1131f65348c7d17222ebc5f08c731de9305e1a28dc09a43350c5d48dd70b8237046838d21182e2f4252ec83d14b93c267848ef494bb07446d54fab9f563fdc52e8ca313c6424a7d5cfab1fe63eac5cb8bb71baa278c6a78b43196212846ad8d430b8228ec2c58ddf18052d0e7d58b97176e353c5a189e31a8617046ea8c8f15362fc46128d1d1a123be47288c5d0b161af4672800b0dce286c83c8f531c2640047758b0317922bfc22b852d1726356c6c8906f1af52bfe3738eeb16022bfc1b48c5d16862d4c5b38eef1b9a31348554ddf9ca2377c00586e71a1e294a7d5c69f1baa278c7d5827f1477374477c8dfd1b293eae4f18dd51f5628ec6ea8dd11a8617044f18c6916862cc46968cc31f563ddc55d8abd1f1a2a946548da89f1b31a45a18b31192a35ec87286751b5128ee32d8d54954b350c2e08aa51492363c695906b1b2a28ec7c68d011bc93e367768e7e9b53350c2e08b431b523eac2508ab91962300c7c68e510d7a22440058d0f1eb22e0c7978b9c9f573eac612827f1df130966128ec29f5737446a185c118d22d0c5988d2d19862a947d581871b293e365a18c691a12341c7c6800b0dce286c7a98e131a7e40046f18eeb1602366a739cd3d1ce5328e69e8ca3205537066e08fc29a43348469e905e9fdf34846c68fef03a2385a68ecf7b1a393cfe69e8f3e9807300c6904ead9a7a3ab286ecd3d21ba3482872ceb321c9423669e908c9c2b3acc70a50e1a1c237045d94d7b9a7a35ea6fccdc11bf1350e69e8d429fef34f47fb4d919d6636426aacd3d1aa936568708dc11b29341e6838d209a1334246904d499a7a34746a185c11b1e35226eacd1d1a7a350c2e08dd51f9637544f1869f1a7a31a45a18d430b822cc45e0818b1a7a2ae46588b4318d237446a185c1166234b46618ba31e1a3c9469e8eb31b8243845a18c69206a350c2e08b3116a624bc72b8ef91c2a2fec6ca90a11b1e34aa792cf2516d22c8c66d86f71aee3ecc77a4f259ae63c927e5cd8f1a923fcc69e8c6513c6350c2e08d8f1a562e5c5db8cb116862cc46a78fcb19b61bdc1bc8d771a2a339c00582f51f1a294c6ad810b1aaa062c69e8eb3191a3b946a185c11a5a330c5c38c95125e34f46a185c11a5a330c5568ef91c7640825c3cd7b170e1ebc2408e051b2227a44598e8e9e4b356c7978d96a14334f46908d430b82341c5ee86371dd93c3669e8d430b8232544978bd51b1e34ac7864d739ae60bd468a8f25214137566ea869f1fe5375668e8d3d1686278c6a185c11baa34f45a18d430b8231a45988bc118fe225c6aa8c8d031634f46e090e11ba2350c2e08d2d1986404c69e8dc121c237446a185c11a5a330c801819b04c636547168a3d1c71404e6bd8dd91b2931fe7598d3d1b8243846908ab9189237446a185c1168631a45988b53206a31fc69e8b4318d240d45a990131d662ae45a18c69166232545a9892f1cae38548048bd518d22d0c677869709022c847c350139aaa404c5838c4b1f6a33b47c650139a7a3acc6e090e1189237446a185c118d22cc46968b531986404c80490170336098c70a8c0d181e36546228a3f1df1404e69e8eb31b8243846e88d430b8231a45988d2d1986312464a8b5317aa2a7c6228e1510c6404c6ca8a930af6323473f4c7f9af6402470a8c7f188a395c77c8d55202e36546078f331f1a32347454dd5976e37546c78d2b1a9231945988d2d172e35346c58d5b157e353c0bd8b7716ea35547968d9917363acc55f8dd5155a0d145f28adf199213e476288bf0e2236425cdc18b19853cb67968cc903162e6a7f9cff315a6105483c4d4d9a7a2e5c4f18b4318ca2cc46a185c11b1e34ac6ea8bb71a9e336c7e58cc90dee345417a8a531ab62afc0c58b9b9a7a350c2e08d2d192a330c5568adf02e235ec4979020972f2e5c5cd9078a00732544978bd49e6731240058f330dcd3a2e5ee8d08947f38e451f8c8d1d15395e6248c7f0b2e395c37a853d1e6735dc5f08b231e652e8e69e8dc121c22d0c6348d7b1ba2350c2e08b311a5a330c5d18b4318d240d46248b532006001c6a68c4900161b9c6bb8a4d14722c8c5408f591bc631f42cb8b091de135367da8f8d0732353437b8f7f204e316425c8e56974735546ec8d949df334f46a185c117463be2676cc49073214246768a4e9897312400586e7189635dc51c8b231eb133b637b8ced14723bbc5c98ec098972e446254c4598fe311483d8ef10a792f5669e8d430b8240845d1cd8f1a553cbe6d98b9b1e5e3322654ceb3195219d42cb8ba317a93e2e2b58ef498f731fc83d4de39cae378c63d8c7d1dea15ac7ac4ba397463852799cb831eb1408669e8eb31a8617046968f332041370669e8dc0a1c3438469ecd3d1d670f9468e8eb31f16))) (q (q (ReplayFast.packedGroup 5 0x2ae465d85c1153a414c62f8d431752375c6368b0719762a746a185c11b1e34ac7158cc71f2e2f4448a8a471cfd2c1e5838cc298bf363c6958d0718be2c1c6618e2b198e3e647cb8bd1020603dc52390851fda2b6c5994b079af62c1c65d9053153a2d046248d430b82363c6838d2b04ca32fc77c8bd30dee0de46da8d29191a3e5c64990011dd62c045e48d9b17563bd46398ba51d952ae64f18ab919922ae46a18fab13c62ea46eb8d49172e3cbc5db8c7d123e074c86086f7191a34b46cb4c7d9a86170463e8d07191a430a5cbcab91a863eac4f18ba91bae35242e08b971a862ea46eb8d4919ae34ac65a8e4d1645335e6a48cd71962247c0e98d4f1ab632346a84cd79af635245a58d430b82335c6a185c11a923a946368d7b169633bc34b855909023e1c63b8379191a2c2c5868db521862f9c6834ea59aaa35ec5838b4b190e3a946908ef9148635dc37a8c7b1c063852752cd4918da31246a185c12186341c63e8ea517122e0c52e86f71dde331c84e8a6918ae3f145e84cd79ab6335c17a8d1514862f6c77c8d2121852f6e75290bb17b52e5e6c78b971a5630346c58d5b191a2b02606cd430b82363c6958d7b16963eac5d48dd7181a430c5608d071ab63a9467b8cd6a1133eb48448bdd03b22fe27d6c88d1f592fe65fc8bd0999333246958d430b82363a664cd431f562ea46eb8aaf199234843028ef89993332454e8e0f21122f440818a4b218933263028ef89a5b36cc54e8d430b82430c6968d07199209946668bd303a2427477c4c0d9a42181477c4ac1953a34b47f681d115823e646638c0d17a229cc76d4d5194ba2a746968f971aa236aa690ce0f1f592ae66a18fab13c62ea46eb8d490b82330c55c8bb71b1e2e5c6958d211b16356c7158ad29a43350c2e08ab91b1e2edc7d589e31a9238146e88d430b82363c6958bb71f562ea46eb8cc31af62d046908ea50dee345453482f5211e2b4c8648d5a95a72aa46968fed15a607446c68cc7148e2f426c6cd8d1fde2b047cc8f9702062cca696c0f7107a3e5a55cc9e315723522661cdd11a8617046618d2d21522a3a55ccdd11a863eac2e08ab9170a225c6aa8dd91b1e34aa5c2cdd11a862ea46eb85c1170a3cbc6c78d2b1b8234846ec90291aaa32840b880fb1b2243646cb85050f9612e47fe8caf03492e166a185c11b1e381255ccdd11a863eac5d48dd7153a170455c8b851962225c48f81d31aaa2afc7978d8f1d72365c69590cb1b82423c1a28a6f1b292afe6a78d5b196a2afc52e8d2b182e38f25c2cdd11a8617045c28f2f1b1e31f46958d20970b2d046e88d431752375c5918d2b1b8234845c28d7b1ba2) (ReplayFast.packedGroup 4 0x41c417a8d151a161a5c6438d54953b2a7486e4dd19a922ae486e8dd11f5a2d2465d802102f23b646d58d4f1b16278c6618c9508ae2aa45a68d430b8220245c7907118d63be46ca8d8f1a0e34ac8444c95a1ba2ae46a48fad169232ec76c8179004236ac6c589e3192a350c2e08d7b1b1e38127d6d0dd15722d240778ed91ab52d265a490dc990f350c2e08d8f1a0e34ac6438ab91ba23eb42098d9506ce37fa76cc02102f23b62643cef9190e39b254eca9d1572308c6468f9897e72fcc5e88e2b148e425a5c7c809171e1bdc68a82f518b6432474d8b751de52d2654e8ab9184632347cc50dd9a9243745a4906915722b1c5b84b49876a2d22563ccbb158e22d451a8aa1170238f442c9087198941a60c58dd11a8617044f18cc31b1e34ac55c90691aaa39446838b311b2a2a7c60d4b31925e3be25a4c18b18ca2d244f18b311fee35ec4978bd49db33b646d94c1b9836411c7764e519ca2099458f800a998b13b420a8cc4957337446a18ab91f562ea46eb90d11b292ae67d58ab913c6414c6a18ba91bae32ec65f5053a0a637446a18fab13c62ea46eb8ab919762abc6618bf51a8617046c78d2b155238ac7cc8c091f2e331c8148bd1210a006c76b4cbf9a8617046c78d2b197e181477c4ed782063b5a829cd431f56278c5d48dd71a92)) (q (ReplayFast.packedGroup 3 0x155473f4d9593c635246ca8dfd1df12c4655c89e3151a19c45888ab9211a35ec4f18a8d1a9202ec8724d4993c635245468ab918ca290437b8b411e923f3461e8b789e932c4c58a8ab91682319452086f71e9235fc70d8fe518e233cc7c48c3d957229044c280bb0ce230f2546cab91d5a2a32638cb13157231c46328c4904ca3ec45928b271d6e3ad45c18b731d713f9655c8a410dee26142f78cf31fca02ec3388c3c96232c4455c4a6b94d62ae2589cb13157131c66388ab8962b2c5455ccab921ba309c1718ec2a1bb2ae486e8a9d1db200840bc8dab1a9e03bc6ad8d491b1637443c68cbb13c62d2c48784571d2e) (ReplayFast.packedGroup 2 0x162a278c5468ab91df2383c5358f0695730bdc55c4b1593c62c545358a8d1a8617045e88a2d1ce62c4c6c78b1d1a5630845f94bd1931a2ae2783cd431e0e2f42589cb131e7e37e42e08f771d4d2a3655c89e3151a19c455c89e3151a02ec6a48a9b1622365483f8efb1bfa41ac870875b1492))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000200000000040080060000000000040460000000040400800400000110 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000200000000040080060000000000040460000000040400800400000110 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [4,8,34,47,58,66,101,102,106,114,161,162,175,186,225,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b50,b51,b53,b57,b80,b81,b87,b93,b112,b121]) rfl
