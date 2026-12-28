import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4588003)) (leaf 123705863938193)) (.fork (leaf 56548065) (leaf 681))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1208304440598833875863278780520)) (leaf 250)) (.fork (leaf 437334549187) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 105014032031887)) (leaf 136904298930377)) (.fork (leaf 4555179) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 4571523) (leaf 85218258296859)) (leaf 4391281)) (.fork (leaf 4424149) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53286355050)) (leaf 4555247)) (.fork (leaf 70927023349823) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 4325757) (leaf 125909316690019)) (leaf 31339772813337)) (.fork (leaf 935920755438411884356153589818) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 112706183602251)) (leaf 461765157637)) (.fork (leaf 4211071) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 109411004637315) (leaf 1109271653573446052925511303232)) (.fork (leaf 24740152582149) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 56154801)) (leaf 48934106603603)) (.fork (leaf 47834058006599) (leaf 4440451))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 4440525)) (leaf 70926889394241)) (.fork (leaf 655) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 140204578889967)) (leaf 4522491)) (.fork (leaf 57105189) (leaf 58384765))) (.fork (.fork (.fork (leaf 122) (leaf 4276581)) (leaf 70927023808625)) (.fork (leaf 69826572574767) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 447939044063)) (leaf 4587989)) (.fork (leaf 4530727) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 54352341) (leaf 57432909)) (leaf 792339655980340863884071403552)) (.fork (leaf 138003407855771) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 117110136348821)) (leaf 53942691)) (.fork (leaf 4374813) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 53017886822) (leaf 139103053717709)) (.fork (leaf 139100905971885) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 911196409186092210183895384112)) (leaf 52229017165851)) (.fork (leaf 123709085573265) (leaf 43085619283))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4268551)) (leaf 4571537)) (.fork (leaf 11545476112387) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 673482905652448238364382052364)) (leaf 4260161)) (.fork (leaf 1079557465668652625655670014100) (leaf 4243813))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 473711993635)) (leaf 56351433)) (.fork (leaf 121509793341517) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 67626072694811)) (leaf 69823350956063)) (.fork (leaf 647) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 34637770743847)) (leaf 4227357)) (.fork (leaf 4243835) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1247920940039705221737177874552)) (leaf 58383297)) (.fork (leaf 31339638497305) (leaf 55417431))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4571563)) (.fork (leaf 122606352326811) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4489645)) (leaf 98416693764227)) (.fork (leaf 53330676293661) (leaf 4506023))) (.fork (.fork (.fork (leaf 4563499) (leaf 4506057)) (leaf 74225826193411)) (.fork (leaf 4210975) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 139104664461493)) (leaf 53330676293649)) (.fork (leaf 45636067449) (leaf 4276531))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4473257)) (leaf 136905641074869)) (.fork (leaf 54532587) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 114912724066501)) (leaf 140202833862815)) (.fork (leaf 990414902064898750246514917392) (leaf 55990941))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4407695)) (leaf 4268551)) (.fork (leaf 85214231748619) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 112707257475149)) (leaf 30238650343447)) (.fork (leaf 123709085556881) (leaf 125906229502117))) (.fork (.fork (leaf 57465681) (leaf 141304358969537)) (.fork (leaf 4325759) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 40266702889)) (leaf 68725718556749)) (.fork (leaf 792339658304644129070137147440) (leaf 4235779))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69823216607263)) (leaf 95115071070253)) (.fork (leaf 138004481728715) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4292891)) (leaf 120407194820635)) (.fork (leaf 70926889607261) (leaf 1223161534459014884901141201006))) (.fork (.fork (.fork (leaf 4538779) (leaf 657)) (leaf 119311441764553)) (.fork (leaf 4391263) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 66524279136309)) (leaf 70926620958785)) (.fork (leaf 58203051) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 55450203) (leaf 836910939368709853920291733522)) (leaf 106114751766697)) (.fork (leaf 130) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 46734412161093)) (leaf 114912858317001)) (.fork (leaf 53823291506) (leaf 58384657))) (.fork (.fork (leaf 57056031) (leaf 55024167)) (.fork (leaf 434515632827) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 140204444672215)) (leaf 4489643)) (.fork (leaf 866625127531762202371785605150) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4243787) (leaf 53332555702301)) (leaf 671)) (.fork (leaf 473577759523) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 457335431929)) (leaf 454248047345)) (.fork (leaf 4407767) (leaf 4391245))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4456849)) (leaf 55827081)) (.fork (leaf 1104319288879598739917588643902) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 72019286745091)) (leaf 4407783)) (.fork (leaf 99515801968661) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 476933612333) (leaf 56515293)) (leaf 58384669)) (.fork (leaf 121506572230797) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 121510330736797)) (leaf 4596271)) (.fork (leaf 29138736029701) (leaf 113810124955783))) (.fork (.fork (leaf 31339772813353) (leaf 88521357615255)) (.fork (leaf 53331750395977) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 66526963769429)) (leaf 46732801122309)) (.fork (leaf 1252872095844639916863203786938) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 643)) (leaf 123709890928845)) (.fork (leaf 85214097530891) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 445120127705)) (leaf 114912724066449)) (.fork (leaf 53008689) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4374827) (leaf 112705378295877)) (leaf 62128917192781)) (.fork (leaf 1267728283084202655529647472768) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 87421577420827)) (leaf 136905775440087)) (.fork (leaf 136905641205941) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 437468783299)) (leaf 463241732871)) (.fork (leaf 4506001) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4342101)) (leaf 55958169)) (.fork (leaf 57613155) (leaf 53188935))) (.fork (.fork (leaf 4424097) (leaf 452771472107)) (.fork (leaf 35737416605737) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 69827243663455)) (leaf 139103322218701)) (.fork (leaf 62125695672361) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4571583)) (leaf 118211393167559)) (.fork (leaf 4227429) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 141303956119769)) (leaf 141304224555201)) (.fork (leaf 136905775308983) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 55220799) (leaf 38655893521)) (.fork (leaf 103915460059181) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 625)) (leaf 40134925950983)) (.fork (leaf 1247920940039705221736103870584) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 53926305) (leaf 7129)) (leaf 110510650499207)) (.fork (leaf 141302345244833) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 62125695688749)) (leaf 55056939)) (.fork (leaf 70927023825015) (leaf 54628696190))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 62129722466349)) (.fork (leaf 645) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 55237185)) (leaf 40134925950981)) (.fork (leaf 876496006111077417330701516834) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4506029) (leaf 4366867)) (leaf 841863303177095435342177665044)) (.fork (leaf 68727597867061) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 62126769446957)) (leaf 136904835801289)) (.fork (leaf 140204578660475) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4440523) (leaf 136904835899561)) (leaf 141304224751809)) (.fork (leaf 52883652708) (leaf 13745036271621))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 55630449)) (leaf 57088803)) (.fork (leaf 4489679) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 51809779796) (leaf 737863646672391243276268879882)) (leaf 470758843163)) (.fork (leaf 4424105) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 56875785)) (leaf 1188499817268446144018875940960)) (.fork (leaf 127007083520135) (leaf 4505999))) (.fork (.fork (leaf 4407791) (leaf 48185458718)) (.fork (leaf 615) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 443375084243)) (leaf 58384717)) (.fork (leaf 42334217707533) (leaf 4391243))) (.fork (.fork (.fork (leaf 4292893) (leaf 57629541)) (leaf 56138415)) (.fork (leaf 53959077) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 15971647750865510403)) (leaf 4358525)) (.fork (leaf 141304358969569) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 55531042086981)) (leaf 15976151900248694787)) (.fork (leaf 56531679) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 123709085556937)) (leaf 127008023060679)) (.fork (leaf 4440475) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1129071441495734758279226654792)) (leaf 54680061)) (.fork (leaf 4342047) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4440501)) (leaf 1030033819615609697566438064160)) (.fork (leaf 120406926319643) (leaf 56335047))) (.fork (.fork (leaf 55614063) (leaf 18143888220177)) (.fork (leaf 54303183) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4440477)) (leaf 1015176725534081272640691126410)) (.fork (leaf 58384665) (leaf 53746059))) (.fork (.fork (.fork (leaf 42817151055) (leaf 61027123585063)) (leaf 103915996749877)) (.fork (leaf 140204578824383) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4260159)) (leaf 448073278175)) (.fork (leaf 65424633258023) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 138003542139035)) (leaf 54335955)) (.fork (leaf 4342093) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4243741)) (leaf 443509318355)) (.fork (leaf 55528894341157) (leaf 4227345))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 70927023824991)) (leaf 139104127393965)) (.fork (leaf 55530505150469) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 58384737)) (leaf 70927023743073)) (.fork (leaf 128106594902153) (leaf 69825364353055))) (.fork (.fork (leaf 35738356211743) (leaf 742796666782183246296282071052)) (.fork (leaf 66526426767385) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 61027123585067)) (leaf 134702322458677)) (.fork (leaf 469013799703) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4260137) (leaf 464584073995)) (leaf 34637770743823)) (.fork (leaf 56908557) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 577)) (leaf 122608365592731)) (.fork (leaf 443643552467) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4506083) (leaf 40134926016521)) (.fork (leaf 1044890913106887354177939357734) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 454113813233)) (leaf 4530727)) (.fork (leaf 137997233119323) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 43756789853) (leaf 123709085573321)) (leaf 24740957888517)) (.fork (leaf 665) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 12644987756547)) (leaf 42336097181701)) (.fork (leaf 4588027) (leaf 4260121))) (.fork (.fork (leaf 67626206978075) (leaf 4456919)) (.fork (leaf 54494462076) (leaf 4407723))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 52642485)) (leaf 99509627953173)) (.fork (leaf 54663675) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 443777786579)) (leaf 4596271)) (.fork (leaf 931005867408065628105368862776) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53332287299657)) (leaf 4407743)) (.fork (leaf 50601672770) (leaf 466194883345))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 53975463)) (leaf 4243739)) (.fork (leaf 35737953558581) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 22541666164743)) (leaf 4260193)) (.fork (leaf 4276505) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 42145980485) (leaf 130304812884013)) (leaf 1267728283084220674327277207680)) (.fork (leaf 140204713140347) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 55040553)) (leaf 62128917192777)) (.fork (leaf 25840603750407) (leaf 4227453))) (.fork (.fork (leaf 70926889525313) (leaf 1247920940039705221737177612408)) (.fork (leaf 114912724033613) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 57990033)) (leaf 70926889607285)) (.fork (leaf 92918464454791) (leaf 47245819920))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4465183)) (leaf 140204444672231)) (.fork (leaf 101716972740661) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 85221748859011)) (leaf 110512261111943)) (.fork (leaf 56187573) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 4571585) (leaf 841863304062557166928214392852)) (leaf 85221614641283)) (.fork (leaf 792339658304644129070137081888) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4358445)) (leaf 639)) (.fork (leaf 48051224604) (leaf 4227433))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1105924)) (leaf 4407803)) (.fork (leaf 4432411) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 35736342732825)) (leaf 4571547)) (.fork (leaf 129207986053219) (leaf 4456911))) (.fork (.fork (leaf 53565813) (leaf 8246941245443)) (.fork (leaf 99517413531813) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 70926621089889)) (leaf 54876693)) (.fork (leaf 4243837) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 140202699514015)) (leaf 911196409186092209084383756336)) (.fork (leaf 16079734143533146123) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 58219437)) (leaf 58384685)) (.fork (leaf 911196409186092210184164016208) (leaf 4522489))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 47832447000599)) (leaf 141304358985919)) (.fork (leaf 80823433846787) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 46574649350)) (leaf 4555181)) (.fork (leaf 40133852274697) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 66528305913909)) (leaf 125909315919971)) (.fork (leaf 593) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 68727732084829)) (leaf 653)) (.fork (leaf 4522497) (leaf 4334095))) (.fork (.fork (leaf 69827243728991) (leaf 69825498701855)) (.fork (leaf 68726792233005) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 127007486189767)) (leaf 35736342749201)) (.fork (leaf 4473321) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4374829) (leaf 47380054034)) (leaf 455590388467)) (.fork (leaf 123709085196433) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 34636696870927)) (leaf 4342043)) (.fork (leaf 4235779) (leaf 463107498759))) (.fork (.fork (leaf 40132468775) (leaf 4538755)) (.fork (leaf 940910596906454227163330347068) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53328528744465)) (leaf 53332555767885)) (.fork (leaf 58384725) (leaf 442032743119))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1262776220732490710621275799678)) (leaf 35736342700049)) (.fork (leaf 1059748007188411278803332268172) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 86322064891931)) (leaf 4456953)) (.fork (leaf 52212482138) (leaf 43354087511))) (.fork (.fork (leaf 130307497500845) (leaf 460288582399)) (.fork (leaf 29140078370853) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 85222151577731)) (leaf 57645927)) (.fork (leaf 4374801) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4522401) (leaf 106115557138605)) (leaf 1054795642494563965795006758954)) (.fork (leaf 121509793800269) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 469148033815)) (leaf 955748349207967563039883952259)) (.fork (leaf 4276565) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4260201)) (leaf 57269049)) (.fork (leaf 69827243729007) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 127008828350631)) (leaf 4522397)) (.fork (leaf 444985893593) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 54843921)) (leaf 53582199)) (.fork (leaf 4497955) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4522395)) (leaf 4358463)) (.fork (leaf 693292364427837485998026178580) (leaf 4456929))) (.fork (.fork (leaf 112706183635021) (leaf 57731139264581)) (.fork (leaf 69825364418591) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 35738356146207)) (leaf 1247920940039705215139034103928)) (.fork (leaf 453979579121) (leaf 4473289))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 69827109511223)) (leaf 85218258313243)) (.fork (leaf 112711552868493) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 70927023808609)) (leaf 1158785629363639204299945443412)) (.fork (leaf 66526426865689) (leaf 437737251523))) (.fork (.fork (.fork (leaf 4571561) (leaf 49259331630)) (leaf 891386950410734484999266435112)) (.fork (leaf 86322065793051) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4227369)) (leaf 69827243532351)) (.fork (leaf 34636696870935) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4587983) (leaf 99517815234611)) (leaf 4522465)) (.fork (leaf 91818818592899) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 23641312026627)) (leaf 134705544077493)) (.fork (leaf 4456905) (leaf 120406925860891))) (.fork (.fork (leaf 135805190037703) (leaf 53002939)) (.fork (leaf 5014110) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 112705378295821)) (leaf 4587977)) (.fork (leaf 4276601) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4555261)) (leaf 452368769771)) (.fork (leaf 53332287348809) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4588001)) (.fork (leaf 53332689936415) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 103916265447477)) (leaf 106115691372703)) (.fork (leaf 68727329169461) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 107212249784323)) (leaf 87420906365063)) (.fork (leaf 53795217) (leaf 56498907))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 1158785629363652716749034913876)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4555201) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 1049843277800703140339202981928)) (leaf 140204578889919)) (.fork (leaf 122609976598687) (leaf 24740957921293))) (.fork (.fork (leaf 44964896879) (leaf 4325717)) (.fork (leaf 39033266823171) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1257824460501553204927940493436)) (leaf 55253571)) (.fork (leaf 4358513) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 54696447) (leaf 120406926254107)) (leaf 4440493)) (.fork (leaf 88521223397517) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 40134926082057)) (leaf 822024830477183337389646970892)) (.fork (leaf 113809185431687) (leaf 136904298930389))) (.fork (.fork (leaf 55531042021381) (leaf 472369652513)) (.fork (leaf 114912858284177) (leaf 2698708711537573147103288501221146424141955106))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4555237)) (leaf 114912455172233)) (.fork (leaf 4292907) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 54499815)) (leaf 55433817)) (.fork (leaf 871577492225609516479488393248) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 88521357615247)) (leaf 1109271653573455062324326301760)) (.fork (leaf 130303739076653) (leaf 476665144109))) (.fork (.fork (leaf 22541129293831) (leaf 26941189365777)) (.fork (leaf 62129453998121) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 139103322218709)) (leaf 569)) (.fork (leaf 4489697) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 113810124972175)) (leaf 4325755)) (.fork (leaf 1188499817268455153417153937504) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 16084304263614980227)) (leaf 45631544647683)) (.fork (leaf 117111747322053) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 33538661785629)) (leaf 4260225)) (.fork (leaf 635) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 140202833862863)) (leaf 56171187)) (.fork (leaf 141304358985951) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 58384705)) (leaf 67626341195803)) (.fork (leaf 4555177) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 990414902064898750246649167888)) (leaf 931005867666333555936184696888)) (.fork (leaf 4473319) (leaf 4243757))) (.fork (.fork (leaf 66526426882073) (leaf 4309291)) (.fork (leaf 35736342732817) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4489633)) (leaf 4440531)) (.fork (leaf 623) (leaf 4276579))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 99509896421429)) (leaf 53331750412365)) (.fork (leaf 583) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 649)) (leaf 629)) (.fork (leaf 68727060930605) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4292987) (leaf 140204577906811)) (leaf 43488321625)) (.fork (leaf 80814775779332) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4440571)) (leaf 43432789811215)) (.fork (leaf 64328477483107) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4260113)) (leaf 72018749874179)) (.fork (leaf 48934106505241) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 53025075)) (leaf 52231030431771)) (.fork (leaf 4325697) (leaf 54319569))) (.fork (.fork (leaf 140202833862871) (leaf 467805692693)) (.fork (leaf 135805189939383) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1163730740281207899548793618518)) (leaf 129208120270947)) (.fork (leaf 4292909) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 53598585) (leaf 66524279119897)) (leaf 18144022437905)) (.fork (leaf 70926621089897) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53331750395921)) (leaf 4407719)) (.fork (leaf 53330676293663) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4424185) (leaf 56924943)) (leaf 476799378221)) (.fork (leaf 123709622493385) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 14844950634499)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 54483429))) (.fork (.fork (.fork (leaf 4325659) (leaf 112713163448397)) (leaf 14844816416771)) (.fork (leaf 101716973494325) (leaf 48933703852041)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 97318389293101)) (leaf 101717107974313)) (.fork (leaf 22541129293829) (leaf 53328528777233))) (.fork (.fork (leaf 4440533) (leaf 14844413698051)) (.fork (leaf 4538839) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 48932092846089)) (leaf 52822711)) (.fork (leaf 4210971) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4489723) (leaf 4309347)) (leaf 135805190037671)) (.fork (leaf 48856629288) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4563499)) (leaf 123709622509769)) (.fork (leaf 58022805) (leaf 139104127590573))) (.fork (.fork (leaf 134702591025205) (leaf 99513654550581)) (.fork (leaf 138004481663099) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53221707)) (leaf 106114751766673)) (.fork (leaf 1049843277800734667185862017064) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53332287348761)) (leaf 435857973953)) (.fork (leaf 473846227747) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 4473303)) (leaf 95111044505643)) (.fork (leaf 48929945346057) (leaf 55810695))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1208304440598833875863278518376)) (.fork (leaf 53778831) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 134702859460661)) (leaf 4407731)) (.fork (leaf 7194383321030331514884) (leaf 4522493))) (.fork (.fork (.fork (leaf 4538837) (leaf 46173003905)) (leaf 139105067163771)) (.fork (leaf 76425118900227) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 136903762043093)) (leaf 4292939)) (.fork (leaf 4522451) (leaf 4587979))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 871577492225609516479219892256)) (leaf 35737416605713)) (.fork (leaf 455456154355) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1084509830141125496230477217846)) (leaf 66526426865737)) (.fork (leaf 44535388905489) (leaf 4243789))) (.fork (.fork (.fork (leaf 4588005) (leaf 137997098901595)) (leaf 40133315338247)) (.fork (leaf 58384761) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1109271653573455062323789299776)) (leaf 445254361817)) (.fork (leaf 66527500738601) (leaf 4260217))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 990414902064898750246649135120)) (.fork (leaf 139103053652125) (leaf 119311441666247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 62127843434573)) (leaf 98)) (.fork (leaf 4571573) (leaf 56711925))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 22541666164741)) (leaf 871577492225609516479488393296)) (.fork (leaf 4211023) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 136904835915945)) (leaf 51944013910)) (.fork (leaf 35737416622125) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4407779)) (leaf 136904835915977)) (.fork (leaf 4309265) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4325753)) (leaf 62129454227497)) (.fork (leaf 464852542219) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 87421711769627)) (leaf 4301323)) (.fork (leaf 70926084153425) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 5021876)) (leaf 99513654485013)) (.fork (leaf 464449839883) (leaf 5014111))) (.fork (.fork (leaf 17043571204103) (leaf 4227441)) (.fork (leaf 4407759) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 57072417)) (leaf 464718308107)) (.fork (leaf 130303739125805) (leaf 4424141))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66528037642313)) (leaf 599)) (.fork (leaf 70927023611969) (leaf 1168690358751333830316596068440)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 985462537371051437238592258062)) (leaf 4276521)) (.fork (leaf 139103322218653) (leaf 4424081))) (.fork (.fork (.fork (leaf 450892194535) (leaf 109410601984131)) (leaf 4506063)) (.fork (leaf 57449295) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4211019)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4587981) (leaf 133))) (.fork (.fork (.fork (leaf 57285435) (leaf 633)) (leaf 87421577486363)) (.fork (leaf 4473315) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 72018481422339)) (leaf 85214231765019)) (.fork (leaf 123709890896077) (leaf 41743278143))) (.fork (.fork (leaf 44535523156041) (leaf 125907840344261)) (.fork (leaf 141304358772929) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4522453)) (leaf 53332690001951)) (.fork (leaf 141304224751841) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 58384681) (leaf 29139004465157)) (leaf 4473301)) (.fork (leaf 4424129) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 99509359386645)) (leaf 469282267927)) (.fork (leaf 1143928535577249675705230868558) (leaf 62129856700463))) (.fork (.fork (leaf 4538769) (leaf 68725718491165)) (.fork (leaf 72019286728707) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 42334217674757)) (leaf 123705863954577)) (.fork (leaf 4243795) (leaf 44025258081))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 931005867666333557036501762104)) (leaf 41877512257)) (.fork (leaf 35738356211759) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 53332287234073)) (leaf 990414901474535384244131266576)) (.fork (leaf 1158785629363652716749034520660) (leaf 66527500509225))) (.fork (.fork (leaf 107211712913411) (leaf 698225385127853240133640929290)) (.fork (leaf 457066963705) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 35736342749209)) (leaf 4497955)) (.fork (leaf 732911281978543932467369525284) (leaf 55777923))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 58039191)) (leaf 4555235)) (.fork (leaf 58399683) (leaf 22541666230281)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 461630923525)) (leaf 46843117578)) (.fork (leaf 14844279480323) (leaf 4456897))) (.fork (.fork (.fork (leaf 48453926946) (leaf 1030033818471898054197563752480)) (leaf 812149115899509319876720771140)) (.fork (leaf 437603017411) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 97318390276241)) (leaf 45501833335)) (.fork (leaf 457201197817) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 435992208065) (leaf 141304224768237)) (leaf 136903762026697)) (.fork (leaf 95111849844781) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4358443)) (leaf 127005875314855)) (.fork (leaf 641) (leaf 4440549))) (.fork (.fork (leaf 136901614280873) (leaf 172)) (.fork (leaf 4309361) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 76424849481731)) (leaf 124808194449539)) (.fork (leaf 53205321) (leaf 4358465))) (.fork (.fork (.fork (leaf 4227393) (leaf 18144022454287)) (leaf 473980461859)) (.fork (leaf 4522457) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 30239724216359)) (leaf 436126442177)) (.fork (leaf 4325729) (leaf 1267728283084220669928156954752))) (.fork (.fork (.fork (leaf 4391269) (leaf 4555257)) (leaf 440690401997)) (.fork (leaf 4424161) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4292989)) (leaf 35737953542169)) (.fork (leaf 127008828317795) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4571543) (leaf 1188490447982663666200514658400)) (leaf 4309293)) (.fork (leaf 70926889525345) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4260209)) (leaf 56892171)) (.fork (leaf 448207512287) (leaf 62127843418185))) (.fork (.fork (leaf 4227361) (leaf 66526963769417)) (.fork (leaf 58186665) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 136904835670185)) (leaf 4210987)) (.fork (leaf 51407077454) (leaf 4555265))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53762445)) (leaf 4424093)) (.fork (leaf 136901614297269) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53332287348821)) (leaf 130304007577645)) (.fork (leaf 4571549) (leaf 4456873))) (.fork (.fork (.fork (leaf 58384741) (leaf 4489665)) (leaf 61027123585039)) (.fork (leaf 1129071441495703231432567619656) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4538849)) (leaf 4440573)) (.fork (leaf 575) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 56367819) (leaf 4292941)) (leaf 46440415236)) (.fork (leaf 4276533) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 125908377215173)) (leaf 111610833232003)) (.fork (leaf 4432411) (leaf 57252663))) (.fork (.fork (leaf 48930482233353) (leaf 5021748)) (.fork (leaf 4424169) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66528037642341)) (leaf 911196408632676376074215096368)) (.fork (leaf 461496689413) (leaf 53401953))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4374849)) (leaf 25839664226311)) (.fork (leaf 55073325) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 70926084202601)) (leaf 138004616012003)) (.fork (leaf 4489725) (leaf 4342033))) (.fork (.fork (leaf 138003407790235) (leaf 52228882915351)) (.fork (leaf 55401045) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 130306155323469)) (leaf 4456961)) (.fork (leaf 44) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 70926889590881)) (leaf 121510062301261)) (.fork (leaf 61026049810471) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 68726792429613)) (leaf 1049843277800734667185996464168)) (.fork (leaf 631) (leaf 440556167885))) (.fork (.fork (leaf 120407060602907) (leaf 4342113)) (.fork (leaf 4506061) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13843e8891f014a150c4ac8b4c97172c14420862709de2e042a2840317162d1c5818b7d05fa105c16483350a5e111412d811f17112e2e15d837b05912e2625b81e09703205c5818b80970f094437e8aed15e2206a5c2c23503c12e0e40b8b81910607825becb4312f2296c52c824902d2198c5a44b7f96d227e44fb89f116fe27dc4f88b7304da2a9c5558b7d0b892dfe49e8aa9155e09b42e2867d01492df65aa867d045e2dee48f8b798a8625625bbcb41101a25b44fd89f900ae0eac42e848f127a1d141c78b7590f60f224e6c9cd041d2dce5b48325014a1bfc33e85430b8a2564558822f16a92dc62c1854508060dec1644b6f916a16e41384b5591d62d544d989b510ba123c036843a96ab2d0440680e50e8a01b442e89b9091d2db65b28b6916da138448f85430fa202945a68959045e01b45aa848f13d62aac1364b558c2a138448f8543014a1f445aa4b6d96d22d943e884e1014a27bc4fa8b6b84da2a9c2e24b658c2a2da60f687a9045e23ac5b38b69136a26e45b24b6996d20a6436c87a9060208bc49e806d14fe123a5b4c0e5087620345a089b310ba29e453d848f127a178c18086d896cf26dc4dd8b6592da2d0442e8b638e8a20325b0c2bb06f6100a5afc3fb064a03f437589730aca030c46680d90ffd2d761fd8ab3155a2d725abc8170b06220c3a78b5696bb263401a85af16b717144f5826c96b30f242474b57870a2bec0f04b558b8a2d345588959091e08bc0364b53846201625a7c8e7169d2d462ef8b4f8dce0f8a5a6cb4d13d627cc1368aa912792d362e28aa7155e09b44f6893c96970fd452b86f896930fd459186f8968f243c5a2c89d168725e41874b418cae157a59fc6690a012cf618a85009677134c2804b399142140259bc59d0a012cd612585009667253c2804b318c661402597c2190a012cb628083bb03412cae280828503412ca6280873103412c9e28087f903412c96280850703412c8e280834d03412c862aa85ce963f07f42e74b1d8d76173a58dc72b0ca2140258cc72b0612140258bc72b0f5e140258ac72b097e1402589c8430e552c4629d872a961f078c3954b0d8c721caa585c7a50e552c2639c872a960f1a543954b058e56064c2134b038e5609bc2134b018e56106c2134aff8e5625042134afd8e560bb42134afb8e561e542134af98a0206fc0664af78a020d840664af58a02006c0664af38a0226540664af18e561cd41a44aef8e5610bc1a44aed8e5603541a44aeb8e561ff41a44ae99206173a573c47b0b9d2b9642785ce95c715242e74ae186fa173a56fc5cf007209fa56ec5cf129a09fa56dc5cf05e609fa56cc5cf093e09fa56bc5cf027209fa56ac5cf042e09fa569c5cf077209fa568c4b501992b3e0aa80cc959b22040664acb87a20332564c07501992b1e47980cc958b17a40664ac386d20332560c01f01992afe34580cc957b0ccc0664abb8fba033255cc41501992ade06689330fe52ad606682e50fe52ace06684890fe52ac606688590fe52abe06685570fe52ab606681ff0fe52aae06683a30fe52aa606680530fe52a9e06689670fe52a96066873b06912a8e066843106912a8606680d706912a7e066880306912a7633d85ce95370c8c2e74a998f9e173a54bc34909be033254ac34902ee0332549c349115a0332548c3490b5a0332547c0e306912a360e0834895170d8c1a44a89932e0d22543c68506912a163eb834895070d24429800095030d240fb800094ff0d241ce800094fb0d24026800094f70d24327800094f30d24183800094ef118c0d04a7582120682539c839034129c60ee81a094df0e0c0d04a6d92aa0682535c637034129a617c81a094cf23740d04a6585120682531c42d034129860d089ab0a01297e0d0869b0a0129761a081a094b7068413a850094b306844a3850094af06843cd850094ab0f7413f4a53810209fa528c8ff04fd293e2fc827e949b0aac13f4a4b8eb209fa524c5c3084d291e1358426948b109c2ae872a948708142134a418342048c3f94a3f834221443f94a3d8342152c3f94a3b834207d43f94a39931609fa51bc15904fd28d6442827e9467161c13f4a31847209fa517c3d904fd28b647c827e945717cc13f4a29854e09fa513c75304fd289613f80630b9d288e13f88db0b9d28862ea827e943f09fc28485ce943b09fc0d385ce943709fc1a785ce943309fc27d85ce942f09fc06285ce942b0ff413f4a1389d61fca508c1830fe5283e45e87f2941b16fc3f94a0b84c61fca504c4110fe5281e05c87f2940b24bc3f94a038fe61b8c0664a018fe601fc06649ff8fe623f406649fd8bee1fca4fdc7f30eae03324fcc7f301e603324fbc7f30a4603324fac7f306e203324f9c7f3004e03324f8c7f3130203324f7c7f3063203324f6c7f30f8a03324f5c7f309ae03324f4c7f3091600024f3c7f3025600024f2c7f310b600024f1c7f30ab600024f0c14b04fd277e43b827e93bb15d413f49db844a09fa4ecc6d304fd275e1e0827e93ab000447187f293a700042ed87f293a3000414787f2939f0f4c00049cd80f200024e5c8f5000127262f68000938f199400049c5862200024e1c7bf00012706000882f069126fe0008531069126f6000879d069126ee0008869069126e6000856b069126de00083b7069126d60008061069126ce00088d70691) (ReplayFast.packedGroup 6 0x1812696c05b06f225ba695c2c5009d34a64c88b291a4f116c37c87bd07dd3496268824905760dec1644d1198a2160c22283350c4e105c27782fd102e344436f4caf8a2632ba656c197195932ae4308caa99b333640104b47968e16ca5b2c24316c9336e66d826699af335c2f54c5998b212da691c2c90eea0dec3864d218c460d0c1054b4989a22d22685cd0b1059347e4928991059134761468d1b8a7a1b4268cc3430a6d345e23a8002999319c42408cc894db30f433a8a6d03a134561bd8cea9a27311c2a64d11964e2cb41fa82c91082166c355845b13222492669c3a519a5343e3e583f69a1b13043ae4d0b8df21ef43794d098176341e098834a954b30c45524d058686188a681c45b16930fbc2cd87bd169134064b0823503c133fe130860699fb30ac35c4cfb868623ea628cc51059133e6386877499ef0ad433e4cbb99760b2267ac4c1089533ce3b686c299e319c46644cef84c224c2676c6ab0dbd33ae2018544991b32344664ce9980a20ca673c36d0551339615a813319c701742ca4ce18266337e02e889899bb24d44b44cdb933633661508cd782ae316662c8b4704b5331e04d87cb198e208266acc3f0b45334e2c881110896334633886fa999f0fec19282b5197f32fc2ca4ccd8ce20e94665c59108952e0e5c187df007533261278066968b0dec5a28096998f1644447844b028a19c4661824f0516019a662cbfd04f5330e4a98b510c6933063908796997f01743ff81330e7a13e420e4cbd883a04cc02e4cbb964e2cb41fa8b6190822d0c5b08544954b2a945788af7035132e607588c4996f233465ac6eb018615944b94cb38e9e13ba62cc1f1023e31642014cb18b8a329c3ff4caf8b9232b64a1820d1957196c1f28b64995325b442e4ca79896115437589730aca030c46680d90da2079429e857308661cf419f84f90e4210743cb8133076201740b08595121a0ad401a867d07f6247c08d8543169a21ec5b3893d12b208bc642828c994b20843e54ca389d2068a650cbe10339327e3ff81b10e7a1faa64ccc991366217421d8b6d08aa1bac4b985650186233406c87fe993b297c1de4c9b9022287c14e4b7396d22dcc33e893d155e1712543c4ff150e09ea64ccb41101a03945b684550dd625cc2b280c3119a03643ff4c9798b624f264ac6eb0ffe25cc06c8565119a030a649ca79091d32464ac8b7b191f150c37f826c991b03643ff4c6798ce26c2645c34b19060652644c8bb0e052d661a9813110bd2d9e4de8b5916cd321e5e6829b0eaa0eb25a6c3250c7e0e3c2a1891f0dfe19f45a64c8594fa2a045aa4c83917606da640ca9b164210e4178878098e731cc3c04c7f868626c263ec76d124131ee0e38815125a1b0c2624c798d2e31de1b683e698eb22ec1a94c7392421db44d44c7189d21442637c2e318db1db40ed4c6b8d86217c49688bb102a0d4c0e38be90b8131a63118c678686004a632c35908ea002a631c9b10686267a5baca83150224f44de89f316ce123c5ba83c9169a21ec33e8c5f0c7d31864ac893c96f727ac4f685c5127a19f45bd4c5f923e150a62ecb6909c211540c74c5b92b208ba5b2c18f104a05e45b24c5990822c945948c59189a1be452b8c5698b3092415d837b0591315e1fa82c91686315615d837a98a7313437c4c5184920aec1bd8403072e1514492884113222c94627c45b0b360fd2626c9790cc52d0e5a18168968b2d140464c4b8fa22d925b4c0a516d1312632b8892988f02244834c458c020ac2621c761089d310629481d2987f0dd40184c3d931219da61dc3210f9930e626e8174986f22ac2d54c3584a21bf2619c3f9014530c648c8610985f0b3c3bd4c2d88da0452615c38b007d30a64ab863a984f0bfc3d34c2589560532611c8790aed308611586d6983f0f140354c1d81be202260dc517037930661ae8016982f0cac3e94c15916a16e2609c25f0e25304620580b2969f138c5a74c0f82f62d3a606c8b1169d302e2d88b4e981309645a74c078e122d3a602cb4f07c2173a601cb4f010a173a574cae9169d30060e78b4e97ff00b45a74bfd8ce62d3a5fdc31f169d2fe626d8b4e97ef05c45a74bf585222d3a5a8cb4f0e7e2d425f9cb4f086a2d425f8cb4f01b62d425f7cb4f100e2d425f6cb4f0a2a2d425f5cb4f03762d425f4cb4f06b62d425f3cb4f002a2d425f2cb4f13262d425f1cb4f0de2173a5f0cb4f07da173a5efc8e1169d2f7632b848306912f6e3538b5097b30e4c5a84bd7808a2d425eac95d16a12f4e3228b5097a30c145a84bcf96a200cc13f4a3994722d425e6cb510cf209fa5e5c91b16a12f263098b50978f0b445a84bc58efa2d425e1c46f16a12f0608b8b50977f21245a84bbd8a822d425ddc1e916a12ee61c68b50976f2d3c3418b50976b2d3c1968b5097671f545a84bb196a2139c5a74baf96a205fc5a74bad96a222dc5a74bab96a216ec5a74ba996a21c545a74ba7969e10345a84ba596a202d45a74ba396a224ac5a74ba196a2258c5a74b9f96a2095413f4b9d96a21c0413f4a15942a2d425cdcb5104d22d3a5ccc41916a12e5e05f8b50972b24dc5a84b938c522d425c8c2e916a12e3e3c78b5096bf2d7c08d4b8d8eee0a325a3cb470a5e0b225a9c75516a228e451a8b5296eb0c945418a8114fa2dcc37f893d0a8626f45b3863f16ea123a5c4cb6516d2)) (q (ReplayFast.packedGroup 6 0xeb45098dc69b6f17746db8dd117fe025c073807b06e536de2ee8d910136079443a86d1007a0fdc39b8bcd053611441d68373005e1b045198c37111a30bc6db862d00ce18f46c04dd1984617026e4cb43057637226e2cd910da200f430784d90a4a020c3298aad16e20bf41738b0510822d0c15d8d150fbe00ec4628d4d08b62c0c5c286ab1b8a37266e484d51a45372637c8c4d0b360fd41b78d229b8b3644368803d0c1e136429280830ca62ab45b882fd05ce2c144208b43057634543ef803b09de24d44b486e510421f2c04d823f118a353422d8b03170a1aac597856d05be0e046e28dcb1b921be26e5cc4d1b96166c1fa8a4d1a45373e6238dcf187237126e7cc471b221b4401e860f09b214940418653155a2dc417e82e7160a21045a182bb118a353422d83ef16062bfc5c286ab1b9e2c145568c471b221b4401e860f09b21494041865316e20bf4173884116860aec68a87df007613bc49a89690dca20843e5809b118a353422d8b03170a1aac5538a831502295c1fa82c90ffe166c1bd84d10e1a23543ba818f194e17142ee85990a4e02440174dcf8df231343de859b0d420fd45e782c906f6100c38685450eea293464e8bd7070a03ac44181e09b9b2bc4575814517be302c2514dcb87de2bc45758c4d0f7a166c35083f5179e32745db8bd9028a2f7c2514dc99a9a116c582884116062e143558aa715062a0452b83f505921ffc2cd837b09a21c3446a87750b32063c65385c50bba149c048802e9b8f1d1c44d802e9b8b3644368803d0c1e136429280830ca62ab45b882fd05ce2c144208b43057634543ef803b09de24d44b486e510421f2c04d81e50ae608fc4628d4d08b62cbc2b682df0702147c6018aa713fe32145788aeb15062a0430e87ab08fa0fd40a2859b19862f7c2688c4d186e235437c87ff031e333c653811b0b8a369c2ee898718321d1c0e38a990c592dc65538a5907ea3644368803d0c1e136429280830ca6296c3ff86f916e23134462859b08b635325b8caad15562aa43c682e712d20bf437289f7031e20842e287cb0136329a6bbc4451aee2dc44204d8b983a2f8460a8d8b0fd1370e2ec833e9b83296c52c8da296b7311c3704b6996d209b2625cbcd01f228a41044c5d831e2acc556845518ba312c5ad4dbf874210fa6deca29179a1f0c1d08749041235966b283ce995b03646564dbb988a2ec45d389769b7327fc0fc4c9195e62be43c04b4d864a0fec08d8b4d1b4a0a642bd814f16aa29fc5558ab1192224f26dbc6eb12e6159406188cd01b215cc43a873d0e6e13e45e08ce09b6b290451d8a4f09ea12ca630c9590af52dce4da89bd138227bc4fa896d16d62d545b98543045e2aa46304b7393de27d45b9826c9b6724443658a209b63159c24b4daf8f1a25a26d6c6e51041367650a820e968b2d141644b7f8a362daa652c09b0dca32924dfc627074a164422586710df62cac4df828d0222063c2b98c990da214f404d87cb10421b944b4893505fa2dfc6ce87fe9b5730b45768aef056d36a64f789f516d603f437589730aca030c46680d90ffd369e02084af029e2d9c1c7893c99132b843c08c8908b92e062c18445066a02f4100815f055a00ac2d488450eee1bec14686711702112c27785910c4e0e926d2c0e50876203442e89b31681368e6288da196c2314a6cfc53d04452d264b986ea96fb116c51d8a3f14b2296c5be8b490c0a09f404b8bd50349367639e82b51b3713e465eccbd0b292a2661489651512154a5b5c325123e1bfc33e8b6a9a2b0b2468a8b809b3329341b780e89b2f2ba461187e29b2b2bbc5758b210bc21e026c9c57303ca026c3e588210dca25a449a82fd18ab2df462a82c89b2329f464c818e96f32ba4611811d118d2dee55b8ab515662ab41928b4d16f621ec1368b670dfe2de449e4d8f80be2ea43dc4b4b96562c9c5a1c249168631345a54cb781b232da6c6c47506b1362e63387ee9b13108c5f588d09b0b308c5e68d849b0f273449382069b0b203c5e185609b072f843f78c6716dd36066b98c6916dd320e1a98c8316dd272e4e582c29aff30cc5788aeb198625bc679ccf303b5306e60d83b49afb21d439b4d7b849218126bcc16d0f76234a6bbc44518b22c040f04d7595d2170409687e29ae72bac57681fa9a6721946994d71980a10e459088329adf05b46b6c2df134e2c1a6b5cae907ae1ec40c64d6982c22432666c3430fd92e3617e8cdb0402057c156802b0b5221145c686fb171633325b0cb2316520fd45b082c89acf0e9c6b2c6dd05d5358e20e84949ac3115462585c49abf00a42eb89649a67308c57484b9087234ca694cd2914ae31426aec567050534ae0b68d2a99772cb442085451976100a6adcc2f1121338620e8ce1067535661b6809e99772cac65d8a571aaf1be41648c4d1aab0dec12482ba9aa72f644d64b85970a07226a7c4d11a9d354622d83ef1a9f166c3de8b4a9a9b2c144208b0303920b244c881e1124a352e35582349a931b9407a4b5796ae13ba6a3c2bd001229726a2c81709dd350e5758aed0d6934a66928403072e151449288411a520b226a0cc33135934fe4c880aa9a7b290c52e862b0ace06aa69dc4e9035934e625487369a6f2e042774cd399a60a3269ac5910eba087a675cceb108134ce2628b590b8134c63ff873d09f134be04b83f51686) (ReplayFast.packedGroup 6 0x37de61481fa9beb30a40274df39852154a6f8cc4512ed37be62285cc9bdb31140644deb9832263a6f4cc3d130d379e61e81d09bcb30f42934de3987a0dca6f0cc330349377e622830c9bbb311432f4ddb988e0e626eccc47009136de62386ae9baf30f433a4cb1987a00ba6e9cc290b1d373652287e494cf30544484dcb94021f626e4ca610edd348e6168706989b2f8c0344cc598521ad26cdcc1503293396530897c96e32f345b84dd195d23742625cc2318952de65738b789b7328e46dc4b7d98662df26cecc1d1b39350e6148d429ae730a46b94d75984635d25a9cc2316a5330e6198cc29b1331146c44c9d979e32726c7cc451b1d2dee61987f7176214126a6cd4d07552fce6448bf31ae1361e50a8bc71b0d32266028b0515022bbc5758b2119020bc454d843904ae32242868a170ba2140a67fc145111e20826b8ca5f15de2bac6408d7119fe0ffa5aec4750b2d2dc66118059048215825b5cb670a862dac15a818e9bab375419f87210f2e0ec40b0818f121a2d9c2a18ab3155a27bc4fa826d16e217125b1ccb70da21ffc0f2853d0ae62d8c5ae873d045e046c27c8b7b083a33940c74b5d8ffe2d7439e8d9b0ec52e164118a291b09356e11b82a516852dfe25388210d7a1b926d3caa915562dbc6c0869717ba0db43c34da58d2e26a41b6876d0fea14cc5708a95142e140a654ca950a05324e2f182990876324c4dc89b51951324e6498da49ad31c843cb83b11ad12b0e01582ad1697057c6bbc20119b7336c05e83351aee0aec5a584451586160a6eacb810bb21ffa657ccaf0ffd2dce19a8416996f1ffc65b8c5c969b194c653c08316eb14945c6c4d90c1e346a5c0c14917132e245c08dc117192b0e6e082fc971332ec5c04d1b831e346c1df81b9119a030c2b289730dd611545c4822f16c61ffc6578387077d346e01e86d1070e346a64ccc990da214f4541828c96db063c53d8b6c9933063c53d8c989a3736441464b63990a0a324e0c9c11a362d8a4e0ca810519316e0c78a7916db369422a8b6c96c7063c53c8c9896832d8c5a04da99b8a36a42a14dc59b8a316c4e089b51a9d37164de8d4d1279353e4b68b549a9b35346a780cd11160d226a7cd4f0fe61f240664d4f800222941a44d4d9a9a353c00085a50691353e3f9831d01993536066815d06912dc601a86fe9a2b311413c4b67990a08bc5418a810c7e256443d8b6712792d0e582884116860aec68a84ef1b221b4401e860f09b214940418653155a2cbc2b682df16e20bf417388c51a9a116c302893512d21b9411f88210f96026c1fb8d4f1b8a2b0c0f285730ffe1cf427c841d026601742ca818f056a32141178b7512b2150c53e8aa715022a0c65385c513e62d345b98ccf11321bac4b984950e160d1c3648617066e300c4ff8aef15d637546d38a2315ae2b64573862d1346044c4ed87430f022dfc6ad4da7988e27cc6e88bfd0676213449382069bab1ffc0f28573199e32145418a810e7a375427c8da7083a046c09983fb00ba0c942ca82b5031d37560f285730e7a13e420e813300ba1c2c19b8c03113237545ff86491ba22b8c573833b0e1e18b26eac33703ca15cc39e84f9083a04cc02e88991baa2c144208b03170a1aac1ef8381068a025c6628af115d631345ea82a3099602546914c4d828a03846618bdf094630dc1cd8bb709961bdc0334cc586762f845718c11198a2c0c57f8af115d630fc4808dcf028a03841cd8cc2958737146c886d1007a183c26c85250106194c5568b7105fa0b9c4628d4d08b6353c350834712962c144208b4305763454277893512d21b9441087cb0136079443a83f7047e18145818b850d562cbc2b682df07022a9c5418a810e6e2b0c6c881e510ea1cdc6a6845b160a21045818b850d5631342cd83f505920dec3868bcd15e22bac3ba81cd149a37246e58a67081205146e68cc3012e30dc1cd8bc50996245c0334ac38df20b243ff837b0e1a063c65385c51586364443a87370f861dd2561cbc308a22f3440786c0999f29f46d28b6d08aa063a6e7cbd50546132a6eacdd50c922f2c04b4dd5976a1c2c6018dd115c62f1c19d4dc99872038464e8bd9028937166c886d1007a183c26c85250106194c5568b7105fa0b9c4628d4d08b6353c350894b160a21045a182bb1a2a13bc49a89690dca20843e5809b03ca21d43ef8b03170a1aac5538a83150200ec6e28c391b9237545828aad10823644368803d0c1e136429280830ca62dc417e82e7118a353422d8b4305763454277893512d21b9441087cb013607946a78573190a2a0c5408dcf1b4e046c667818e9b9f300c5828aad165e15b416f833710822c0c6c886d1007a183c26c85250106194c5b882fd05ce23145c286ab1a9a116c5a1860505763454277893512d21b9441087cb01361f7c01d8dcf1b8a2afc6e48ac3047e2a9c5418a81129623543508dd307ea166c62686f905920dec3868775031e32c453e8da516da115461c87ff0bba375c3a38db715ce18b26ebcc390b3200ba6eac737179a37546c881e510ea1cdc582884116062e143558a8315020b243ff837b0e1a1dd451a818f194e17142288c869bab1be4626859b07ea0b243ff837b0e1a1dd45268a35031e32746538ba90b8a0a6c02c4d4f9a9e0fba6e9cc39179e0b241bd870d0eea293464e8bd911d205126e3c29b1466))) (q (q (ReplayFast.packedGroup 6 0x38d27a9c057091e217431680411c653d465e68c2306ee1582695c4ad185234aa6e6cb9f0dba00346e64f4f942e1b742e589449e9b2e7c2b389a11b993d2e5d085670d62192a674ca5f0262244c6744f49963611d43968ca89e8f285c060819912893d1650b8905119e2512706c9ff0a1a0a7c7064f4386da101c0574f4196360db43fa8ca89e7f2e84304804b0c953cf650b8609083e251279dcb9f0ae21a446e64f39942e15c439189449e6f297c3b6845f19d13cd658d876d019e32a2799c9ff0eda20547064f31973e06bc6e64f2f973e0ce46e64f2d973e067c6e64f2b942e09cc4a24f2994be0afc6744f2794be023c6744f2594be181c6744f23963610a46544f2193fe1d347064f1f93fe110c7064dcf9796373a6dac6ef13be36d2645cae5183a300454d8be1182a18f424c881f191609ea6bccbe1183a12b46bc4d6b98461e0c6b54c179542305c30649cd942a30744e64c87946a308c6434cfd948233f278ecc2101153c6e5e68c230d813c665e68c2300b13c5e5e68c2307593c565e68c2304113c4e5e68c230ac13c466208b1700393c3e6118ae909e53c366118ae9118d3c2e61083a89e13308c574818c9e0f304c54988969e0b2f8460e87ee994330746504f0397c230744694a87983a2f845434f01983a2f8413d4eff983a2f8427f4c2b95de30ac57c871a986330c44f489489dfb015c247885d0c7e38d25a0c96d10ba23ac5a04c4d948a04c44398c4c96cb29143b686cf189938de522814718992e063ff81b11702176434c4cad8ffe32b40d84dc38ffe2e046e14cdf93460cec71b8cde9ac7268c19d8d6316c9338e4d18e3719c52d264d18d63169132ae4d180c31955330619d8cc10762131a77dc33b16ca030c2b24cf7831e33dc2e24d619ac2063a6b4cd69031d3be60c782b506493bde0c7845509c13bd613685af023534fe1648d3f0ee935566aa82c8995f0b2419482d899af0e1401d874f0fbd2dce1c282fd19ae2dca5c6c3850076335c3464cb399660e1265cccb90709329e17e84a7194e24d402a4cd985fa00ec66c84169aef0bf42228b7299bb337417e4b4d969a0b9c17e4d0d828a087c6bb8d0c96eb2dd411f814499eb05146bb8cf496972d2c2fe821e9a93087c6a48b8c95870a340338ac3115204426cfc28d0e6e367c6574cd1851a33440884ef3806a1712685cd0b07e935ee6bd809699b7336c2ac84a69a371af42534d0f80ce343c68d4d4b9082352c0f04b4790821dd45a3854499db33b44204ef19082011c03b4eef9106078262ccc5903c13bb601d84450d1934e601d88170fbd2e265c48d3894871b7449d8a4294431b742b78a209dd71b741e74ee98dba1e625d9c56706be2eca773c56704253b962b3824c965f04c43cf8b2e960f04c42878b0695c304c422e8ae09dc704c430f4ee1826226ba76fc475036a2c1a76ec475020a2b825eec4750e322f7276dc4750c613b6623a86c49daf11d41ff4ed586860b2c0874ed386860d5c5834ed1868602dc5ee4ecf868608f2766c3430e653b2e060813d144127f606087ad13f936e606082e11b713b26060893e9d8f03041014a5d920a1fec52e4ec5920a21b45104c9d920a129464e4ec3920a08ca760c9050c5d2fd6286822717e93afe286876b15c12ae628684ed15713af6286818117b93aee28689389d7314343b44eb78a1a05ba672c36d0046339275ac36d0ada2cba759c36d08d2043a758c36d0e3e2ae2757c36d03893ab61b680d09d570db42464ea986da126a753c36d12e1372630482c11b913a9630487911485372e30483311b953a8e304823b13f93a8630483269d3f182442b4e9d8c121c9274dc57106a2297274cc57100322eca74bc5710b1a27f274ac571043a3272749c57110aa36e2748c5710e5d3a3e2b882769d1b15c43234e8b8ae204a2649c93d0c5a0e3c0a74c61927a18b46308c929d131db44358b2e9d0f1db40088b069d0b1db44728bf49d071db42998ae09d031db41328ab89cff1db43108bdc9cfb1db42154e7b8eda061273cc3f11b9139de3d18c9c9ceb21bc64e4e7382823272738c6cd193939be3508c9c9cdb034c52e4e6b8a162972734c21b1441399e24e8a209ccb0d946e54e63824a36e2730c7891b71397e2a88db89cbb15a46dc4e5b911227f272cc15b13f9395e25e89fc9cab04ec5974e5385ea2cba728c4a1165d393e04c810e9c9b20045834e4b90622b82724c1891571391e4618ab89c8b16f45ee4e4392c21b7a720c1c9118938fe3e5809a9c7b10cc19f4e3b900a13e271cc3fb023538de39082ee96cb25cc5b24e33895e38ca71ac87b1c670f245a04e31982a1e2c31182df081e1c7c00984f708ee100455c4d8198523602619cc290b4e311417184fd009e2c3c4684d33987a34ca6c3cc1d1b0d35fe61e8d7e9abf30a46af4dcf988a373a696cc3d1a59354e6198d529c5f30cc0024e2d986e1c5a715cc3d00b538a661e830a985b30b415b4e27985a115a712cc2d0ec9388e60c867e9c43305427b4e1f982a232a70ecc150b8d386e60a87e89c3330fc2fd4e179832190270acc1909c9384e60c8036983f307c4234e11988a132a707cc330945383660181c69c1731143934e0998661e82703cc33027d381661982f69c0730f432c4e01987a1ed26ffcc3d098937f661e896e986b30d40774dfb98520e7a6fccc2912c9) (ReplayFast.packedGroup 6 0x38fc41b81e519de15cc6be8d31145e338424c902ea063333c582881f1faa2d1a817c63d1bed40b65768aeb1bf611cc6f9502b95da2bac31e881f1bf540a609b8db1203e1e4c78c5027949e1adc21f4c6f98de37da508c61b0a8e38d26e3c9f513b628cc5e68dc713ea27cc4ed8a33179a283c50881e71e2e081c09782eb1d822e7479e8a210bfe409a6e3ca670caa1afc4b58ec71d82021c78c8dc7174a23c47d5502791e232c2812ca3d147632c2811cd091e0140867f48fe31eae405a80fc4d10a420c5c681501da03234dc2288a13196218746d1501ba03234dc46a894b1e2e11445098cb10c3a368a80ccd370a420c5c6d15017955a2c146928ceb1a6234dc80ac57313af3374652cca503c93d8e7f48fe316ce27dc7b18a7f1eae3bcc3648e39200a28cc80989d70d5a2dda809ca670f0a27245bb500da01e40346988e39202332f477c500f954e2d9c62f8cf71a6232f2806ca33199e34c480586bf1d822e145a4500b93ea27cc5418a7d13b6299c3c29009939238d2803cb0519d634944a589ff15b632f45b68bc3168e28d45b88f19039a368a802ca83190a29f47a9cc93136e26ec4de8f529fe7301c7924adb9506321453e8ef916d638e44f989f519261e143568e34a00721947fe4ff99df234c465e4abd957a2aec55f870b01523fe46678aad1b82400c7ff8cdd1b5a38fc0f285731a6227fc65e8b6b1df238e45828ceb1a4a1b246428a8313e6324c56d8b489fe3316466b5003960a33ac69286c9155a2e2c4ff8c3715062bc45758c8511ee25ec03d8b452006330c60588371fe2346c6d68e3f1a1e07947fe85731a6232f477c8b6b1c7227cc64984c913b63fca801cb0519d603b469286c9155a2e2c1d289ff199e2a0c6428cff1c7e07942b98d31197a3be45b58e3913e6324c56d8b489fe73fcc6a44ff59fea330a800cc5919653ffe5818f849ff738fc4ed8ffa9ffb33bc6088d729ff72c146758d250d92132469a8ff39fe62d1a7fccaad1a6e3fb47fc8fe91fc6347c5568b8b186e36445788aeb19863fec7ba8e3f12f601ec6d68f6b1fea346a7fdcc3715d62bc4661883713fe2ab466e8dad1c7e07942b98d31197a3be45b58e3911ee25ec03d8d0f194e3fd464289f31506324c6778ed71fd23f8c68f8aef15d62d146bd84d10d92276c7fd887f182235ca7fdc781099235247f98cf89ff303b47fbcb8b074a36445ba8cff1eff3dfc66e4ff598163fc27f9c46b146e299a56dc9f513e62a0c53e8f2913ae2fd63568e349e5328ac0898a669fe30e0467381071dc234642308c0315062ffc7f882b910522d0c2c28f2915b62fd27f8cbff186a345459a8fef8b0a2d0a7f6cfe916063bbc69c4feb94620fcc28e4fe99b2236bc5a68dad1efd3d0e75f8a17163614342e88ca897432bc45758c0f1c1d2fd65fa8ba11e853f9e4e58fe5815a081a7f1ce4116062c146a54fe199961fc471f8cf11a6a04340c88c9b1e5a01445eb8da2986b2bc45768c349fbf14643db8e2a9fbb2ac45578e7e9fb72bec6594fd996c2160a7ebcdc10b053f565188a3516da33827e9c303079a38aa7d1cc070bc2221c79b8fa29fa325b402b8d4d1d793f3e30e85211cdd3f3658a8ceb1642315a7e5caab15522f727e4cafb18b13f1e4f889f719ee2da27e2c3771e292db65c48d30966f2cfc59b8e289d6b2acc75a4c5b999e316c5b68e7e9f873bdc6b08aa711da2da27e0c7c3039a3682639c22d15ca0bc454d8b2d190a30745b787bb151626a40098e8718fe31cc5848f0098e7305457c8af3163e2a6c1788c730fd13efe6878dad0c4e33741d28b631f7b332c6784fbb99ee2da27dccae5045a30044c28b6f1f6f319c7804fb58a3221941458df719861dc45524fb39dee35845538b689f63347c6764f8397b23e0a7d7ccff1a1d3eb62ee8de29f573cf40398db29f53317c71d8cbd1f4e2a9c67b4fa79df2323a7d2ca4f1ccd3e8e27e8d149f4310f41e58f9c9f3f27b44f98f9d9de6323a7cdcc01150d3e666b08ef713d62da27cbce39131a3bcc4f58ef49f2b26dc4dd8f9392da3bf25a6cdaf169a36b47c8ce3f16c53e3e41f8f2c9f1b16dc64e4f8b97b63cb2672cce5075e38027c4c36f1cdd35462688d509f0f3bbc65c4f8598b23bb27c1ce2f1aa610846184f81991a32d27bfce3f1ee93df64a584d11d92313c6bd802517a239da721cf5714b629647218ced195e2c945948d0a9eaf3d5c68f4f7b947628f46f386a51bc93de65208a3b149e12ca7bbc9f71ac227c45538ef716d13dd60f28d1d0ae63dce65f8f5a9ee32d9c7434f6f99f235547b3cf6718ad3db64f88b691ec627dc7798c8f16ce334467b8573197d3d8665e8cd11ec13dae52d8a591ed335ec6978f679646314a7b2c4490eaa2d1467c4a7f971234c465e89f713e2317c7accf5919ed31866308a7f0c5a18fc0a74a7f94f629fc5aa4f639b8635a27b0c5731a613d7e57e8b1f1b493d765fe8f049eb727dc4f88b6a9eb33be45538c8e989327ec4fc8d4d040e31227abca5b14b213446814f559eaa27e44fb89f11df233dc5588aaf154e353c6478c969eab27e44f88c5f16d22aac5548c971a9d360e54d865d16dd31ee4ff8c0318f538ce02b848f10ba24f431682530efe1a8c7194dc7984630f46e34c6b98462ba46354c4992da015c6244c1d95ca30746c14e3580ae123c42e893d071e)) (q (ReplayFast.packedGroup 6 0x3bca7fdcdc31ad232ec5c583a515da2a0c5408aeb1c8e3bcc6778ffb1bed41b65418a7d0f063bcc4f989f517eb1e145fa506b97160e946d68c3715e22bac5628acb01da25ec67f8d1b170e01f42fa8ffd18da15fc6615069957a370c6b4898d1c723bd44f58ef30f063ffc5c79038a0cf13541b7881d1ed141965768aeb204637ea831c6b701d1365682c90051fd23f8c8058a3719f13ade7f48fe3160a34947ab8ceb1a6234dc2b981e51c7e36b466e8b27165635427fccfe91fc62af482c8d9116ce2c147ad8ef91f4e3dcc71c8ab3158a2b2c80289d91ff22af47b990591df238e48028b671f4e3d6c3649009146e41745c790389ff334946758d3719ba36b471f81e51afa1e0c7f68b8f1ff230e4749896b201228dc67c505d960a41745a38d36a0bb2acc6c88b0519ba36b471f81e51afa1e0c5a38feca01327644f789ed150629f453387852011416682c8b0519d632ec5c583a51b822af46aa905d16c2315c6298eb7197a34c42b981e51c7e36b466e8d9520b241748304d9596da05f47ff80ed19fe339e54d8e3f1b5a2e2c1d28ccb186e2a0c5788a8115d61784661883708c20e0476b8ab919ce36545628acb09322e1c67883131a3541865828ceb1aaa2d846298d2512962f0c5b88a35168d417e5418a8115de2bac23b8c811dae391a75bcb0519d634944a58b671f4e3dcc23b811d1d6e2f0c5b88a35168d3ade5c78d91171235f40f28e3f1b5a411481c8ffea0bb2c1482c8ceb1aaa349465d8dc1157a295c629902d168e355c5268cbd1b222d9c5818aff1f4e3dcc23b811d171235f40f28e3f1b5a41147ff80b11f122f5c8004d5797160e9461b8a83150234c45b68573023a05f40f28e491c7e3b846d68cdd1ffe03b44bd807b19fe346c5a28c0b10522ffc2f88d14a0572e1c68d502d960a33ac6928b67205a28a482d8e231f4d40b65828ceb1aaa34944a58bc31e323f045a3505b8b6e413a711cdc319c5416655e8fe91fc634dc3138d1f074a332c82c8d370c4e0e946658abd1c462bcc82d8e2318722bcc55e8d91158a2b2c08e902d1a6e3fa47f1904519ba2e2451e8c551eae2354658875519f140b66d68e3f03ca35f471f81e50ae636447ba8fe91fc6347c69b8c3716ce333c5e180ed11ee25ec03d8ff71f7e329c5c3807d0bea0f6c6778c6d1dc240b461f902b1c7e07942b98fe91fc6347c667894b1aae417431e8eb70a420c5c7b4505d95da2bac24c8df6a05713446bd8d312056355c65e8ce105d63e9c5178ee913da27bc6c3505b9eda3dcc66e8cbd1b5a38fc0f285731a6141667f6817d08ee3db47b98cbd16da34c45e1857303ca38fc6d68cdd164e2cac8248d51129641448265057881241565ec8e6ea0a72f0c5b890519fd23f8c51a8cf8a09b3fa47f1904d1a3d413e5c789e11cb9413678c8b7118a6355462781cd19f1412e52a8e6e982f21344938206a00f2e9c72e4d57999e2bc45758c0b205638245f48eb71fd23f8c6238755062e345467c88291aad3ade78c8a2f1a623382711cd370c4e30dc5788aeb1c46079471f8dad1d6e2acc5628acb01da25ec7fb90071a353ade71181e51c7e36b469b8abd0c4e0e946658f6d19ba2cac57a8fe91fc6347c61b8af115d629f475b8e2303ca38fc55e8a5718693ade62980ed12f601ec67f8d1b1d6e35ea61acdad1a6e189c1d28ccb1eda33745938af51fd23f8c68f8c3715e22bac53e80ed12f601ec67f8d1b1a5e3ade661846107023adc6738c35170e0ae460b504996562c9c823d03f1aa9388e69b8abd0ae641146d68e3f1a6e2af461b8a8315e22a045758b631c4604740768ff719862ae42304e239a6e388c5628acb1ff1388e5b18c3d157a2a0c5408eb103b2388a81fd03f18ad3dce5b3904318bd41168228ab31ee63372822cb6718be34c465e904399ee27ac7d350419a5e35ec81fca5718a540f64f58ef2a077289c6c3503993c224a472e50379452208c78b501b8a420c5c81acc53189d3d963aa8c87142632c280eca4f0a393fe66c88f7516c630dc5788aeb01da25ec7fb8ca7200f330c5c38ce707012af655689ff157e2af48038401206632f45b6902111aa3fe465e8b05205228d45a34ff99a6e3fb47fc8fe91fc638fc6d68cdd147a28ec62a8cb10eaa33e27fcc1e50ae634c2803cabd154e3d8c55e8aad1b22401c69b8cdd1b5a38fc0f285731afa40348028ff91c7140a65568dc11a6215cc0f28e3f1b5a33747ff90192042252c5e18f18a06736445828f5b16d640cc7ad8b8b074a332c61b8d91160a03b447b807b205240bc7df8cf11a6e07946758d7d1a4a2f0c80c894b11aa407478d502993ea27cc7f48fe31b22333c5788aeb2052333c6c88b0519d634944a58f65160a33ac692813713ea27cc5c583a51996333c5768af115d638fc6788dad19fe3374661883719de40d4239863d1be630fc6c38ce120362db281ac4991ae53d960f285731afa34c45c28b48a05334dc66e8ff71f7e347c6d68cc31c7e20dc0f28cef0ae635f46988bc3205240b461f8d8719c2207c6bd8f6509a2252c78c50339fda3ffc66e8dad1c7e07946be8bc3168e40c65828fed19d634944a58a3516e23c640e68da2a05f2e2c1d28d91160a2bc4575902f1a6e33ac5a29031205a0b8c6368cc319fe38fc0f28d7d146a2d1a817cf5b1b22333c5768af115d633747fb8dad1986) (ReplayFast.packedGroup 6 0x34dc65d8b8b074a30dc5788aeb0ea20dac67f8d1b170e17d46368519198541d66788ffd106e01f45c38d1b0f8241d467f4d5783ca15cc6988cbd1df24212815cd3719762e2c1d29059186e40aa7facc390a3239745cb8cfea10b2c146758d25129635544f68a83190a38e46498b8f178628cc4ec8e5d1e322dc45328da09d7336544c68b671d723bd48428ff51aae34dc31383a519962af46738a7e957b416475c8d95131a3bd48428b671f4e32f47fa8d57157a3ae46ca898d1dea42147fa817d1712275a55ecfed157a355c69b8fe91fc63374824859919f12af66d68e3f03ca15cc6984ce7823a3db26abcb671f4e32f45828dc1197633ac6988b8b1aaa355c5b68573074a314c0be81e514ae38fc62b8dad19ba3ffc0768ce719fd3fd66ca898d1d723bd48428b671f4e32f482c8fe91fc6347c75b894b1fea34dc31383a519962af47b684771b863fb45e181731e3228a46714abd957a3fd469b8b671d723e9c65e8cdd1b5a38fc0f285731a61275e75c8b671f4e34c465e4abd96ce3ae48248b2b164e3e9c65e8fe91fc6347c75b894b178641448264ff59d7240b48304eb9955a36445b38eb91a6e3fd475c8d37157e2ab482c8abd08023fb4446817313ae3fa47f18c551eae252c5e190511e31275e66e8fbf1b5a35ca7facff5210a02a46be8a7f13ad35ce0b98e3f03ca15cc6b98d25129634c465e902e9ae73fa47f1859919f13ae655690591b222c146e08eb9160a33ac692894b157e2ab482c8ccf157a10046b981e50ae634c465e8b6b170a2d2275ccff5210a10040548d7d03ca38fc6d68cdd1ffe16645a34d73960a33ac692894b1b822e2c1d28ccb1b8638fc6d68cdd1ffe22340b98cf1205e05cc5828ceb1a4a252c5e18f191452338a817cc23186e2f0c076807b205e3c627face391df232f461b8b05155a2a9c55f8abb1b862db46b4870b1de627dc698857303ca38fc6d68cdd1a6e3ffc67580ed12f601ec7fa8b44a10b2d9c82c8abd200a42146478d911ae63ae46b98d37210a30dc71f8dad208a2e24709889b1fd93ae60f28d7d1b2a401482c889b20da3fb2709ce3f1b5a189c1d28ccb185e1e0c1bc8f6d19ba2bcc57a8e2b0ac63ff41238fbe9ae72d9c8428fa7197a370465d8d3116da15cc0f28e3f1b5a337483e889b1ffd41f65c583a5199630bc61b8a8315021e0c7238ffd048e33c2842d0831b22421469b8aad16ce38fc6d68cdd14fe1c2c44d8feca10b07946be870b11363fb27facaad17160e945788aeb1b5a33fc7fa8d1aa1072c140b28b46957b36544c68abd1dea38e477c8dc3210628a46714abd96ce2af47d3908520fa34dc31383a519962af46119059185e30dc6b9907d186e416483490049ae730443ad8cf11ae6104c75c8e12a10b07942b98d311979420e5828aad1b2a38e45538ef313ee3be465e8d310ae6079471f8dad19ba34dc6758d552042252c5e18f191f822d1a840c7c320ff073481a5069958e2b2c71f8d370c4e0e946658c2f15da2bbc575824701fe41a4678507d96ce2af47d38cbd200a41646178c3715062a0465d8d31171615cc1d281e5199641f465d8b671f4e32f4698857303ca2e2c1d29059186e40aa83ece4719de30443ad8d7319e140ae5638acb1c7e332c6178aed15de2bac12380ff19e241a669a907b9c4a09146828c111bed2af68028abd155a401482c8e3f1b5a059483d8d3720f2337255ec1e50ae634c465e8b6b13e627d483b4a5d96d627d44f99076a0f72c145a34ff990962d0a82cd0591ff241ec52e907b13d627c46ca8ff91fd23f8c68f8c3715e238e477c8ef3197a2acc75b8d311716252c2b983a503ca332c71f8dad19ba34dc55e8d9520f627ac71c8ef3156627c471f8dad19ba41a471f8dad1b2a41ec4f58e391de62acc5c583a515962b1461b8af115d61d441b58cff1a362e1c2fa8c6d20e941a647b8ffe957b33c455e8b8f178641a450e8e5d18721c448018837198d2af655e90591b2a41ec4f58e391de62acc4f88cdd17162b2c5628ff9184630dc7ff8e15105625ec67d902a94bb401451989d920121afc4b58ec113e22e3c5e18e931e322dc45328a5ca0d32c146758d5520d23c62837cfc11e3141d628c8cc2a0f72af45b38fa7197a41ec55e90591b2a263477a90051c7e36b46e19075157a3fe482c8d9516ce3e9c4c68ef5200a41bc69b5075a0ea2acc83c8cdca0f707942b98d30a0f327ec4fc90778f0a1ab410350759b2a3fa47f18d1f16ce3e9c65e8eb70d92323c8358ef2a0e727d44f98a8314fa07cc16d8e34a0e3370465d8cdca0df2c146758d5514663fa47f18d1f197a3adc4a58bc31e3241a67e08b469b2b370c6b44ff99ff232f46ca9068a0d7338c4ed8f289ff7151c30d8206a0d307942b98d309b2b2af461b8af115d638fc6d68d951fd23f8c82c8d1f1ff232f475b86c9160a34dc5b69069200a3fec8048a37168d3fee6089059200a2af469b8dc31ad232ec5c583a5199638fc61b8b67191e41b47ff88f719e241ac7fd4d958c4e41146ca83a51712280c6e08ccb1eda2b1456587831fda03b447b897b1fee33c468d8b8700fa17d47fe8c6d0afe330a6cace3f1b5a3fa47f18abd1a3e3fe465e8eb70d922d9c66e8ab32092370c6b4898d1b2a370c6b48fe91fc6416468f8cbd1d6e1b244f58ef31c7240148048a2b19c536566478ef51b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x41c48158d30a00f36544c68e391dea3be45568aa7197a3bcc836c9f71c254146828906d1a6e2c146758d250386413a7fecb8f2071414683690511ffa2c1469b8ceb1a4a401c5c79038a00f401c69b8b0519d634943648dc11ffe1e0c5c49011201228dc82e4ffda0da27ac8288d37160a33ac6928d95200a38e48088ef317121e0c7ff8b8f2071401e4f58d37160a33ac69286c91b8636545b38c5f1de633dc71c90091456338a836d0511d7236544c68b6720da3ffc8038aa71f4e3bd465e900516da226c7fe5007a0da3ffc8038d37160a16645a35007a0da3ffc8288d3719762e2c1d28ccb1d7236548038e391df23bcc65e8d3116da15cc0f2906520ea33c465e8d310ae6079471f89db15b62e1a832cd37197a34c42b981e51c7e27d44f98cbb17160e946658b0519d634941a388d5042a370c67d8cf115b6304460b8cc115c62ff48328c3f103e2d1c5a28bcb103a37a48298e10a00f40148368fff20a234dc65d8b8b074a332c5828ceb1a4a1b246e18eb913b6401c65e8d3116da15cc0f28e3f04ba33c45c389e91bc228ac671500796d627cc4fa8bf49ffb34dc5828ffd146e2d1a7fecd3719762e2c1d28ccb197a34c42b981e5160a33ac692825d19e2276c71f86c91bc227a47fe5023a046350a55ecf011a1334246625053941a40b65d882c295b736b45828d3719d6349446a8d5519762e2c56d4cfb93ea27cc6ca898d150629f409080ad1c65378653389d317e927a6692827d042a27944f489e305862ea45e58b450a9e33fc23e8de0970f34dc5828ffd146e2d1a7fecb051a6e33ac69282150d92370c5338c110d5a1e1438789d3040e33044f289e315c62ff483282c3103e2f2c5a24adb95b6177421b8c531a362d84326861d168a25fc6eb4adb960a34dc6758d2511aa32ec5c583a51aaa379c6f4861d08fa2d8467f8c530a9e228c5a24bf5950629f45fa506da0a22b2c83690510e162db465e8adaa0db41446ca898d16ce3dcc6478ef5197a40148368b6ca10708545c987851396081a565cb67154e1e0c7d38b6d1979355e1cd84bb186b120467f8d1b168a2e4c3f08bcb05852b16629861d16c1414669b8b0519d634944a58d551786414282ccbc516e23c64629802516c141d64f989f51ff541465a38a3520dd38f677c8a5d1c793ae66c88eb913e2414483a9059194a2b1483a90511d7227fc83e4ac59fd23f8c68f8eb913fe3dcc65e8eb7158a416475c89ff13e238fc6d68cdd20e22bcc7f6905b18692b160f285731a613296559811d1949416682c8eb913fe414483a8d3720fa3ffc0508b0519d6413c692507d82fa11dc5b68cbd1ee541d675c89f120b241d483e8ac5197a418465e89eb13da36545418c851de638e46498d5703ca15cc6984ac5a0fa41d475c89ff13e241646178c371df23dcc71c8ab3158a2b2c8418fed111a25ec7df8ca71ffa01f45c350619566384e66e8d31205736b481585729aaf38fc6d6907111363fb2841c9ed190a2a0c8418c92a0fb41d47f48fe31a3e414475c89ff13d627b44f89059185e30dc6ca8d9115062bc45758c8520fa3dcc7798cbd1c723adc64989d91aae38fc7098dad171241126abcb6319ba2e3c72e8c390eb63efc7fe883719861c445ba507d95661e0c652ccdd194a35f2815ce3f03c941d675c89ff20b230bc61b8d3719762e2c1d28ccb20ea34dc65d90511d7227fc4f590591b2a40ac65e8d3116da15cc3c181e51de641f471e502ba0a23ae44ff89ed1b222a0c6428ef91ee638e43c18c931afa40ac0f250759ffe223483a8cbd1a6215cc0f28e3f19e236b46ab8ac515963ff403e8b8712f6346a6abccbb185e2a0c5408ffd1c8d41d682c8eb913da2a0c6428ef91c72226c6494e3d9c724012828d05103ca15cc71e8eb913e241d45b18cdd20b2355c8308fed02e63fa47f18d1f13fe30bc2958d4919f632f475b894b20722e9c78c8a2919c533ee61b8aed15de3dcc5628acb158e25ec7128ca7048a33ec5c350519d7227c483a90591aae41847f681731fd23f8c68f8e3f1b5a33745938b2b209235444a59039174e414478c50619d7227fc81690609aaf41d46ab8fe91fc6347c75c89ff13e211dc7b98cbd1d6e34c44a5857303ca38fc6d68cdd164e2cac824905318a6416c62750759d7227fc69b902d20c1355e75c89f11aae41d482c8abd16c633744ff81e50ae640448038fbf13da32145418c93185e30dc07f8d4920f63dcc6988cbc93af30e428c8e5d172e2dd283dcaed15de2bac5658ac720f5401e3ad9058a02338e46989010957b189c1d28fe91fc6347c4f589ed13e230dc6ca8a83190a38fc6d68cdd15662bcc57a8b2716563bcc6a88e3919261d6c55e8fed02e602848034abd93b230bc57881c3200e39746238b971c5633cc66350759aae3ae44ff89ed13e241646178c3715da2a0c5778c8520e236b471f81e50ae634c465e8ef91ee638e45658ac719261d6c7df8e150f1631dc71280ff1a9138565768aeb182237da6abceb920b22c1469b8cbb19d62e2c69283a51996355c7ff888d02e6028480390051c723be465e8d310ae6421475c90591aae308c4ff8c2f186e38547fe8102a10b33c40f25007929628cc4ec90071e31355e69b8eb91aae34dc65d8b8b074a332c75c89eb20b230bc61b8d9515e22bac71f8dad210a3bcc5628acb20ea2b2c5628e3f1b5a) (ReplayFast.packedGroup 6 0x1fc44a586c91b8635545658d5713b62d1c5278a3702ca41bc12e8a6716da33c44e989c918221e14387820713e62b6c5b550899f4e3bd48448b4720de33ec5b65089a00a34dc698857303ca32ec5c583a519962c146758d250fe2252c6e18d5515962d1c527906f146e05945b6825d19e230443878adaa10f33ec6aa502f9a7638345f48dd0a0f7292c086843e99f70f5c25c903e95b733045fe8ae31ba2002c68b8f01187e207c21f851d168a29ac56d507793e627d483b4d57954e34dc698857303ca38fc6d68cbb17160e946658b0519d6349410a8acb1b2a401471c8ef30e86355c6ca8aa7200a38e47798d3719762e2c1d28ccb10ca33ec6784d579aae365455390051c7233ec7794d5799e2355c4f4d0030ac637fa837ca3520dd355e61b8d56a0a7168456dc66b1b412e1e5828d3719d634943f88b0315fe147483cc10d200140b651a9058a10734846ff4a0b88ce400282fccbd1df238e482f90049d730f5c25c8b42a0bf32f45b3905f1f4d32965fe8dd0a0bf32f45b38c5f154e33dc4f98ef91c7227d45fa50719a763742565cfe91fc62b2c838905f194a32f468f905d1d6e3ae453f817d1fda2e3c81c4f1b8c32363a834cd310ae6079471f8dad19ba2c9c595903494bb34c42b981e51c7e36b466e8b271656388a75ccfe91fc641c44f8905f194a32f48108cf91a3e3adc4a5821520ba370c4f789ed15963ae451a8b8f1786305c4e58b531e322dc46088cc1040e3fb407881cd15ca02b419e8f691f7e300452e4ca5a0be41c44ff89f115963ae47f48fe31b223dcc23b8ca5178641a45c790391e3634943aa8cf8a0d32c147f69031168d29de26a836f1b4141be5e1906ea0bf2c1469b8ceb1a4a32ec83889ff15962e3c82d903918ae417c7ff4f1b97862e3c4f5892913c239846dc8e931d823c6c48284c29e37021c1c486f520323c6c6eb8de3058629dc2959069133a3c72834cc3b147a08a27c8cf7f1a6a3e4283ac5b716c141c65b390711f4e32f483a8e3f1fd23f8c5b390711f4e32f48348627074a332c5658a0b14fe04747b68dad19ba412467c8b2b164e3ae468f8eb71b2a323c7798a131b8633045fe8ae720ba420c7f688d50b32364c7df863d0932408c40f9067205941d60f285731a6140a671185992059388e26a836f206940b66f48dd70bba187481a4a1393ea27cc60b4d9393ea27cc09080ad040d282e8348b6720e23e9c65e905d21063fb47f48fe31a3e3adc4a58c8f1d72282c5598bc31ede3c6451a8cf91b2634c2505cfe91fc6347c75b88d51296189c1d28ccb1b2a3db47798a0b1fd23f8c68f8b271656412480d8a12941733746d68e3f03ca15cc6984f6f9fd23f8c18b87550a423dba509ccf9190e284c2cc8de8a10741c48348acb08ee2d9c7d38cbd1fd23f8c68f8eb702fa29fc6ca8c8f1de6252c5c28dc319c540868248e12a08b27d44f98121015a081a838d069155a3fa47f19071208a16648108cbd19f231547095021a08a41c42cc8fe91fc641a456580a914fe333c5b5906d19f234944a58b8516913dfe31383a51b22352469a8f7ea08b41c48348aad1d72411465e902111aa419466e8dad1c7e07942b98d30a08b3fa47f18d1f20e241a456580a914fe3ae45b590451b5a38fc0f28573143e420c80f4a1f97862dac7ad907d20a23c6478d8de9143e114450580f70bfe1d7c6a38ee50c3a40b464e507d825e3b042ff8de91bae177430e8d46a1072b2c6678d31129602a453f8b85169141c68348acb015229fc2008ccf160a3fb467590711a4a36b44a58e3f03ca15cc6988cbd16d62e145a4506996ce41a48418fa7191e34dc582907d0b322d1a83ecb051a6e33ac692894b159636547ff847720fa3bcc5c28e22a10734dc5829069159610047ff8599168d41465b58a1317863c6a80cca2917863c62834cb051a6e33ac69288d5129635545658eb916ce41a4553811d08ee3e9c7ff8cbd16da2f0c80c8de91bae3c6c30e8a771b4141a65828d3719d6349446a8d5515963ae46ca8b6720d202a40be8c8f1ffe3bcc562905114da314c5b0836f168d41a65828d3719d634944a58d9516ce41a45828d37159610048418b6d205228d45a35083959610047ff8b051a6e33ac69288d51aaa3ae465e8b6b158a41445368c5316c20dbc5a350699f4e323c65e8ef316da2e1471150519a6e2c146758d550c3a2d8462984d5168d2b166f48dd70bba2b1252ec81f20452b2e5658a5d13e241445598cdd1b5a38fc0f28573202240144f789ed17e927965cb87111cb92b2e52e89eb1b2a3bcc71c900513d636547798e3913de27b45fa4a5da0a23ae47f48fe316ce401c8028a5d15662a9c7d38cbd1a3e417475b88d515962d9c52e8aa71f4e32f47f48fe31a3e3adc828905d1566401c8028627074a332c75c89e51136091c7f68bc31a6215cc0f28e3f19e241a46d6839b19ba33fc4fc89fb210527965b38aa71f4e32f47f48fe31a3e3adc10a86c913b6401c75c89e495972b2c7f6889b20ca33746d68e3f03ca15cc69849e388fa35024f2ca33178637844f289e3058529768289007200a36545b38a5d20ea2ab4836900f0ae6079471f8dad20f2337283acc8f1de627cc4fa8bf494bb32f452e506d955a41b2832ca3d1476379a822cb671eb63e9c5568cdc94ff36445b38b891afa29fc0f28e3f1b5a33745569044a0bb)) (q (ReplayFast.packedGroup 6 0x3d8e4e589ff200e2a9c556900511363d8c66e8dad1c7e07942b9900f20da32f471e500d9ec63374815900c9b23189c1d28ccb1b2233c47ba8fbe9c132d9c62f8b8519ed42764e58a7f13963154810909d199d42866928aad078e23a462b8ff714aa2f647e74f679aaa0c5c2908f66a13b42745a450458e860bc454c8acb208a37fc2b18d8d18222dba822c9cb090241147df509d954e2d9c62f8c551396408465e8cf71a4a252c5c24a8197d23cca81fcd550be2161481f4fef8be23fba4e5cd37160a272c5408599168d41468288de295032a046e18ce3213a42846e18a8119c542868508a81154e272c5828d3719d6349446a8cbb17160e946aa8acb16ce317c6678cf71c12272c5828d3719d6349446a8d551b4201ec5624e09968a2d1c53b8ac51c1207942b98d311691428e1498cb0a1432a045828d3719d634943648dc3168e4284671900996ce3be47d38e39201142865408d37160a2d1c6e18ce3154e34dc5828ceb1a4a1b245b38c5f1df233dc71c9005146e402a84fcef5200942765828d3719d634944e58b671f4e2e3c81c509b9b1a386a84cc4991b01382671f8a99186e38240768cfe9b4325fc4518da0a0df153c6f94bf3980e3cda540cd37160a272c84b8b469c132f7c4748e091c1a118284bcb051a6e33ac69287f11aaa2c0c57f859914ee28b452780e90a3a0e8462c8c5319662d84523908f8c3a39ba7fac77914cd41667798e38a0bf187452a897f20bd38265788aeb17be302c70449cb960a34dc6758d25129635546678fff1396421c5a39059212a2d148168b6d1691425684a8d54a0bf2f447375059960a34dc6758fff1396421c6c890591afa079471f8b4720be32ec5c583a51a4a2bc457589e113ca414c7fa908f19fe2d1466182a5046e2cbc08349cba0be3ffc69b8cbb17160e945828ceb1a4a333c5a389cb212e27945408bf3160a34dc6758d250d662d146798c57181e35c25f9ccff1c7e07942b98d3116912a0682f90971b862fd46718ef899e7293c2db908b97a2422a84bc9cb1a6e2c145a3905f1ffe33ac6aa8d2515962bbc57589e5212e41d48478ae720a62d145ff8dd100163b5c640905b18ad414e5828d3719d6355482990909397333c4e58fff19e634dc5828b4720be33ac6aa8d251b222a0471f81e520ea35f45738bf320b6315a4e5ca811c7e07942b98d3116912ae66388492a0eb2784516894b1f823c6478b8ba701f2397483a8c5299e734dc5828b4720be33ac69286c9150238fc0f28573202240268028a3702ca4022540cb051a6e33ac692905f13ca27844ff8fff19762e2c1d28acb15062bc45408aeb19e63fd467f887f198611840838c6d15721b0c7018471165e303c6745097960a34dc6758d2520be27943648cbb17160e9484b8c3720be27bc4f68fff1a6e32ec5c583a519962c146758d25042a36544c68a8314fa1acc1cd8b4517ea3be465e8d310ae607946788b8f1796272c12e906ea12f33fc71f81e50ae6404461a81c3209d2fd64f789ed1c722fd48024cf3960a33ac69289e513c232ec5c583a515962bc45758ff519e633fa84ac2a5046e40fa847cc3720be27bc4f68fff1a6e32ec5c583a519962c146758d25042a36446be81e51c7e33fc359839b168a33c45e58b8f1fcd33ce6ff8cf3198541be0568e3293cb27844f24c35a00a28ac849d0092009417e7ff8d371b862c146758b6720be424c7ff8b051a6e33ac692894b1aaa30d46ad8eb9168a2d1c8168b6d1a6e2c146758d5b168a2d1c62390911692333a61ad05f15322a9c7ff8d37160a2b2c5778aeb14fa30d4698857303ca2d1c178874320de423c5b68ae718d640bc714825719022d0c59b884b1e1a002c6c68ed91e0e387a837cfff0e860bc45278d371a6215cc0f28e3f153232ec5c583a5160a33ac6aa8d2515de2bac63d8dff16a22f7c2b18d7119fe3b5c62b878117b2102456c8e6f1b4e3f045b650939f4e32f4849908716da416467150939a6e2d9c7d38cbd160a33ac6aa8acb168e2a6c17890931a6e2c146758d25129641bc6aa509396da2b9c8498bf318ae295c62987b11e1a002c6c68c1116dd424e5b38c8f1f4e34dc6e18cbb159636545418a811c923bcc63a8dd117fa284c6605059988e2c1469b8ceb1a4a252c6aa8a2920b23c5c5a280f9054a314a848ca4f160a34dc6758d250fe22c0c57f8a2d18b232cc41f8bd31e5a14743a487db074239bc6d1508f949e34dc65d8b8b074a332c5828ceb1a4a252c6aa8fc1146a41645a2848119e22e1e3778b86a11b2f545278409211719ac7374cfb97262b6e4648d52986b333c5a48fff0e86417c1788d37160a33ac692894b168e35545b38cbd20de2a9c62f8cf713ea27cc54c8acb1b22333c5778aeb14fa40ec6708ae5186a07946be902f18d62ff412b8e291ba232040058b431b1a3b644258f071c3d40ee5828d3719d6349409b8b0315fe282c81d49c998ca37426d3cc6b1bfd30d65538b6718be32f467b8a991ffe34dc65d8b8b074a332c5828ceb1a4a08545658e3f1b5a364c6788c111b0230d454c8a7d185212ec0638da6986b30dc1cd8c349aaf2f7c0708c7aa1131dcc800505f9ffe417c5828d3719d634944a58d551b2a26345b3908920be2c1469b8ceb1a4a252c6aa8d571d722d1c8378b6c9aaf34dc82f8d310ae6079465d8b8b074a332c5828ceb1a4a) (ReplayFast.packedGroup 6 0x40264e58d7321421bbc6c8882714fe1b24617909d16ce2c147d38f7320122acc7bf890b20ea27944e58ab31fee2bb45778119073638941228d051c2941d67f68ceb20ea355250fca1f1b86338a507cc171981359e84e89cb14fe189c1d28ccb1b2a3db47798f63206d42868508fe91fc6272c6b38cbd213233e26b3c9cb213a3dcc8288d66a1434284507500d8c7a364250fd09d1396333c7b99051169135ce7f48fe31a3e42744e58a7f16ce333c6b98a1f1396403481889d320a2370c67149d3a13a3dcc6e18ce2a06340345a48cce943f3adc65e8fa7169227847f48fe31a3e340c7ab8a35149e3b1450f812f05d6124477580e90a3a0e847528d47148e16dc74a4a1f93c2340c2688a35215e3c5c5d380f91cc2349c2db8b23189d3e362db89e117522e9c7c68e609d8b340c51a8bcd1d823b0c8578f1701d22e9441a8ec4a01b35cc84e89cb14fe2d9c582900d13963fa47f18d1f143e40c4828905d1b86427455990150fe209f44a58a7f146a293c56589d3200a2b145e190191e263d445b88c47039a03c46108b8120d23da451f89f913f628ec60b8cc117c22b94644904d08e204046728c370d6612047fb90ad1b2133967008ce504163104666843f187e3622806cfed19d641746aa8cbd20ea3e9a7f3c4671f0d274e4e5909d143e2acc80a86c914fe28d452789db13a637844fc8f62a0a32acc82850319fd23f8c68f8a1f1566085436489cb14fe42745658b67197a3d6c7d3900913da27bc4f089e51fee275c8188c37073636445c78bc31fcd40c61788ab3160a2bc45778aeb198635fc41b8d1908e23b5c6408e54943f1fc44a589cb14fe28d4527909d179a189c1d28ccb1b2a2d9c7b68f73197a3d8c81b8f171e3203a47798ba5106a323c4f08e669ec707343e190689ae73fa47f18d731ec6287c8504d739a4a33e2850cdc31566272c8508ce320a33d6c70950a19692333a50fcfe91fc6272c6b38cf9213331548104d67939629fc84e8b67197a3e9c5148fe91fc633e44a5905b1acd319e6338f049acf355462b8b2318a62f0c5b8501793f2384a80acd95131a3bd480889f12029371e5b38ef91f4e38e461a4f639fd23f8c84e89cb0c4e0e946658f6d1ee632f48108cf8941f42746e18ce31ee5275e5798cdd13ad340e26881cd0f86340a84ec9cb14fe42746238a0f1ec6166451a8a4f139627fc8038aa715963fa47f18b6718be333c6e3900515323f3c7ab90171ace32f409782eb19ee3bac83e851d186e3a94233810d19c23644572863d21313d8e507909d139629fc7b18fe91fc6287c7f48fe3188e33e446a894b139627fc803889b200a0fa46c887ab155a31548508cdd204236b465e8d7320a1287e6928cf89ec7272c53f909d141e3d8c61e8c4713fe3fa47f18cf918aa408450f4f639ec6283e84e89cb14fe283c81889cb14fe4274507900d146a429c7f48fe31a3e293c6238aa716ce317c6ad8e3d038640b42688f57202e359c6bd8cbd025e3df45e28cf71646208c6938ea5107e36f2816c94b1e323c5c5d48bc501f239bc7b450a7941e311c55389cb16ce317c58290a71fd23f8c68f8a35149e311c5568d5b05e21d0c8168b3509a2359c6bd812f05d63bac819851ca14f3fb4675905d1a4a32f44a590a719ed2cd651a8a4f188e272c5658fe916062bfc4a587f11e323c5c074851d17522f1453a8f691af6314c7778e6f166a32e4204810d1fee3644822c39b1afd40b65828ceb1a4a35545a2894b205940ce41f8ea4a01b272c53f909d141e27fc803900502ca4032507cb05141e2d1c7f64a0f9396283c5148e3c941f311c7f48fe31ab633e46928b4512962f1478c509d939627fc8038aa714fe3fa47f18b6718be42745078c3d0eaa16646e390051f9e3d5c80b8cbd19ee359c819907c941f272c53f909d149e3fa47f18d1f155a2b2c5079045104e070c7bf90311c1242a42688b5117be35c47fb8c4f17b2073474a8bc3092242ba822ca35149e3fa47f18d1f154e2d9c62f8ccf160a41147049030a08b13446928f57202e33ac65e8fed19ee2f0c857812f05d64294775851d1d4a20fc2338d7b19c22b948224a0f939642744ff9007200a05948064d6793963fa47f18f57154e2d9c62f9017197a33dc81b8e3c9f9f16643aa8a35149e3fa47f18d1f1396252c46a87f11e323c5c0748ba914ea3f3c6b38cbd204a41a26b3ca4f146a1d544a58f1917523f3c2cc87f101d23c5c53a8ba511aa2f345b38c5f1eb633dc73689f5206e3d947a380731ccd371e2cc8755149e2a9c7f48fe316ce317c4ed89d31eae405c65e8cf71b8e3ca46b38b8493a728d45e686c912961fc45338f191e2e03a44e98ba51772283c53a859f1cce3c7479c8894a15f134451a8f1916e207346815031978640c2704cfe91fc6347c4e58e3d05e2252c54e8a351b862a9c4e58acb1c1232f45e1901916e2073407890691ed227e44fd8c1719822b9485784251b6a048462450af9b22120485550ad91922dea855c63d1b0142a61788743153a2bbc5758f331e3e1b0c76b8ff99c5232047fc50a7a06e38f2852c1cd0f86351a806c9cb13fe401c8028aa7155a403453f4ac59fd22c0c57f8211018e3dfc6c886b720f63e1a84ecfe91fc6427467c4e3d9b862a9c5b38c5f199e2d24671900fa0da33da50fccbd143e40ce4ff8aad139640cc07688e91fed))) (q (q (ReplayFast.packedGroup 6 0x33da82ccfe91fc6417484c8cf9149e28b435b9059087d41ae5778aeb078e2c843c04dc7939618f46c98d909fcb04847f250098fe204dc84e900b15ce3fa47f18d1f13962b2c8048f731b8632f482e90991fda338c54d82f119f2293c6358ac5001636346088b6e958b28b465e909d15963fa45818aff1ba22ed45fe8bf7170233044578fe71b39350e31e8d42a0b33fa45818aff021a3e1a635ca2d1fd22c0c57f8c470c920f5c25c851d208220fc7c35009a016272c8048cbd20ba3fb484e8eb9153227fc5738acb15de2bac1788743205e31ac12b8c8116862cdc786800b1b1a30445b7500993962d9c62f8cf713e627d48368e3d201241640055009a0162a644ff909d15ce2b2c58290090fe242748058ae71596333c6e38ac4a01333ac7f682f11d721d0c7868dd118d62cdc8044bf590963c1a82ccd8d139641b48058a99213a2b9c5658ccf1b26364424c8b6f0c7a284c670500997d635c45a14c358e86369a6e3cfe916062c1457f8c47210e3fbc7f68b45168e293c516851d107e3fc280acbff16892b166e88bfd182e3382805c9cb207a402c562889b200940f671c9007207a3be44f8906119792b164e58ac515662a9c80a900520163fa47f18d1f16ce276c6e386c912d63adc65e8fa712522e3c7494dc793962b146e39051143e2acc5538dc319c6272c80a9005145630d48044dc7958a2a9c6678cbd1b8e2d22562c9cb207a40148058fe91fc6347c84e8acb16ce317c6678aed15d62b144e5903d200a276c7f48fe31a3e41644e5903d17ea401282ccf7320b2370c6714ac589a234947ab8eb7197a3dcc67b8aad19f228dc5278ac50caa1afc7638ec3010e41ac6c88b6b0a3a30fc752883f08ce35ec6708bff15c640944e58c370a9e375c23e8ff6a04b3fbc6e89025149e2a74556909d13962b2c2bf887f205e41345a88bdf1e4e3fdc627847d06de404a812d0251be52dae26a8b6aa0272f6464e4b6b86de351a562c9db13963ca471e506b93ea27cc7fd504da13a2b2c6678f330d1e37445fe8de1942633827c8c627074a3e425fac9cb207a2fd44ed86c91396378471e4bf58d92276c4e58b6718be33dc7948e3c9bc3272c65e90171456378282cc9cb207a40146ca8b671ee632f475b86c920b23ca47ce4f7f89aa41de1d080e8a02f2ab480b500b9396402c83b8ab3154e40547bf9004a0ef272c81e900520163fa47f1816520ee33e484c8cbca0ef2d9c62f907719ed402e8058fe91fc6347c5fa904d201541ce1eb84b91aa1402e4e5903d200a402c5b38c5f160a276c83989cb207a40147f48fe31a3e42745658b6718be333c83584d11a4a3adc65e8f7319ee27fc75c8a9d0e862b1467c86550d7e28dc5278ec30a3a2dac8098d911d4a20fc2338d7b19c212045718da6a0e73fb4675905d1a4a32f43648f7319ee3ca471e500b9396402c5598aa7202a40147bf900b1fd23f8c68f907317e93dfe6178aa71566272c5b38b0513b6070c0b2824701fe36447bf90451fd23f8c8498119154e2acc4e58fe91fc6275c65e909919f1424e6928cf8a08b3fb4675905d1a4a32f48278fa693af272c5658b671eb63e9c4eb89e5208a3fda5facaa716ce3adc65e8fa71df22fd2839d00b209b272c5598aa7202a4014364904d20a2287c83990932011413655386c9199e32f46e38b48a0e7370c5158ce2984327ec830500ba016272c81e90051fd23f8c5b38c5f20ee33dc65e909902ca33e283bc9cb207a41dc802500b939640f48028b6718be2c1480589cb207a40147f48fe31a3e42745b38c5f199e41ac2688d251d6e33e465e8f7319ee2dac8098d9118422b8c8398ce0a0173fb4675905d1a4a32f43648cf7168e28dc805507197fa41c2610c743153a27fc623909d15962bbc575902f1b4e095c24087811af62c843358c4ea02727d44f98ffa96d727d44f989cb10ca3fec6c8506b9fd23f8c4e5903d200a36545b386c920d61b247f48fe3139640f48028aad13fe2b145b58cbd213233e451b89db2026384a835cf731b8632f484c8cf9146e424c647906b1de52b164e5903d200a2b144ed8f28958b272c71e503d9b2a38e481e9006a04b33bc0054fcfa08a33fa6b3cba51746399a82ccd9513d6416461a49d397b23a5282acd2520aa315a6b9caf315ea38a284ed09d139629fc7f48fe316ce347c6b989d31ae642744e58a7f16ce252c46a8d67146a1d542cc8f191f9e2e9c81c8fa7197a409483049d39d6e32f47d389291fd23f8c68f8eb7203e3d5c66789d3125227842488b8f1d25274e70a8b48a06336e40434e1593c228a478c8f1717522e9c07c8db91cbe351c83aca551ced359e6b98d67171e40e26b3c9cb1fd23f8c84e8b671f4e32f484c8cf8a01336544c68ef513b6378250fc9f920c135ce7f48fe31a3e42744e58a7f16ce2bb45828aef1ae630bc50f8d251d6e33ac65e8fed1df23e9c7b98e39156633e441381651efe401448581191c4a1bb463e8eb7197a3be471c8165200a340c52789e109a22bbc57581c31902313c7c690af171e42867608e60943f287c4e58d73214205944138a7f146a293c4a58c2f1fd23f8c68f9009197a41747f68d6713e23d8c78c8f171f1a03e48344d67997a252c84e89cb159636544c68b6715da2bbc6478ef5200a359c5598f7f1b86242c08c8e2502c631c483089f913f62a6c70f8ae5141d) (ReplayFast.packedGroup 6 0x10e45f950b3915e36727cec0e700de3e72858cef311da323a79ccb211d05339e0548ce69e3b2cac5938d51215336bc69c8b2d1a3e33b2810c37720423d42717ce2f176e2f6c65c8b1f0bae00a471b4e098c4e0e94665903319ba2ad455b8d4f1f2a2cd466885729f2b3e544de8c96a0673d5465e8d3119a215ca59acc5f1ab627c44f58d3119ba32f45598cf69efb3c547648f309a03342c6804d5b9ab633744fb8d31205b32f47ac4d5b955a32fc7d350ada14e3f1c5588aaf2159429e5558aa9215b3e545aa4ce5895a357c6958f709eb33d6462f49d79fe2337464a8c5ca09b05b47434ff99536126431e8c6798ce366a562cbfd15893ae608e8eb898a313446284a13930a2a1c6518e369a5313446944b338e8610045404ac5958a3d726c9cf05158b0b5477f4a8196de307454089a89c7b30dc3a88d5716e9424e24c8bfd0c7a30727dac39b1f693ae65fe8d8aa0db2a745ef88e91e65378662780251af5371e23c84051c69404e24c8b6ea137426c0054c4d963e175c6264f1193d6347483d4f21953a0f1c5908ae11e4136ae6ba8e509f033e046ca4d8398be3e0477b507b992a35825d8cc8d1df5366658d8b151d052b2e4b68e349b4f05ac693509f97723d42680ccaf1a01380e70082d71c05365677b8b68a0431a9478a4f959f2a325a803cd1d1b52318462f8c8d196a3bda630cf9518c13fc664a8f769fd33fa45818aff021a3fc284ec9cb213a27fc80390211396365484f8a9d13fe32f469b8d310ae6079471f8cbb17160e946658dc3160a33ac7f48fe31a3e3adc4e58c1913e627d440780e716da3ffc8438743168e305c7f28cc119e22b8c432902f1b4e095c1cd848120d633fc5a2908d18ad427e7798e390d024012803d0070d02401284ec9cb1b2a2d9c84e89cb1b2a26344f5851b213d42767798e39191e3abe2f29004941f1a044e5502193962d9c62f8ef919ee38e428d9004a0171dcc804ca531e59272e4e590091b86402c8109051143e30845075021a01640245538b67199e32f47d389ed13de305c670500ba0162a6c4e590211b223abc8048ab3213a2b9c5748acb160a2f845fe863d1b322dba810d0091396408450f8c211fc936664d481b71b4a31d45908d751d1140865b38cbd20122a9c7d389ed13de3f9282ccedd1e93285c7a44eafa016272c75784991b213abe4e58eaf20163fa47f18d1f1d6e1fc48049051185e370c32e8f9120b2338a757cccf16922d9c8048aa7197a3e9c757892913c23d6c8108a4f185e402c4e5865d1f221adc6cc85e711de3b0c7758b6b1d2617fc6588bb10e8239cc6a34d99945a3d6c5278f7f1b3241ec69e4eaf999e2d248108c2f2016272c7f48b03160a2bfc51682f10cba3fb47c88ceb0d6e34943f8907b1fe1408680589cb20423fa47f189cb1d5e426467c4eafa0122a9c5b38cbd1f4e27b44f78fe4a04312646c84fef94a63e2a7c3cfe916062bfc3058f86a0133fa47f189cb20123fbc7b98cbd20ba42648108fed0b3233e2810cfef1ee6370c6ca8b672042272c8048fef1ee632f484c8fe91fc633e44138f910dde364484e900b15ce2b2c31e8eaf001636346c14eafa0162a6c565900b213a2b9c8048c2f13963fbc7b98cbd21323fa47f18cf90dde36444138f9116062ff431e8dd11aea2dbc6c0869701f631dc7578f111b55408666090211de6323c4f689ef182d40864fa89f3182d3fbe4e590091fde16648058a99185e42745738acb1fd23f8c5b38c5f199e33e462a9021197a33dc809800b1b1a2dbc6e38de0a027402461789cb1fde16647f48fe319f2315481090129fdf402c8048c2f213a2b9c7f48fe31a3e272c5658b6718be2c145778aeb1fde370c8058a99201230bc84e8ae713962b2c7f48fe3026e41b465e905d2132405c7f68eb92126384c67c8e3d001636345b7863d182e330271ecdc313962b1471e506da0162a648048c2f213a2b9c4e58acb16ce317c6678cf720da364c6c88b33001636345b7863d14263382599c9cb1b2241b48058a99213a2b9c5748acb199e2c145098ce117c22ff431e8dd11aea2dbc5a18b331b493fbe6928eb719d632f47f68cf71d7233e44138fef1f2237440058d3b0e863b5c2498ff89c272ab44fd8e12a127272c7f48fe31b221bbc67c5009a13a402c5738fe91fc6347c5658b6718be333c8048eb7197a3dcc67b8a992126402c7f48fe31a3e402475b8cbd16ce317c67b89cb209a27d44f98fe4a09b12646c85093a12641340058d8d16de18f45098ce0a12727d44f989cb1fca3642826d00b153242745738ae91596333c5828a1319c22f845fe863d1aea41345b750459fd22c0c57f810d1f0d40966c78a6f19353fbe84e8ccf17fa284c670500993963fa47f18d1f20123fbc31383a519963db47b98cbd20ba426467c90691b86338a834ca4f0fe23fa45818aff145a3dfc834861d1f123bbc5eb8cb89fdf3fbc0058acb20162a64812909d15ce36346088b6e9fdf40944e58e3d1b8640243f88137213a402c5738fe91fc6347c5b38c5f16062bfc809905d213241b467c8cf7149e28b45628f7f188e3fbc28e8eef197220fc523908f1ed1404e8058b6718be333c65e8cf72026284c6705013953242745738ae915962c145f08bfd1b8e35d45b7904d96862c846d25025939638f480587f10cba12647c88d9120b232f45b38c5f1b26)) (q (ReplayFast.packedGroup 6 0x35f45c2812f1d823a842ff90f9170a1e4c77282eb1dd604bc5e18b91045a2b945f08e3f1b5a33745968daf1c823bc454d8c190c4e0e94665833d2192366c5468a8b056634d40568cf121d228a45128d3f214a1adc41380e8a1d32c2487b90d321d23c1287ccf1d21aa428c60990c91b35340652d8a591c822c045928d00a0fb12640568cf0a1d32f947a14b09986e12ec16187e11a3543265f08cdd165a2be457989a9002631f463f90c91ebe2c7c5f2878116122a1a864c01318fe1a5c6b687bb194205b40568fbe9adf33146784c91965a0a2c6488cc5163e35ba72acbfd15d22f8434b80131ebe31fc6b687bb1e09428e24c80ad1f7d304e60982b31a6a14ac14990a31182187469181271a15439e8738d1d2195372e5a88f32a1df433478c50f19f6234e2653cf4d00e1435618b85211a1543b6527859901d1428e29590a2a18f010c879d0f31351439e68e8ff1015a3efc49389c1193243147ca8b5521863e045d890e51b3e439c4078fc3191a32d2873d0c3138232648628f9516aa34747f880ad1f7e3e044938bb121ca367c5c88b63136e26d464a812f21ce430c4e08c99218a3e545aa8d1d1fe202b47df8f81124e2ec48728d9f192a2e440978a9918062d8c4db89b508023a8c64a87931dca0bac775812f1786430c5728c1119ba314441190c717f2300465684f1058630dc87690d512f6329c3b890f121de2f844d48c711b32434a877cd9b18260acc8778dcaa18f2b945f08c11218e208c248812f15ca2f846088c7f1caa004c52f8e9b219243542ee90e91b36304c1598dcb1a920bec295907ca1932b948648b4ca18f35e47808f0500522a2c24c8d9b1352366474350e79d4632543c98ee51786430c5728a99180630448738823192a1e4c772812f17862b945f08c1119ba435487890e31352004c6388d9918fe438465684f1058630dc4bd8ca70ee2434a873d0e7018e438c4d4801318fe438465684f1058630dc8638be90e863cca863cae521c6004c6828be11352366460e8da5151e190c6fb50e7992a1e4c77282eb1dd604bc5e190c315ca33745a68d2518a234e48758ced21ce438c0098c7f21c2431c6568c0109e243b416150f795ca328c63f90d300262a346cd50f5813a0a4c6e550f39b323692791c69f18fe3c8c74150f1876643a4877c2931a9143b661b8ae517c233745a68d2509a2314469c90eb19da439c68f8d511af62c840e58f43194e1dc486950eb96022e0a874c12f185e0ecc83e8d4905f602746e550e7945230bc1d98cf91a92293c8529062a1cb2a6405490d8a1c72a6c5b750e182ce2fe46c950df99de37d286ecbfd17c22b9c7ae8c1d18fe21fc86dd0b31c9532565c28c951ac14366573857917fa424c80981670d2e06dc7558c751e16365a861d0c31c7e36b470490c30c4e0e946658cd11c7e36b42b98b35136a1e1463050d796f635766ae875ea1ab0c5c2908d46a187270464c90c51f2a430c6a750d3882637d469590d180523932867cd171af22a1c0148edea19b04bc1758f3d1441432e6468caaa1932f8485f90c79af22e0a79cc69f1e723952862cd1d1b05430e4da90c10f0a318272ac69f18fe366472a4e079c0e383c2c48aa4a18334746c150bf8d3e31fc6cc8e8916423a0c859ca171e4542f634b8f5f1ad942e654e800b0d1e3634799857f16dd3c7e694894b18a63f046254f21953a300c1e38f211e923c7a628cc511b8232ec66e8dad1c7e34746468caa98a3370465d8cdd1b5a38fc64c89c118a22ca468e8da9191a32d477b8c5f1f2a353c5aa8ceb1a4a02b43c28fbf18c22a6c2bc849921722a9c50084531b2a249c77d8ae51b3606dc63a90bb217942e66e08cbb19ba36b471f89c1193234746468cb51dee317c7ca8b551a9e2ca46758d25015a3efc6d4878518c215e454d894b1e22358485c8b69170a285c6cf90b315ce02a458f804320261a5c4d48013124e35b47998c7f17622fa46bc4c519b8232ec66e8dad1c7e32644e08c51217e35444a58d1d1b52323465a8ef718be3e546a78b55015a1e147df8c61153615e424c90c1154e28042298d95124e3bec5728c8b1b3641044d48013179631fc8618d510fe2252c5278a2d19e6313c62983a10b421d246258c3f216e367a861d0c317c22ba46cc8b46a187367c7e1905b189e28a45b88c52a18336b471f89c119323bdc62f8f9516aa34746d48d4f0f0a31842bc8a9b12963c446b08b69170a367c57380a920261a5c0db8eab18ea249c5d88bfd2126365c0b38f0aa17f347c1cb50bd9b3e3f0c82d8b60a1772b9408e8bfd1ae942e66d68e3f1382326477b8c5f1f2a2d5468e8da91a9e1e1463085791536252c7888d6116d22e146cf8ae70152404c34b81b71b1a3d0463a90b31aea010c5f48f1ea16f2ff454350b39b5a38fc4e08c991dee317c7ca8b551a3a36a46a7878518c215e454d894b1e2235845b48b851806367c57380a9202626a47418be1124e2ec2628cdc1197633746d68e3f1382326468e8c8d196a3bdc62f8f9516aa353c6d48b2114be3014592878518c22a6c628894b015a3efc2bc84992166114c4938efb17c22b946d28d9aa167270464c8ef718be3e545aa857915362c846028b251e2235845b48b85078e367c57380a9202626a46d28bf11e6534f65168d510fe2388c266851d1936293452583a11a792eee5dd90b2a16b) (q (ReplayFast.packedGroup 6 0x386c3dd8b15163e3b4c00950a1a1423c4a875cfc31e26252c2488d511d2624a48784e5588a62b941168a9b0932366c4d48be115d2366472a50f1a1d643c287bcc05164243ca632c11d0b26319269cd0eb19da34e286cce2f1a3a2a9c6ca8c8d1969397e54d8ae9023a43cc70d4f3197a63cc2803c785200d38be71790c59c1236b471f89c11932353c8628f949ea3294c73350e590fe054c7414c959452427a632cae717ee31945b74e2f9c5e325431383a5199633442b990e518ba34c45a450e599ba3ddc6988b48a0fb126483e50c3930a229c7434f1d96d232fc67b4e2f992a275c68e8e3f136a189c1d28ccb19a215cc59a8e2f1e3a09f44a590c321ca3c7464a90c313ae34744da8627074a332c6688573166a38bc4a58aad18ba34c465e80ad19e23d4460c8e5f153634c486c892719c13d4631383a5199632544eb8d1d1e3a02b46788499153626d46688573166a38bc2bc8b911a6232f462e8cb5165a2c9c5568e3f1296249c6708d3f15ca35f45e18a29170a3d445b88cf7193e314c5b490e12072416c4f290f7189e33fc1cd90a8a1cb337451f8a3b1eee3db46988ce5196a2a640568cf121ca2a646018cb50ae634c44a58c19015235f45e18a291ea2327c4938ce117c22b9485f90e0a1cb249c6708ae521ca404c6be89a900262f0c514906d18fe33fc870800f193e2dec0ef8f509a7f2f8424c8a9b0af22ba45738e551b362a345458f5d21a70d146518c7f082642cc7258b1f0c8635b4864c16d1989418e5278a2d20c5398e1d98e249cbf35f44768b851f75430e31383a5199633442b98b35136a1e14630507b904641ea7faca2b01fe3fd264acdad1c7e34748658dad1c7e430468e8f1d136a1e14630894b192a3c4468e8ff1015a3efc4e08c9921823e545aa8f8121ca249c5d84c95992a367a87ccf111a3a3e040548c951b3d3c7678e8627074a332c4da8cd10ae643e48618f111c7e36b459a8e2e9e3b38246d68e3f138232648628d979f2a353a861d0f90c4e0e946658cd10ae627ac6b090c31b2e3c446988b4913e233745968b4d1c823bc46578b271aa2189c1d28ccb19a215cc69889d7172a277c6728f1d1536189c1d28ccb13e22d3466e8cd10ae634c46728b2d1c823bc46578b271aa238fc4eb8b9513be2e744db806f12523a4c72f8927015a12442268ce119e2398c57284991afa43246cd8a8b05663d7469a8ca30a56434c6eb8b6b1a7d3c7678e90a5165a27c45a68e411de232bc5938d51172a277c60c817d1afa3b9469f50a5a14a0bc454d8b2d15ce438c72a892719c142966be88ed1dca34fa6cbd0f91b5a38fc7884c6598ca365a731ca29178628e45b89019213e342c2db8a631cc63d2c5d94ee5945227c45278ee5025e0bac24890a51dd63a4c2db81c320ee342a772ca2917862dc47729018a1f3189c1d28ccb19a215cc87c90e71eee34c45a450e7a1ce38fc6d690f90c4e0e946658cd10ae6337462e8d3116913fae52786ef1fd53c865f08ae51e413b960e68d0aa1f343e44da90e71c7e36b431383a5199633442b98b351c5e275c8618ee521f226d48738e3f1b5a189c1d28ccb19a215cc59a8e2f1b5e39048618a5914b63db46808ef1195e342c31383a51996437431383a5199633442b98a99180634c47bb85791642249c6708be115ca369480950dd815a33c2772ccdd155a2bcc57a8c5d16d234c465e8cf7172233947728ae715d2189c1d28ccb1c7e36b466e8c5d19a215cc6988ce5165a2a6c49390dd19c13b966be8bc3101e2e143c98927015a3b946708cf115ca2c246d68daf1c8233745968b270c4e0e946658cd10ae634c462e8b85124e33840978ae51d8217fc750880f1de232bc86a8a9b2146304c8648e1a96133c7458480c71bfa2ae487150dda1ba39545458e1a99cb08b44938ce0a1f326d48738e3f1b5a189c1d28ccb19a215cc59a8e2f21f233942b98f771a622d22672ccdd18ba15cc6988b489c5f189c1d28ccb214e3db466e8ab5156e35767ca8b54a0eb187483a507d9b3643460098c7118fe32840b690d0a1a730dc4bd90d30ee2346a87ccc1921ce38fc6d68daf0c4e0e946658cd10ae6430c87c8f771eda34c455f84011a0241f4572892719c141f631383a51996430c71f8dad1b5e390c69c907d17223db46018cd10ae634c47bb8a5b14b228ec51f8a9b14f239047788caf1a162c844938ce117c208b46d28f431b361a1c12b8a8d056634d4615852b0f0230940568cf121a60a2c61b8cff20ca357471750f9a186439c71f8dad0c4e0e946658cd10ae633745568b691a6232f467b8e3f1b5a189c1d28ccb19a215cc66e8d3118ba249c670822d15ca36bc5968e411de232bc5938d51153630644eb90f91c7e36b466e8b2d1b5e39047788c1902fa3c746728a2d1a7d339671f8dad153633745968ae5045a39545748be11b5e39047788d1f19da317465a8627074a332c668857319ca2ea45de8c9f02ce3d7434f8ca318fe104c8598e83144a21fc58f86431b3632e469f8a8d05660d542cc8d350d6e329c61f810d1add329e653843e99cb38fc6d68a9b19ba2cb4572822d1caa2e4468f8ced0c4e0e946658cd10ae62cd46d790a31b362a3454582b31eba34d434f8345194614ac1498c7d0826271c0568cf119ca324461b8cff08fa379c07b844d0ebe3a747488ee51c5e0b0c3f08c30a1f3) (ReplayFast.packedGroup 6 0x2f4c3b99008944306448044b7599762d5c8034b3582a2406287ccaf915e62a6c3c0507b99da347c65b8c6f1a9235f44598ac29a9331344a58b2b164e2f0483f4c6f989a252c62e8b2b164e33845b68bc320fd2a0624c8af715e62adc55a8a810af20a2c6374a8197ba20dc1458cc29763317c5598aad208531366768b2b164e354468f4f8f94962f4c7c74b5f99da41245958b27187e169c8208cf917a6292c7964c6fa00e351465d8c6f058a3bba831c82720c531be57b8af318de330a552ca27058e2eea68ccbff0c923742766cecd1a322a946614c619b8a31827d4cc5f21c232d477b5011a02240126d4cafb19763bba7c0cd7719d6160a788cf111a3a3e02754c9c119322d547ca8d1d1b0531967ff8fed1b8231947df8b050dde2d1a632d05d197a40f45b38c2f137a3e9c7b989cb185e424c2f29004a127272c60c8b0314fa2b8c31e8a9b21262dbc63286971d52306a4dec9cb18322b8c5fe8be1154e427431e8a9916de06dc63a8d7521ee2d0a7f1cae317fa3ccc3478d74997336bc6a2900715fe32e2676c39719da2c046d78fe3200e3bbc6a24ced9b5e3f8c8038ced1a893dd65598d69155a3e5a5a6c98d1ad3370c6b44daf9b5e36b471f8b4d1fe33dd47f84efd937626dc4b689bd1df9435e4e08c991b2d28fe5b284fc9ee33b8405d4d39858a12b4562816d1a1131465f18b1f1db9434e4f789f51ec33d847ac50e1991a33446be507d9bf621c46fa4e41971a3bb47e2cafb18b129b62388e02a0af295482b4da794aa298c79d4de189a237846bd8b231b4d427e514909f1959318e6318efea0632e3c4f083e911ee24a48188a6c96f32a6c23b82f11c3d2b365278a350dde42bc68182eb1dd61472563c4991536404c5638d9aa1272a6c08e9092a0ff28d45b8907f1e313afe5e1894b14522e147798c8f11da416c5b89034a163203c8584b3395322b9459949bf953604745738ae9156626fc76e8ae11d7e002c0db8e1f159a2de41eb84b91ca526fe08e8b21008635443d883d708e226fc5bc4bb997723f124ebc9db11361b6c5334ce792b63a0a78eccb51b29356e0f58aa4937f2d647145007a00e2cac4df8cdd13f6189c1d28ccb206627c466885731ab634c465e90ad1e3a339c630845313ae34747bb8b291c823384056907d19e139064df90070c4e0e946658b2b19ba249c81950bd953612647104ce7a00e2cac4df8cdd0c4e0e946658785206540865dc90209e3b30444df8627074a332c8038b2b19ba40cc668857313ee27c478e8c0313f6356c6988cbd215a275c68e8f7716521e1449380ad18c233846788a991a962d244df90070c4e0e946658b2b19ba40cc4f88cd10ae6356c4fd878518c23ddc698892719c22b945f089f71e3a2a644eb8d1d015a33c46088c03197a42b465a8b291832339c2008d7d1452126485e8a8d1c82252c84f8c9f21a64382720d007137e275c31383a519962cac66e90331a3a38fc4fd89f119a215cc6ad8d31197a42b43c28c61165227dc78e8c03015a33c46088a991eee249c67090bd056634d45458a8d09322b944e38daf1c8231447ab8d390a563dc451d8a3f01da435c8324d4b95ca42f48098a8b21a13dc667f828b1ee232840b68d4a9ee331fc859904ca18b416400549bfa00e26fc6d68e3f138232648628a011ee2353c7ca8d1d12da36a47d489ed16be38d27b8cdad1c7e431480390c11a3a270464c8f9516aa26d43c28c6108a63fc45948927015a38bc7df907d95ca15e454d849920fa42f46cd87bb17de26a40db8f7100523132717cc8d1df543166d68e3f1a3a432c86289c5138e30448038dad1c7e3c4468e8f81218226d47178c611532300c4e08c991f2a2d547f88a611652314449380ad17623efc5f08ae5093242f45458a811b5a38fc4e08c9921823e545aa8f111a3a3e046018a99217a0acc6a48a8b151a34fc6cf907b14522f3424c8ae51fe2277c5ce89b7136a306420090f9025e0bac2488ec91d3a2cd45ba828b1d463fc45a68d4714aa288450b904d21c23284656816d09e243d45c14a81a026431c540504d97c21a7c6518e8308262c7c8268cc4966b3a447368e0988123e0a85ec49915ca2f8483e8d9b0f7642f2717c7852189401e8038e2f1c7e38246d64e2f9c5e2abc55890071a9e3e5468e8d82a00f38bc5578ab11566314431383a5199626d46688573200e38fc6d689d7166a33747ca8b550f0a3184680894b04fa32bc52d8c531eee296451d8a3f0932271c6088a9b08a6332c66885731a622d2465a8dad1b5e249c6708ae51caa43cc6cd8d7d189e1a5c4d4801314522f0c7568c6d18fe34148708c9f213e40840ef90f116f63bc2657c0ad19e13bc67da8cfe9a03296c52c8e3f1b5a36bc7208ccb1a023bc46578d0b1cbe304422985731a623ddc24c90f3124e338272fc0ad19e143ce5908c0515362f8457290f31b353ae628c839b023237dc6908dfca1b330345b250079a3a432c7178d1d191a401c5588aaf21823e545aa90d91452289c6cf8eb91df543668038e2f1a3a436464689d71b5a31444938efb1cbe2ac455790c11f2a2d541168ae517c22a6c68e8c8d196a2e542298ff1169a277c50084991b361a5c4d4801321ee3ab46368c7f1a0a43846568e551b3e2ee41bb90eb1f6a2dd43888fc32141397e0568d0e9d7308b45728be11536114c08e8eb91cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bb280ecc4d0fe2198480e4b758ece169c6c44a819eea2adc55a896d1b533d4c6a74caf99da412467c8ced200e32ec2c18caf1dda36a455b8a81197a2ec477e8ab5192e353c5ba8d1f189a1fc45278c5d145a32dc21f86ef16ae293c6268b6316562c9c1aa8f8f1f16410424086b31b6d31765408b4918b932de6768a4f1976347c6268b2b164e0e845ab8c5306aa313c5eb8f2c995f33b45408da9200e347c62e8b2b164e388c2cc8b49145a31343f88cbb0a3a292c5ab4da9950232ec80385831b5233b45958b271976401c68f90db208232bc55b8a81197a2ec477e8ab5192e2d545ba8c4d129632dc62e848115862d2457b8ce1180231cc60c817d1afa420480c4da99dda33b465d8d1f1a8a31343f8858318ba2cac5938b49149e16645168da91efe32cc6298a47189e18747c450db907e2d5a5afc17d1ba132be0868b56950332ec8038b5719da32ec698857319a22a046578cf5200e412467c8b75186e347c6a28c4d04fa160c5958b2714962f6c7778b11158626947c78f2d16be410423384811dda436c680896ca1b7370c55b8ab51cfe2d5434f8f9521b62ec2588cbdb14961f9c0868f2c950333b465d9007209233e4698857319a2347c62687f10b062cac5938c2f0cba0bc424c8b4b1dda2b0c7118b57021a326c0288a2118a62f5c6274caf99da32ec803904919f234c42b98b751a3e31342c18b2b164e2adc55a8caf150233b46578cbb200e412467c8b75186e347c62683470fe2160c5958b27156e2ad47118b1119da401c8248cf9164e2cac68f8e23195e34c42b98cd119962dd461b854f110e2b0c66d84cd15f22ad455b8ed1015a25b257ccc4d0fe2032c65d858315f22bd4053824521f22c7c6598191021a326c6e98c41184e08846168b4a962341045888ed1014e43e458f859920be32cc627883f204a314a540ceed0d660e6c8208ac31502095c75e896d21e62d5a540cc4d1976160c87c8b1f196606447c750f58cd643d2879c6931f1d2c46676904919f231344b68b1106aa3e3a588ccbb16ae401a657cced1976401c8248cf91a6215cc6688ccb16ea30dc68f8c4d0fe22354065858316562c9c57c8af5156e2ad46128065028632cc5618a4b1f1e04348208f2d0d66221c5eb8eed19b6313c71184cd18a6326c6e980dd188201446138de9169632bc6168ed1048934061aa8b9908fa2f6c6a04d0d934a36da57bcab717623bf455a8c97124e353a6dbccf519e1278e5cc800f13c541ee0568cf093c72f5440c89e296eb32ec8038b5719da32ec803904919f22dd468f858316c641ec6db8c2f05e219747768af719da2c9c5958d1f1c4631343f88b631c7e043464d8a2117b62f5c6868c4f00a2314a57bccf115862d2c2b98d3115ed36de83d8b63156e2ad46db8ced209233e45258b75189a33d46808ced20f62a6c5889007209233e462687f118ba2adc55a8467021a2b0c2b98d31197a33845d88ae518023bf464b8b5521e608b468b8c7f0ac6004c5408d9b05662d248318b4a9a0326947c54db799a233c42b98d31197a2ec477e8c97015a353a57bcb271656388c62687f118ba418c5a4507b99da370c65d90071a8a3bbc8248cf914962c445ba8c4d156e2ad42d3907b19da32ec8038d451dde126458885a715ee158c8248cf914962dd468f8c4d18ba32d457a8af312da15e41628df50826328c7028db71a0234b460c8c6f1a92119c8708cf503663e2a6dbcced162232ec8038d451dde169c2bc8499058a37d42098ca31c0a1e2c05d8db7026211026dbcc7112da412467c8af70ac62a0416e869d15362dd42c18b2b164e3bb46db8cbb200e35147778a4b189a1fc462e8459218e09f46658cf519b62f6c0d98b99113e11f46a050c799a215cc6988ce11462119c2cc851c9b6f36246db8ae71b360acc5458eb318822c5c344507b9cfe2d5434f8f95176232f4698857319a233d45ed89a51e5a119c86dccc115ca30045f6c63d1e0138166008d78950333b465d8d1f0b062cac5938af515e6311c7118a8095ef2adc55a8cef17ba15e41628df4a1032cac5939080962333b45958b271976401c68f9041209233e45ba8c4d156e2ad45888ced16562c9c65d90071a3e41048248cf916ae25b462683551f1d2c465aa8f95176232f4698857319a233d45ab89a51f1d43c62d083a10e912a067158eeca1eb313c2d08c5296eb33b468f9049189a2cac5938b7521ea25b4540904119f20d547c74a81a1ea25b454090f118022c42878d0f118da2bdc6058af31c0a2fb45f88cc321ea25b465d90071a8a3bbc5408b1115362b943dd88a71dfe31fc32190daa1e333b465d9007209233e46058d451dde2a045958b270d8613f423f90f115ce2b945858db71a02306483d50f19976401c87a896d1a8a3bbc54090f1114e431c6988573015a2b0a878c69f21ea25b45408a87162143ce62e8c3f08ce043456185731a62338472acae5150d32be4b68ab3155a01bc0738b6919ee32f46988573015a2b0a542ce1f150a2dba585cd15161637b2680caf515e60bc46fe50c798ba249c6704b11962215cc0568ac296233174698892719c143d66768dc31976401c6a28b751dde2a0468f8b2b164e2bdc5798ab7156a39fc5aa8bdd0d3e13f47ca88371762330c65e8c251a6215cc56190f52082302c7028be91166330457288a71dfe2c4470550f5989a) (ReplayFast.packedGroup 6 0x101423c8b771f02337465e8dad1c7e07942b98d309d9f333c5738a7f171234c465e8b4916562c9c81d4d819822272c60c8aed16062bac57f8a9b202636040098d051d9e33142428e18a08f2e2c1d28ccb199e2c0c57f904716062bfc7c3810d20024142823cd9119e207942b98d3114163382501c9cb14062d9a844cb0315fe42227c0cb2b164e081a6bbccaf1aee316458090471f013e766578f809ad335a47ce4f39995e3ce27cbcd691f2d36be7f38dae97072e0c6d74a25995e35dc2c18a25162a33ac6928fc916e606447e68bd71e5a04345a34cd9995e27dc14d8cd89fef32bc7fb4b4d995e189c66c8fd71dd933e66578b7299af335c6d74ced99f233b27abcf5719d938ce5a68e329c8f32bc7234eb1995e3ac2779cd691de533066e18cc0965f32bc5974e51995e3942729ccaf1ca53a266578e889c9332bc7244ef5969a3bd2740ccaf1d0141266578d7699bf370c66f4ce39b86338a68fcd1f19d933766578cdc9c6332bc7184b8b995e2e2a593cb6713da27cc7ac4b2b96ce27bc4fa8f589f0f2c147c383f3168d280e118829b1eb12e1e5278b86997733b467c903f16892ab652787489567272c5b3806f01ce3d62807c9cb16ce23b44078f58a05b2d9c4e5815100de039c5b6902ca0a3370c5b38c5f199e33846609051201e3dca657cdaf1b8632bc4e58c1915662ab47b98cbb1a6e42745768b0315d62bfc5018b2b164e41246178f9f187e41a437785991fce3efc7f68cc10c7a33145729023017633bc6008bfd1dc6158c6898d729f3f33b46e18d69156632bc84e8aad1ee63e7c6608ae5209230bc65d8d370c4e0e9468f89cb18322d9c626834716c638fc5018b2b164e2bd45798f9d1fda42c453f8bfd20d21bbc7df863d2046207c82090f51b9e3f3a858cd69195e272c5b38ab3155a42c27cfcf9f195e375462681371b0e28c48344f9f9ad232bc5b38ab3155a3e7a824cced20922d6467c4fef934a3fba5accced1b8636bc6578b0315fe32ec5ac8b8315662ab47b98ebf198232f468f8d37189a1fc45018a31149e3f9c52e851c96b333b46e18daf15662ab46578f731d7e330465d8d1f1396306469b909d16062bfc62687f116562c9c57a8af316b233b48248cf919da370c6d78ab3155a32bc7b98ebf198228bc65d8d1f16062bfc62687f1149e3f9c840851c96b329fc57390691462293c7f382f10a3a311c87a8e2916b24102834cced209233e275fcced197632bc8248ab3213a33e475f8ced1b8632ec657904919f22acc5568f73197a347c69b8c4d140641a46714ebf9fda0bc46768dc3149e2acc657909d15ca32ec68f89cb18322ab47b98d37189a1fc457a8af319c63afc53f8c6b20e238a275fcced1b8635a46578b67155a2acc68f8f73189a2cac5938ebf19c532be6578bbb0ae634c465e8bb118c22adc77e8ab5192e1e146a74bbb977632bc8038d4519763dd455b8ab5196e31845408bb1136e32f46498b551f422b0c86d8c7f1dde2b7456a8b6d15c62ba43dd8be12166392c4ad81531a712b566b48dc319da32bc65b8ab3155a31845d88d1f189a2cac5938ebf19c52b7656f8add15b22b5465d8fa115862adc7ba8ab5195e32dc54089b719262d548038d451dde0b1486d8c1117762cb4321887f209931762eb8b64a1b733b46b48dc315662ab46578cb718c22ec465e8bbb1a3e31345958b2721b62ff45b68ebf19c5436e6768dc31ad22acc5568caf196e318486d8ab71eea2ad454089b719262d545d88cbd1776347c6268b2b164e2a1c5718ce31d7e2db286dccbb1f422b0c5dd90071a8a05b47774fa1995e32dc0568a80942730046048a12996f32dc7d090db18ba33b46e190071976160c7768661164e2cac68f8e23197a2eec62687f112961b244ed90ed203a2b8c6718b6d09623c5c2cf8a66a03b33b465d90070b063bb45938b2b1a3e388c80e8c3f177636dc55b8ab518223c0434f8e7f0f0a25b262ecced209233e26dbcc4d12962ed45fe8b6d09623c6286dcdc3196e28ac6714fa199da41247d08a3719f13e8655b8ab51f423b443c2896c9f4333b465d825d1586082c803904919f23e8468f8b2b164e2bd4579816510ca38ac240904121b633b468f8b2b164e2bd45798db721ea41042408c5d1c5543d65958b2721e93e866e18cb719c633b465d9007209233e451b8c471f4232dc65e8d1f189a1fc44a58b2b164e3e2c86d90410c922db483f8f1701f2314c6278a4d13b605946b3883501d13e2e676904919f228dc62381651b6d3e866b48ced196e32f45dd8cbb200e347c8248b2b164e2adc55a8ab3155a30647d08c1919da3e2c65d90071a3e41246268b2b164e2bd45798cf91822186c4e38ac31abe37f42408b5720813e864b68d4f1cfe3e543478fa116da2b8c68c8ca52082311c67c8a3721b605946dbcc4d0fe2293c28e4d5f99da32ec8038d1f189a2cac5938d5f090241045abcf8f16ad357e55a8ab70ac62f7467786c317762cb46af8d2b1d0d41c683884929f17219430d8ac2996f2adc5d88efd156a325c3c28d4e96b32d6468c4bbb9b862eec6608bb1195e318455b8bb11dfa2ad464b87851a9d422e526908a9777249c657870f1501289e5138bba947f28fc6f650dfa1be1a7262ecced1976401c68f8c4d0fe2160c5958b27185e31748038d4519762bec7774c5d9966292c28e8e2310ca)) (q (ReplayFast.packedGroup 6 0x2c145b38e131a6e33ac6aa8d1f1d6e0d1c3f88f871b423e048118c3f1b1e2d1c5378a0a9b4732247ff4a0b8c06326a7c0cf8717fa40b278dcb2b197a2c145b38e131a6e33ac8448b8b074a332c698857303ca41446788c21168a3e1c31e8c3715ca323c71f8dad1aaa347c75b8347139630645768aef15d6242c70e8697002631dc6828e25198a046448e82d3187e3ffc6298d1b1b423c6a828cf8715ca323c5f089cb18322bb45828aef20a2242c54d8e1f0d2e26a463b8e25123a43dc7445051965632f45b38e131a6e42245828b4718522c145b38b2b197a384c69b8ceb20a23e045a25089960a2d9c5958cbd1c2634dc5a38d310ae607946758b8b074a332c54d90ab19e242246238a0b207e421c5a28fff07aa368a505cc47165632f45b38e131a622e2451a8b86a1132e2c1d28ccb165632f45b38e131a6e34c42b981e5153642ac6788b05168e3e1c5728ceb1aaa272c60c9089153642ac7c38ae5191e2d9c5958cbd1c26272c60c800b1a7636345058e1f1ffe242c6e05089994a2e247e08a35170d323e5828b67165632f47098d37168e2e2c1d28ccb165632f45b38e131a6215cc0f2909d13de27d47798c8f1532422470b90ab19e2423470b9089213a27bc5b389f51de6323c54c8f8715ca2cac65e8b051c2634dc6758d55139630646238a771f823ffc61a8b6ca11b2e1c5168ce29c2f42745958cbd16ce384c69b8b0509320bc432e8b471b823ffa855cf8715ca272c60c90aaa11342747c38b8b074a332c5958cbd16ce384c69b8d310ae607948448cf10c7a2c146758e17168a27bc4fa8ef3191e2a645728e3f1a3e3adc4e58c190932404c4d48c7d20da41ac67f8c57211a2d1a634cc69198942265b38b2b197a384c69b8b0519d6385c5a290891a3e3adc5818aff1d4a31646594f81965632f468f8eb716ce384c8448b0315fe3a9462c8cb29d4b2f4c5104da396ce2cac65e8e131a6e347c75b83470fe242242668d8f193629bc82f8da29c2f2e2c1d28ccb165632f45b38e131a6e34c42b981e5213a30846788c15160a2d1c6718b2b197a2d9c7098d310ae6079471f8d1f1d6e27d44f78b8b074a272c84b8a2d1ffe36bc3598e1719fe07bc5888ea4a0a32e2c1d28b2b197a2d9c7098d310ae6079471f8ccb19e2347c75b8b0315fe37047ff86b319fe2c4462c8cb29b83293c5c583a5165632f45b38e131a6e34c42b981e51c7e34d46658cf103ae2c146758d551a3e3adc5818aff14ee3f848004c219f0e3004572863d103e12648114e1393ea27bc7098c211fcd40ae7b58d3119ba40aa7c3cf871b8234dc81e900520a242745418a7d03e60b6c7c08cbd1842287c71a4dc19f0e42746e090611f0e26ec4e18ffea0c340f48289061200a32f43c281f31f01270e84e8aa713962a0c6428a7d138526ee4dd8d290fe22c146758f87199e29b46239087145e2d1c8088a4f1faa400a536cf8714da38644dd8d2917160e945818aff208e34c42b981e51c7e27a41cd8cff1fde316465949e99c323e1c4f44a6d99823aba801c1650a3927a684e89cb18322c1443289e9200610e42b18a6d1ca1411e7c38cbd1df238e482390049417272c60c8b05092638046ff84710872394a70cce191f0e2e2c1d28ccb199e33c40f28573202234c465e904719c126ee4dd8f87199e282c71f81e50ae640446988cbd19c20b6c7c04a0b9b8236b466e8b051f0e3abc6608a0b168d28be5828ceb1f0e421c5c48b47145e2ab466049c380de21f44e149bb9f0e26ec6608eae937726ec4dc8c1693873bd47a94e199f0e3abc660909d154e2a0c6428a7d1c323e1c75785b5198138667a98ef5109a3862757d09d154e272c5b38ef91f4e38e47574a2fa13a2a9c4e58b671df23e9c71c83cb200936be5828d3719d635547e08b869c3310144f689ef040d411e0f982db1f01274684e8aa713962d9c77c8fa71c721b6c8024f879f0e2c1469b8ceb1aaa27445a382f11ffe29dc24c90470cba34a43f88c2f17160e946678b0315fe293c28e8a3119c234c42b981e51fc231646594f8793a23e1c8288c291c313e1e24c8d9093a327447c38daf1f0e28bc8074daf99da426465e900e9eb73d6c66e8dad1c7e07942b98d30945f2a6c7c389d120a228bc5e08a15207a2f346088b0315fe32f482e8d1f1b5e3adc09b87f11b3a273470c8ce3149e3bbc65c8fef1fee270c5278d1f1d6e1fc44a5905d17160e9466589cb18322bb4575895106fe3c5421f8c471ede3d8c4138fed1f220e6c6ab8eb91ed9270e73389c310262ddc7b1851c9fcf3bcc64749d19f0e2c1469b8b47155a33048074aad9a6e2c146758d551f8228d469487f116062bfc5e08a0b155a2d84526851d18b2070c6598bd71cdd282e5818aff14152ab651a8d2912963f0478a87f118a629d455649d593aa27447334f87960a3e1c6678fe718222e2c1d28ccb139630646678ecf1b8e2a6c6c08b6f036e31d470c903b160a34dc6758a31139630642028479170e3e046238ce31ba2414c80a503b99e207942b98d31197a2d245958b272075371e7678b8b074a332c5b38a8314fa2e246988cbd1b063be45958b271afa38e46e381e51b0233c27f3cce116da2b9c58290511a6e33ac6678c111396306466f8a9b20a6425c5b78b451ffe06dc63a8d189f0f33b45a38d3720a2426465e8b2b164e305a70cd03d1b22) (ReplayFast.packedGroup 6 0x30647098bf5197a338c82e8b6d20a6425c5748ae3210e32945a2800b0d1e0cdc63a885f1a523e1c4e58c191c262fd465e8b6d15c6338c82e9097160a33ac8438ca518ea217c698857303ca38fc69d9053168a28b45c583a5199621fc59080431c5237fc729884b090234d4678882720f134a682c8a9b0722054c84e8bf31c5211c475a4bf59c262c146758f8717c2272c60c8ccf17ea054c43f8d29170e3be471c8bf51a520bc4802886515fe21fc0a98c2f164e384c5b38d83160a33ac7c38be117160e9466589cb18323fec8298b45212a41e467881e51afa2ba457190c4970f2d245b68ae915c6421c862d0c5194941e683c8b869ff7323c7fd8d909a532bfc5fa887f02a630bc7098a4f160a33ac6aa8d290fe23e1c5f089cb1832333c83b8aff17ea2c146758d5517160e946658f5b1a623ffc2b989d114ee079424c8fe0a0ef2d2484b8a7f15d22b8c5fe9059001635d46528c53188e41da7f0cb8719e12bfe5fa8c2f1df238e45278b0519d635546948b8b074a333c5418b03190a29f457f8a37145a3d4c5a482f1093219747ad8d311ffe15cc53b81e51fc231646594bf59c26333c5fa8a2d16923d6c5b68ed915663ffa5facef91c72384c5828ceb1aaa2d9c6c18f8717c22e2c1d28ccb139630646678a83190a29f45fa8b4918ca3fa48298b45212a2cf462b8a5718a62d840b288270dde3d4c7e08ae5153634d4712884b103e33c40f28d7d15d234640058c751e3e41625b0cb0519d635546328ccf17ea2d247f49053168a425459e8c5714ae314c7098a4f16ce360c69487f117160e945b08b0519d635546328ccf17ea2d247f49053168a425459e8c5714ae314c7098b671b0634a47c38be117160e9466589cb183241e47e08d7f187e22fc61d8b0519d642546aa8b671b06272c60c8e2518a6295c62b8b21180e10e46748d7110be2ce484e4c3b9a6a299461d8f8718022e2c1d28ccb139630645768aeb0ac6124c1058cef1a7633348428df31b1233c459d81e51e1235f261dcc3b0e860e440218f7308e2380c24090851d5e33c40058ae503ca41646be8ad3195e2b8c5fe8be115d23a0c76e868f1b5530ee13e872917160e944e58c1916ce317c7148dff187611c461b86b319ee33fc5028b931a461c746a94d7f949e1fc45c583a5139630645818aff087e36fc35b8c5318b232cc7f78d3519fe212c28c86b31afd2d865c390630a3a3f0469a8c3f1c493c7e42f8c79808638a2842cf8718022e2c1d28ccb139630642408eaf19e22b940f28d751af92cf66038d711d5d2ce608c8e289c4b3e1c4e58c1915da2bbc4258e251f0e30045c583a51996272c60c85630926082c5ae8d3b199a30b459c8b3d1b123c2424090849c4b38a43a183911ee63abc572890b1c3e31e47125085a10a35f27e0cb671b0638fc68781e51f8235f2616caed15de30b283cca4f160a33ac6aa8d290fe241e46df8f1f18a6298c5b04f1f96062bfc5109000a0f32c0c57f90789fd331946678bf51692384c5278b0519d6355469487f11f0e272c60c8aed15de29fc5719087194a3f040058d9116ba1bbc7f48f1f1f0e272c60c8e1314fe2b8c5828ceb210e32944cf8ccd00163b6c68b868f17fa2c0c53e8c3f122e3bfc5a28c1b19ae34a413e8b61020229946f78d89181630dc67d8ff69e3f10fc6df8c410d6e314c7c88c2d909630b266bce89164242d27f4ca4f15da2bbc83180e91f2231041d08c2d1096314a632cab31c26333c5fa8b49212e29fc5278b0519d6355469487f11f0e2c0c57f8c651fd23e1c4de8f7321263aba7f4cd911fd214746df8c5318b22d8466b8a631441425e84b8ffe97eb384c7ad8b6d1db22acc7ff4ed99f0e2b8c5748b0519d62f844e58c1915de2bac53e9087194a002c3478c751b1a3b5c76c885f1d5e2a6c70f8c8120b23a240218e29159e2fd27e0cf87137a3dcc8498eae9c27384c5828ceb1aaa3f0451a8a4f1a521fc48318f1f160a33ac6aa8fc1146a2f345278d290fe2252c1d08c5316c241548448b0519d635547e08d290742314c5b09057160631643f89063146a293c5c583a51996272c60c8aff20ba34c46d79091212e32cc2b98b451ffe291c0f28e6f1c7e33c461c8d3519fe25d4240884b1afd422665e900ea0ab147440981c31cde2ea45d78f15106a399a78fc0e921da1d240e186ef187e3c7c694894b160a33ac7c38b8b074a332c5918b6120aa39bc5d48bb717a23c545a283771802403c65e905d1a622e047ff8573020242540f28def1c7e33c47708d3519fe120442f8b2a9e3f2f0c78f4e1399c6403a595c84b1fbd323e4f78c8f154e3bd459590050d02272a7a8cb9f1ea12cae5b38b2b197a384c8448d3720a20bc47ff8b05168e19746e05051893242267c38ae5165632f45b38e131a6e34c42b981e5160a33ac6aa8d1f1d6e2e2c1d28ccb21124144678863d18422d1478d8c5316c22f446d18b2b197a2d9c7098d37160a33ac6aa8f1b18a62d845c583a5199634c42b981e520a233c46108b450cd62d1a6d1cda3186e2cac65e8d310ae6079471f8dad1a3e3adc1a38f8717160e941cd84bb19fe346c5e58dcf1bba30fc382902317f22e026d1d05f1ffd3c6e5c583a5165632f45b38e131a6e34c42b981e51c7e3c6c69a8b0519d64224665905119e230845a28f870c7a30dc5728be114ae315c6d18b2b197a))) (q (q (ReplayFast.packedGroup 6 0x364684c8c07164a2c8421c8edf1e493e167c290069903410c6304ed798b231548244b8399da3fb462a90489d272abc5548cbf997e410a5d6d0991a3a360c86b4a7f94c2395e6a88d1e94af3c5c84c8a7508a2295c5e68e5712960bac2488d251d5e29fc7758ced074a293c0748ccb0386204c66890cd0ae62e745d68d311d2632f46cb4e5797862dc252dc9b7136a296c14d82311cad2bae6768f2b1fd934de6708d371dee2ac45578c5f1ab92bbe7ac90a716d233dc581cab1155e35727ddc47708023eea795ca57164a315a6cbc96d1eb2365c8538fba9cd33cac7344e61925239824e5cc5f18c13d865d48a631e293b366828ecd08ca37ca857c96d1b2e429c7cc4ee99dd204dc6928db10f262f0c68f90af19d93ba684c81371d5e34947ab8b471f3a0e946658ee9101e23b472c8f611df92a5e4f98a969f0f2d1c6928afb19d53abe84c8d251eae2d1c7ce83a51996434c6e24d9795622abc6cb4b479a3e2c945948d50952f3d6477e49e7a0023f6e7c48fdb19d530ae5918d271a3d296652c905f1a4a3e72520ca3b148212ca63ecd77206b296452d90349cf739ec63e8c2b0f01381e41b82871c0d3ec651e8a3b1bc92e2e5c58b011f622d147b58f9c972f1c445cb8d40a0df0a2c8374cf9a00e2c0457d8cb319f231547c44fe793e227dc7f34b4198c23e5416d81f316813ae614584c91d7136f66118dbc9c1329647044d398f762b8c69c4f5f97c63d7a7c1ca591f0536fe5168dbe9c6735344b68e32a0172f4c0c8900aa04328a48104acb9a9a2b2a856c9fb21593cd650b8f349e97279c7a54f3f93ce3cfa615cb19152e30aa777cb8b168e3bba675cb8b19d63bba7f6cb470b053e26675858298f730f463d4fa396423e8a7b2c29b1ec9362e5728d8a96670bc45994ff995ca3fe2809ca9b20253dfe5168f7e96bf2b9c5af4ff593b63fd27c6ca551f1929365268f88977328a45dc4ca595c63292562cae315893d765718f5c9f2737147c950a79b8a429a779ce391de63bd2821d04318bd3f168248fc519f140068038afd1602400266ed0490b06316462b8b0119d529fe2688f571a21403e69b8d951a62338269bc9eb1a6233846b04b8b9a8a401e84c9006960b267c6668dec95672f140b58c4a9de72a9c7795099a13232f45598b0517162d1c69b900f14fe426465e8ced1a4a09f462a8cdd1fda3abc54d8f8715ca272c60c8b0315de2bac5c19087194a002c3478d8d1dae2dbc640863d18ae36447b98eaf1fda2a6c7c38ae5139630645828b8b168e34dc8078a7f19da421c652800b1b1a387c63a885f15d22f845678c7920b13dce7b98743174238f47998ff717362b6e2048adaa01f426465e900e9fdb3abc5c58b0505e22d1c84c8fed197a2aca757d099197a3aba84ccb8b160a2d1c6768d3721312e2e5c583a51996384c69b909d199e3dcc7b68cbd19ba36b471f81e50ae634c2667ce131a6e333c5168a4f13863fb468f8f8717c23d0434b83370f1640f457282f11912350c5bc890b1f22209c35b902b087e32f43f8900f1aa242ec53f4ccf999e338c7ad8b48a07b384c69b903d200a05947a08337149e270c7f68d1f1f0e272c60c8d691d5e32f46718eb70fe215f453f8c6b19493d067098d37207a272c6b48f41208a1a048024f419e82384c69b8d6918ee270c7f6903d1a3e3e1c5f089cb18322a0c5828c8514fa283c7a98a9b05e2322475a8471137e384c69b8aed15de1bbc4138d911f22242c73149bf937e1fc48558a4f146a403c21f8ce31c26270c7f68d3718821adc6168f90a15729fc57490ab194a002c63a8f1f1db9411670989c31fda34dc8228d9110ca3e1c4e58c191536350c31e841318e2404a4dfc2f11f0e2f845828eb7137e32f48354f41942e3d026b4d03d1f0e272c5728ae3200a15f453f50ab960a12e41eb8eb4a057384c4e18fed05e22a6c69b8d1f1d6e1fc421f80e9208a0c6c6c8902b090242aa6a1cd371f0e30fc8228d431b2141ae8078a7e9387270c835909d1c2634dc7c38d69143e40b48498c8f1fc9424e6c88499212541ae65e8ab297eb0abc6f2509d9f0e2a9c84e8ae517ea384c69b89cb18322bb45818aeb20d62e0c2cc8f21187e41146c884990c7a31a48094f219c262c0c8358b831a3e3c847098b0320d62e0c57883c715822d0c7c38aa7213a2b944e58c19205a2ff46ba8d37156632f480b8f87154e42745728c8f1396306485c8fe520192bc61a387f11c2634dc5788ff7160641ac5c18f87154e42745728bf51a3e323c4e58c191c1a2ff47f18b51156632f480b8a03164240bc62385851b9e40aa501cb431aea002c76b8a031fca21fc4de8d9094072a9c84e8bf51a6e323c5778aeb0f023f9424c8d909c1b29fc51a8755149e1472790ceb7197a2aca817d02f1e4d3f8e7c38aa7213a2fd44e58c191fc63c845a14af19606384c8358b8317ea34dc68f89cb18322bc457588e917be2e847068a7f08c2280c3aa8cc31c1e32f461b8bb718163adc8158347178a3842835cc11154e427417887431f0e2b945fa8e131a6e347c4e58c1916062dbc4d48013036e31f48368f3318fe31d48358ff717d23c045a18c3f1aea29fc8078cbd1d6e3fbc7778cb89ad3272c6b48b6697432fd47c389cb183223a45ef8e0d1fc611845d08b42a0bb2f1478a4bf5954e2a6484e4e13960a33ac7c38be11396) (ReplayFast.packedGroup 6 0xe842d0874900e23b9c47785e7147230ac2688d1f20d635ec52783a10b421d244778e631c260e946658cd10ae634c47588c2b1d5e293c1d084d11a3e41ac6bd85a10e92179c70983a5199633442b98d31197a2a5c7ab8ea3121231ac76188ef1b7a42ec6dd892314e22ff45fc8b6494e324245008b471a4a3e247768e13074a332c66885731a6232f477c8e391d5e29c44918f8719d62f4c79d835512da2b2c6b482cd031632d473290e1193e30648398ae3099e318c6e84eb19a6e25b47308f869e4f38fc68e8f411b3e32b4717907317ee2b8c867800b194a1c2c3c18f1094fb40f453e8ce11df63bdc64690e118be34748398e3f19e2111c5fa8efd19fe32cc6308b21153617846078be315ce3d0c7934a7d9c260e946658a7d1c260e9466583d519e234747a08cad20e629e453d816718223d741a28d170016329438587831d6129f66cf83d519e12fd65e9902b83223cea81ec5a120793bf677e902a947328e45fa8f8717a62e3c53e4e6197a637ee1aa8f3a93b30e842d0892313b23e1a5b2cd7d195936ee6928c2b0b42293c3a480711dce2fd477588ef0bce384c1d28b471f1227646c78df11b7639e46598c3717562f541e186d516ca33fc5bf8d3505c6237c29c8c111bf531ae5278c2b0742134468f906b1af616843a480711dce31ac7c34bf5973e3e1a835cd251856293c6de8e630742384c1d28ccb168e3e246038c5b20d6311c71b82370e92367c8708fa91dda179c7618e3f196a3bec77e90af1722277c0568cf117ea3f6c7308dc8a0d7398c6158a4f1b7a316c70983a5199633442b98d31197a3be471c8eaf20d6398c6158a4f1b7a283c6038c2b16462d1c8038c011d7637b45fa8e3f175a43047a08d9f0f0a34fc6305007941e301c6158e13074a332c77d8c8d21c234745ff8e3f200e2c745fa85d7147d401e6928efb191a347471f8e13074a332c66885731a6234dc4b68a4f168e3e246758cb3058a401c61b84810a9e3bb467f85991efe340474888eea0d73c7c76e896d175a2b3c6788121159537267428d951f66429c48485dd185a37246218e0a9fb73abc7ab80e71fb53b766038e851dba41ac70983a5199602b4678506b9b3e2b8c543869f1a2e002c6528f0f15923c4455f8aec9dbb384c1d28ccb1e8202b46784f1f9c260e946658cd10ae634c469b8efb12da323468e80ad19e1316e70983a519962ffc60090e11df53f6e0378ea29d77300470983a5199634945a3869d000e13f468b8d3b1d7630b47ed8c5b196a43845718ac51e1e3c2c2678cea985b1a7468b8b471a4a381467550ab8d3a345c5718c111e012fd65278e13074a2d1c6928f89186e12042a7864d1dda33fc5bf84d50b323dfc23e80dd1dd62fd2803cbff141e37b434e8cef1c260e946658cd10ae634c46708ef718be34dc4b68c110f0a37d424c8c60941f2d1c6928a0e9b7b03e46de50d1a1324342869d09921a53c4684c8f109d5342647544e419c82401a6a5d0991a953ea684c8fa8a1c3426487050c3a132430a860d099218134fe84c8d3ea19f42648675033a13240ca7eed0991fb93f4684c8fd09f9742647e54b8d971a401a768d0991da13bb6776900699a342646684e4da13239326b6d0991ad93a1e84c8e869dbf426476f4b07a1322c1a722d0991c8932ce659900697bb42645ee4ac3a1322b0a73fd0991cfd347684c8d1c9b3f42646cf4e639cc6249c4b64b03996a2c0c6b44e63a132384c1d28ccb19a215cc6988cbd159e4272576cb211e6d26fe6468cb51f6541ce8398d1e941f169c6754d659a3e340c5e28eb71e2a35943a450d99642175c86c4b65a00e34946158e13074a2d1c7c48a7d176e2f545e98cff1966237c58e8b6494fb3a646f889231e7d32165ce89b71d5e3d5c2f388ef1d4627746d94a838ee63e1a81ed03d1c2131de11b8bf2a08b2c0c7cc4c6b80f6228c5e98e109c6f347c2f885851aa1317658f8c0918b93a165a38d25114e33aa54fca9f15463a12727cca31c9d27665258bd30e9237c477380709d8f42648028a291c260e946658cd10ae634c465e8ec71d92299c81b89d915dd2d3e58f8b4f1c6d3ade41f8f869efb119c7c3509da132384c1d28ccb19a215cc6988cbd1df238e4757884d213929465288bd71782347c68184671ef9333e84c8cce9ad33bdc7cc8c5f214d401684c8e13074a332c66885731a6232f421e8f5b87962bba75ed0991fb6384c1d28ccb19a215cc6988cbd18c232047498aab1d7942ee5a38d2502da33aa815d0991c260e946658cd10ae634c465e8ef91c723abc2a3861b15953e465588f5316a9350e14d903699133cec363503d97a63e1a7a0d099138232648608d5c938714745258f869b5b04347c34ccf95562aa475e4fdba1322ac45578ebc9c272d1c7095039972a08c481c4fc598aa3f124f3c9e7200d3156803900118aa3f6a7c3d007200234947c38f89196542764938aca9c2734947ab8f9c9737002c6c68a849fef3bdc62f878518c138f679e8db297431e0c3d88f0c9a6f338477b8c5f1a6e429c6ca4c7982323802567c9ed13e62bba5a8d09919822c94669cfc7201e3e7466985729c3f158c3618d8d1c3d31ee54c829718f637fc5a885630d863cdc6c68ad916dd387e84c8fdd0af2114c7108ad721c536466238b23164a169c3378ceb1aaa314c26a8d911f093dce23b84011f31)) (q (ReplayFast.packedGroup 6 0x2a640548f331352404a746ca971eae3a342cc8a4f203e3a6c7bf8fdb0bcd3a367c38599149e3d5c80f8e9b1efe3bac157858109a2347c6278e8d1d1628b454b8eaf196217743a08e9719fa27842598db914922e9c731501f949e3a545eb8f869413283c7428cf11df634746464dd79bae28246f24a8395ce37426f0cd251a3e3d5c5148de11506407c6a182eb1d923bac6768a4f0b323dfc28e8e9b1f0e291c83a4d439a3e2a0c80f8de1152e3abc7ab8d431c2a3a5a541cb471a4a3e247768ced1a3e340c5414ec59d1e3a4470983a51a3e13446058c0719fe313c533c00f1732382256dcbad1c7e384c1d28c370d6633fc5c98ada9dd33abc54b8e13074a332c66885731a6232f477c8e39159625b4600884d1a6d2a5e70983a5199633442b98d31197a27b454b4a7d9ee62a645b74a839bc228a470983a5199633442b98d31197a347c7578f5709a2293c54185811dd63b2453e8a291dd2384c1d28ccb19a215cc6988cbd1df238e47578a671d8a2a0c2c08ec9170a2a0c2c08ec9136e377c7578de11eae3a5c5ca8b9d179a299c2f38bb91e7e3a6470983a5199633442b98d31178233847e14e9998963a6474d8bd71f0d3b164b68acf1a6e3b145654a7d9af629f455988231d362f4473985b7152e3a5a6efcde11d5e3d5c6ef4a67950616047648de11d5e3d5c533896d136e377c541858114ce25b44db8ec91bc23abc7ab8b8511da3a5a6efd0371bbe3a5a533ca830b023b245278de114522f345338b9d13be36cc4ec8165200a27f476349d99e8238fc7428e13074a332c4ec80ad19e1299e7a08e3f1d0a293c6f08a291c260e946658d1f09a2299c4ec8cf11b5a396c7a08e13074a332c6f08a4f1c7e3a1453389d919e236b454185811d9228a466885731a6232f468f8f611c260e946658cd10ae634c465e8acf1bc23abc7ab85b7170a3a5a7b0ce9517523d84566882311da365a72dcc4f178641aa4fec5351e2d2a0e5278de11452384c1d28ccb19a215cc6988cbd1df238e468f8eaf09a22a0c4fe8a8320c6293c5148d251c260e946658cd10ae634c468f84d11cb629fc07c83a11aca1d240748d7b187e3df461781651e4e301c7db8ce11df634dc77b8c8d18be34746308e3f19e215e47b98d35090231ec7cc8c79213233045928e1f19a5396e4e38de11eae3a6c54190631452396c6928d1f1eae3a6c6938a4f168e3e1c6758a471d2a30e420490bb09a2347c75b8d7b0a5a3c9c7be8c3f1c260e946658c4113863b547938e13074a12044328d8909fa3b846168e7d18da217c7a08cc71ab638aa76accf11a1e3d0469a8cff0f761edc42580930d663b541058e2a93873c9c70983a5199633442b98d311a6e38bc68e8e3f19e234d467f848110ca0b144258fdf1a4241ba85dc1c301d127f64b68bad159e38fc6788acb14ce27f469b90bb149e37845148f571d6e270c8788f871d362f5c74a87db1cb542ee85d8d7b13b3276475e49fd9dd23b165e08f7d1399299e7578e13074a332c66885731a6232f477c8e3912da2b3c5658a291a3e276c0b290050a7e299c5278ec494cf1afc53349d99c260e9468f84d1176e302c6038cff189e102474a4fb79c260e946658c011d7a33c46878d1d1e82430469a8c8d18c20acc65a822d1ee62b947db8e1c9d7b300479384811bda1a740038c2d1a2e3af431e8ae51e0138067938e13074a332c66885731a62338477d8d371dee323462f8d1d18c238fc67885791ee634d4240810b109637d46908e009cb7293c6f08f8717ae3cea6f0ca291dd2384c1d28ccb1a4a2d1c7c48d1f09a223bc6f08ced149e340c5418e5b11de349468f8ced1a06418c5278e13074a332c66885731a6232f44ec8a97092228a47578f571a8616647bf8d9713fa14747368f8713be1aa43128a490c3a33f42594e5b9dda3c9c72d8c3f141e3a143a48cf1074234745d68f87185638bc1aa8c4f1782367448a8a509cb712445c284911a4a347c6768d03177223bc54190631bc2384c1d28ccb19a215cc6988cbd13b22d1c7c48f591f662bbc65a8c8d193e347471f8cf11a6a042c59a90191dda15f42408c611cb633944b64f279a3e0a9411b8d509cb72d1c69284c91bea33ac05d8ee116e9378670983a5199633442b98d31197a276454b849114522f3468f8eaf1eae13446bd8de114fa2f145598bb9104630ac6cb8e5b189e2e747a58bd1138a2eca53ecd1f09a235ec6f0905c93b327646928d1f1a0633b24ecc49111da377a6decee110bd377e5148d1f09a23c6478b8f8d01f230ac6274e159eae24a41188e14950728a468f86ef1b5a340c4e14a5589ea134468f8d8f1856313c5e88a55150637347c34bf589a2347c6c78c2b189e2f4452a8a8312fe18747398dcd1f0d363e5418d8f0d8e2fd47c34d8f9b1e2a0c1ea8bcb1bbd363e5e98f86a07b2a0c1ea903d15061b1c5fa8f86a07b40f45d483d50dde16845278a831b1e3e1c53781911e7623bc64d4a699c260e946658cd11afa432a878ca2d21e12fd65298bf49607384c1d28ccb21c23ea45814ddf9c2229a46ef4f37981e202c79b4e639a4a30ac6028e13074a332c66885731a622d1c7c48d1f09a2293c1d08e631b7a41ac6bd85a10e9223bc0388ee718d63bb44ec8a7d1a4a30ac2688d1f20d635ec4ec8b471f1231ac7768a4f1b7a398c7938c2b09a2347c8358d7b149e) (q (ReplayFast.packedGroup 6 0x42745ff8f2714123c7a738ceed06de3b147388c9d1f0e3a7446c8a49172638227c1cf27168e349476e8d889e5f134468f8c4f1d3e2f642048a4f1b5a23247c38f2f1b9a3a742e98b931f053a7e2688d251a3e313c6a88e8d11de28b45278e13074a2d1c7c48eaf1d3e311c1b78a6314ca19ac7768d7b2056311c70983a5168e349461f8dad1f5e3a5c70983a51b5a3ebc6f08f7d18b630fc6658cd10ae634c434e8ebb19de3c7c71f8cf119fe2194855828b151234da815d02b0dde10fc35b8f8719d606447a68dcd12be121c2e98cfd0966277c5d68ee915b638fc67f8d351816146442587b7161636f4715502b9d1a23bc5168a4f1bc240ac21f8c2f02ca209c7008a97213938065048c5b1c022b1470983a5199638fc6788cff18163af2562cf1f1b3d3a7e2688d1f189e3b146d68e8d11de418c2688d251a3e313c6a8844d149e378454b8e13074a332c5a38f891d5e3d5c61f8eb71af63a7c7be84d11a3e3adc6bd8c5b1c260e947d78ac509a2347c75b8d7b1e4e3df461f8e13074a3c7c71f8cff1a6a302c4258cc91dc2217c7ef4ac59b3e3aec71f8cc9181633fa74fceed0b3218747c38ceb17ae29242968e71193a3a7c1ca8cfd096627844ef8ea312da2eb46eb8b031c7e33c461b85f119fe34d42648d89107a41bc34e502b9c260e947d78de1168e349435b8ceb0a5a40ac0038ee11a76217c5628a97213a2822562cac51c7e33fc69a884b1fbd2b166cf8bff1e3e32646cf90c116be2d02815ca971b1242745044e979b123b762968cea9d8b3a344778a2d149e14747c38bd7188639d44cc8f4ca0df33bc8374f1f9a3a3c7a746cde11a4a2d1c7c48d1f09a23a347768ec520e63b7461f8f7d1b5a3adc6bd8bff1d2e41cc591902a9d2f354474b84d11a3e3adc6bd8dad1efa30fc8398ac49d2f347478f4edd952e427476e84d11a4a347c74b8c4f16463d5c74d8dfb1af62d1c7c48e8d1dda3b1483990b49e3f3d047178ae3150e345c0058d6b194a1c2c78849d38812274a85acb5121693b766928e9709a2347c6278dfb1af62d1c7c48e8d1dda3b148398c291dba407c78f4e979d2e2f5c7c34e979d2e293c74a8f870e963cea6fdce97145a293c68f84d11bf628b468f84d11cc62f445278f870e963cea731cc4f1796398a6fdce79189e2f2c7314e7997a23a52762cde109a2347c7628d7b1d6e2c0c5168a4f1796398c627896d168e34947c48bd11cf22bec6fd8cb29cf334945a38cea988728b452781c30a393b166f08d9f1c7e2c0c4b68e13074a332c69290e1168e3e247468eed1a3e3c9c7628c431bc2367c70983a5199639e46d38e791a4a2d1c7c48e8d1dda3c9c6f08e13074a332c6cf8a2d1cc62cfc6788bc71859310e6a88c431bc2384c1d28ccb1b3e31ac6f0869d1a2e2c0c4b68e13074a332c7d490e11dfa31842028c5b1df63a1472a4c6b99e230b454b909c9887310c5a38d251f123a347768f270902283c6c4852d19d5310e678840518b63bec7428def0a5a33aa75dcd9f1c260e946658da79efa36b46d34e79a0d634946f08b0312da367c71f8ec5168e3e247468eed1e4e384c1d28ccb19922cfc6788481141e37b2664cf271c260e946658c3f1b5a33246f6506b945a37845da8c5b1efa41aa74bcb471a4a3e247468eed1bc2384c1d28ccb1a3e13446238e9714c229fc2d08d7b180e39e461f8f7d1b5a316c81590e11b3e3bec67884811d7637b273cc4d11a3e3a5c2d08d7b14fe311c73c8c291dba407c78f4e799d2e29fc5168e6309a2349468f85a11af629846238b471f123a347768de11c260e946658bc7216a2d446d38d9ea057378462d8c071c260e946658b511bda12046788d1d175a3d048608e2f0f0a2b8c5438c611a2e002c5af4edd985228b47318bb51bc22a5c70983a5199633442b98d31197a3be471c8eaf1dba04845654b3f985228b47318bb51bc2384c1d28ccb160643844b684051dba3bea6d3cc2d19e142d65048a7f145a398c5da8c071bc2384c1d28ccb1bda12046788f1f1dba2eb25a8cde11c260e946658d25000e13f469d8ad91a321c2c3c18f1116a23aec6784ad995b242d274bcc47168e34947c48e8d1dda378470983a51996347c7ab84d11a4e3a6c532866b1af63a5c7c38ceb0a5a369c5a38d2519d614b47c38e8f1d2230fc7be8a49158a316c70983a51a3a2eb47a08d9f1c5e2b8c5438d1717221a747c18faf1b11369e6d38c2506aa26945d68faf19e2283c6c4869d19de21946088df8958b316c5a38d2519d614b470983a5199633442b98d3119e212044328d890d3a001c7708d1719de34ec42f8c2d158a21945a38d2519d60b146088df4958b34dc5628ae316263c3c6f98b3f1fa530b670983a519962c0c8708c2d1df5282670983a5199628227d7c4810d663eba74bcf571d3636b47c381911b4d3a367ab8e8d09aa0dbc74d4e8d945a293c68f84d11d1a18746278e971b5a398c5d4902b1f0d3a5e51685991d1a3d5c30e8e9b1d5e2a5c4948e970742293c7bf85e70bba3bac4848e7918860abc2688d1f189e11f46f08e13074a332c0738de9186e01ec4bd8d7b180e20ec6358c3f1efa316c7058d0f19fe2dfc7d18e3721c23ea46cf8cb51df637246784d0f9c7e343c68e8f41185a38ba80fca971c260e946658cd10ae634c465e8ef91c723abc202847915952f7e573857917be) (ReplayFast.packedGroup 6 0x2e9672c8a0717522e947d54d519cd6295c70983a5199633442b98d31197a02b44078d509f573eac74a4bf59a4a33b43778dad149e2d1c7c48a971d5e3d5c2688c4717ea3bb47938d7b207a30ac6278dcb146a2f1428e88ef0b023bac73c8ec90b6e281c72c4dcb9c260e945a38d251f122fd47769073199643847468caa97eb311c6928ced0dde36b45278e13074a332c2688bf514fe363c6028b211af638dc6e58feb0a3a400c50c8a1b144628d471e8fa916062f847428c611f362a6c7914bf5988e349467686ef1b5a293c70983a5199633442b98d31197a3be471c8e8d152e3abc2688c2b189e2f3c30e8bf51c6e3c7c6928ced1b5a293c70983a5199633442b98d31197a3be471c8a971d5e28c47f588ef00e23a546d88ba9139a10145654f1f9e3e288c28e8b491956179c2c08eeb1366438479e8ec9055e2b2c7b28c849e3f2fd430e8bcf1a4a33b43778a4f1c260e946658cd11d1a2d1c7c48eaf1e3e179c47785811dd63cf44e98e951d920abc5d48baf17ae32cc8578d2519da2a5c7578f5716a63d9475150af963e35f46928ced149e384c1d28d83191a38bc65a9045215e284c4ef80651b6633fc51a8d4e9e3f349467686ef1b5a293c70983a519963344746851d146a35f48654dcb9c260e946658e8d152e3abc7ab85e70b023b246e589291d463c7c6928ced1d1a28d414d8a569e3f43846554dcb9a4a33b470983a519963a346e58a3521c232aa6e5ceeb055e16047648d2519da1bbc70983a5199633442b98d31197a3a346e58eaf1d1a179c79e88ef1a4a33b45278e13074a332c5ce89df1b662f348708caa9b9725b45818a571eca08c45774e3d9a4a33b43778dad149e384c1d28ccb19a215cc6988e8d1d5e34dc77d896d21c22e744ef8a350a3a179c71e88ee97eb34945fa819113cd40be1e38a9d1ba240bc6e5868ea05f2c8454e83c7205d3d6e5ff85851ba12fd62688bf51af5320e573817d16be2a6c1788c8297972f2c03d80e705852a4e5728c01103e322c7808a931cfe1a7a5c5c63d20253dc67b88df89a9f38fc6cf5003946e293c8014b41968231827a9c96d18c236a47498c811ea62aac6a74a33978a28cc5c58a071eb52cde5928b2918a6313a784c30315d92ace746894b1aaa2d145598c529c5311c47144c77969a3dac63b8cdca01f2c8c62b50279d1a1fc48134e4399ea33426decdbd1b11347e6788d1c9b0b252c5e68a4f146a2dc478c8e67039a3d1c73650cd970a2f0c5e690cd1cd236145d981d51e952df65be8d1ea06b40d468f4c7d98fa347a6a2cd4519ba10945204d458c4e35142688e431a2141fe83f8d1e9a7b34f468f5041a082347a681cd031a3d419e8338d1ea05340a468f501ba036347a697cd2f1a3d313e6278d1e9a4f349c68f4f699ed2347a6bdcd7b1a3d3ff60378ffc9fa7301c59084391e492e2e5e28a331e313eb62ee8fad0f5637a2708c3d51c21412e2db8bd120953dae68f8f6b171631648244f4192da3bdc62f8f40a1572f845718e4a9f0715e45739012983b126460e4a0f9f0a2c047444a0985e22dba6aec9c1193243046ae4f2f9946104c6fc4d5191da365a503cf19140e3c52762cc9316a939c67878ac91ba12f664b68a8715ca3d063c28c60975b0f1c5764a8381522a0a664c54f1bd9411677b8c5f214e41125a0cb4103e60b6c6a64ebb8a5a0a946c44f5d97c22b9c5748f5d183a1a7c63f887f1e6a392a5c2ce8d12962e12616cc5920912996746894b14522f0c4768e5d14ca3c625a8cbfb020237ba548cab1155e2f7254aca9515223a0a6f0ca7914f6391a84ecb6d19562d246468ef71afa317c56180ad215d364676b8ceaa16b3f147098d1f17062df47ce8b45134a3e3a5becb9316f93df67098fc520162e2c62c8d1f1ed641224d9c9b31dee317c8574da992da2ac45578da8a0d73bdc7b989ca9f6f133426a8c9a9d3f169c76b8d1f19d62c945948c7c992b3a344a58c949d23384c1d28ccb19a215cc7498d31197a345c5438fcb17ba2ac48214e8d9a4a3a346764a6781523e625a7c065169d3a3e7478e9114cd3a3668f84d1149e3a344778e9f18563edc6928e9f18560e8474688ef145a293c54b8e13074a332c5a38f89180e41ac7be8dbf0e9216643778c471dda42d46788d91090237b484e8b231bc22d4461650b5968e34947c48e9f1856293c74688ef1efa36fc2cc8eed074228b43a48c470dde2c8c6f08a971b3e427485a4fb79af63adc8784f7d9d3e41ac6038d25185637845a38f89187e3df47db8c4709aa3bb475d8cc91a3a2eb47a08d9f218238bc5718a871a2e002c5af878518c13ede6d68f7d187e3a7c8358c071a4a30ac1d08e8d11de28b45278b471f12418c07490ed185e05947768ebb199234747db8e2e9d773c9c6d68f7d1d3e2c8c6f08b511d753a7e5278d25168e3e2468f84d1189e3a7c2048bd91ce219ac75b8ec49ce335ec7388d1f1aa2378454b8f2f14123cbc70983a5199633c44328e13074a332c7978cf1141e120471f8f271a3e354474688ef145a293c6f08cd10ae63e0c70983a519963cbc6788a0f09023c9c6928d1f1aa22d1c8558d251a3e35444258a0f09023c9c5a3869d1dc233bc42f8fd319d620f46f950ab9b1214b46754f839a6a209c35b843f1efa316c7c180071dc23aec69d885f1ad642ac807870b0e862cdc7844a099b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c047c4800b138225b47cd8c7f00263cc46768b931a3a3fc471d8b4893831acc61b8b0119da2e4c4e08c991a3a2d546c18f9497332c045cc8b9319d93ade34e8ebb16023adc11b8e509d6f1a7475d8b011fa63942686cc07046e37b272bcf55189221346604b999a3a360c86b89271c5d2e4e5c983551732395a5c9cb93032234325c9ce3f172633c47098eb7021a2c443778cff1ba60e944e78c4920912e4e67a8b931db93fc6730835513be294c4da88b9186e2e7c7f88d1d1f3a38dc1d280ad17222d7c7d78d9f17b628a48668b97137d2e6667a8b991db938de6c1878518c1395e7098d7b1c7e33c45888db519fe3e741d24edd9cc2332c67a83a517b6412451d8d409e6325b477b8c5f0f0a31848358c1105e2438a793c3471c2534963f88e12968f23547094e6184fa384a6bdc4251c253ade0658e129607252c7094e85826e384a764c2151c253a363648e139c263a341d28ccb1d923a1458184d11d6e35ec7308e13074a332c66885731a623a345a38d2509023c9c68b8ceb1c0a2d248224e8599e234748654f2789a23adc6bd8b031e4e39847428b471a4a1a747988d891dba395a581cb471a4a3e247768e13074a332c66885731a623a34581896d16924112581cc111606384c1d28ccb19a23a345ce89df0f0a38dc68f8f571a4a33b45278e8d1d5e2f340a88bc321dd347e6be90ca9c6f398470983a5199633442b98d311d1a38dc5a48d1e9c6f384c1d28ccb19a215cc6988e8d16924112581c4d11d6e35ec7308e851802384c1d28ccb19a215cc6988e8d14462c0c7808e371a2e002c79e8e571c8e2d248224b039a4a33b451a8e611c260e9466590e1160632d469f4e619c260e946658cd10ae634c47468e61124e3e1a730c96d169241127c3ce13074a332c66885731a623a346b150838516219428c908315113cc62688eb71af63c9c7e94eb79a4a33b470983a5199633442b98d311d1a3adc5188d631d6e384c1d28ccb19a215cc6988e8d1e622d2469f4f319c260e946658cd10ae634c47468b4920893ade6928ced1d6e293c70983a5199633442b98d311d1a3cc44778f871cc225b45a490449e633cc47658ba3175630ac69b8d2519da3adc527851d0e9226645378f87191237c2798cd371a4a33b475b8a4f0b0214744cc8f311f0d3b2e7468e13074a332c66885731a623b2c4b68b49208930ae2688c2b189e28545e88e13074a332c66885731a623a345e78ecb12da2d248224bd1942a13446158c4f17a234dc6928ced1d6e293c2c08e7703861472765c9df173a34946768a4f1d1a3abc7a38eca942b285454b8e13074a332c66885731a623a345a48d3e942b384c1d28ccb19a215cc6988e8d1692411269fcd2519da28d451b8e13074a332c6688e8d1a3e35f48654d1f9dee317c6308ec91c260e946658e8d168e432c69f8d1e952f13446158c4f152e384c1d28ccb19a215cc6988e8d1ac52a5e5e88bcf1a6e34946768eb7149e384c1d28ccb19a215cc6988cbd1df238e47468a971d5e28545188bc9138a34946768a31142a2f3c5278e8d1d5e218c7d58134938b27346ce8acb13be27147348ee7176637c414a8f4a9a6f349467684d11a6d3b266928ced09a23b246818d7b1a6f16843358d369a07384c1d28ccb19a215cc6988e8d1692340c5ff8e13074a332c66885731a6232f477c8e39152e3abc4d98acb0c363bdc62f90451a062d1c6928f891d923d5c7768bf518c241ac54d8ae705e22e6c5af4d039a4a3b246768d031c260e946658e8d21c232aa7abcd2519da134426a836f1a6f30ac6274ec99c260e946658e8d1d9234dc7648d2519da3d5c51884d11b5a363c6bd8c5b14fe3a345118bf51c260e946658cd10ae634c47ed8e471692411269bd0e11955391e7428c0714f229ec7cd869f1a2e2eb40058e4714d332945648f0e9fb73a3470983a5199633442b98d311ac536b66928ced1eae28c47648dad1c260e946658cd10ae634c42688c2b189e3f6c5da8c5b1af62f445348bfd1a6e25b452a88671c2129a67648e8d14d13f6e7648e13074a332c7468fdb1a4a33b47ab8a311c260e946658cd10ae634c47468d6317ea3d5c6938f3d001636342688c2b189e34946768a37144636b45278e13074a332c66885731a623a345a38f8913962b7c58f887f196606445eb8dcd1ce618747768b491a8d272e5f08ae91eae002c6928ced146e288c70983a5199633442b98d311d1a2d2482c8ef71536272a7edd0e11955351e77b904520d6317c5428c609e7b34946768a371446384c1d28ccb19a215cc6988e8d1aea3c3c5648b491f323bdc54189ca9eaf349467686ef1b5a293c70983a5199633442b98d311d1a3abc7ab851d0bce23bc79e8d471a4a33b45278dad0dde14747ed8ec917ea384c1d28ccb19a215cc6988b471f12134453f8d8f164235ec62d80ad1dd625b47768d37160610e47e98ae31d0a2fcc748868f17fa41cc5af825d18c1351e6a38bcf1b6625b45a490449fb73abc70983a5199633442b98d31197a3be471c8a97080a11e45654eeb9dd60abc2f38a971d5e3d5c47b8fdb00de40c27edcfdb1f5a39626d9cd2519da293c5ce89df1b653b266928ced0dde36b45278e8d1eae28d428e85e711de16047758ec91aa23b247578e8d1e7a34946768a35179a293c54b8f57174a34946768a4f13c216dc7658baf1d29) (ReplayFast.packedGroup 6 0x409a512d08f1f3927ee41390269b7f4304762ceed154a3fb2558cfed19da3bb45a2905f18ad37666b08cd10ae634c46ec8efb21c22e146b14dd9a08a249c4b64ddb9bb62c8c6ec4e61969a398467a4f93815a3e4a779cef315622abc7624f939f2625b46df8ef9159e38e44fd908f170628943778a4f2092427c51b8a6b1e8e3b747e249fb9b523bce6408aab15523b126dfca252092423c5c1909f19c6293c3778dbf1f8a3b747a34c4998923d544e68cc0a06b12e41eb9034944b423c5c18f931b6a31245128db512da27c44fb8ef313f627e47f385471b513f9e7f38aab15522d545088c92944b151c6304f93a11e2e0c7c98a25147a28ec68f8f93144a3fc465e8d310ae633448478b831a2a3d5c7294d1f969a347c6f3800b015a25b47e58a911fcd347e68f8f6a944b3f14824908f1f3a2e0c84f8ed70dde02b45128faf14423b747be8bb719ba3d1c5ff8fb71f5e3f4c0908d4c9f6f2d3426a8fb714e634fc34e8b971e4934fe0908d4c9f2702b40908f929617302c3598b0a9c8f33842b98d309e7b28b47bf8f1321df0dbc7a34eaf899a419c7894d1f899a347a6f3cf5717fe28ec51e8ae71ba22d7c60c8b4d11ee13346f34f578be2161481a4d159ed6402c7e24d1f8bde419c6f24e5397fe427c8478b5f133e34ec6668e530d1e2c8479b8d1f1f89394e729908f1f8a36445108fef0a5a2edc67a86b31a29347e7f78cf4972f30e45858c371bc93ebe8478f9d207e3df276ecbd7144138a682280ad12d9413e8478b931705427e0868fc49a8f3bdc62f8c611536351a78ecac30ae53ad62b98d311979394668b869d1946423c6868e531d7636424e7ca4f14820d547e24b058b0a2c147ad4a4d8c3a29326e9c78512d935761aa90089e4f1d1c7944ca9a11e05b46c84f5998c22e147ac500f9c6e310c6be4bdd93323c4a6a6c96d00ae35345ee4ab39ed62acc012900e9637423c6c88fd30a5a31f2552c1cd0f863d1a621ce750f0a318273acb85203223b47ac4d259fe21e146304ec99eb231826c1cb6d17722e0283dd07b1b052f2e7648bcaa00734948014a33960628ca7d6cb471f59375e5a38dd69b0b36147094a079606281a7a6cd2517ae293c1aa8f4d188639d2680cd2518854176581905c9d533ff47094fb79a4a3eda878cd2521e12ee65818bb896ff2dfc754508ba116384a52bcb0314ad3ec65a38fb09ea33d4470949d593aa384a82bd0571c2539867308d0093c739844f15009a012384a7f7cfef1c25402e8058e129f1f3e3c70950ed9a4a43b2588cb111c253a167428aa4944328847094a279d0a289a831cd2520c5408658190209feb3a347fa4f7f9a4a3dfa679ccf31c2540de58190369e533a34794505fa0be384a4f2c9e51c2541965a39064a0332c0c80c505ba0b6384a50bca17163604c41408ca89e5b3cb47094a4d949a384a72ece5d1c253de667f8ea898972c0c6254b7196062dc269acd351d5133c66788d829af735ec7bc4f7b968e3dea737ce6f1c2536fe6928dbe9b3b3a146ce4db59af636d24e6ce851399321e5818c869e332c0c78c4f1796063c5a78acb031e2937c67938df09a8339846a04de9968e37a281ccec90585379e5a38de69bcb2d1c6f24de3968e378a4dfcd2501d13c4e692851c99632d1c6584c9b9a4a326a86bcd250e91426684c87b29b7b34940748749185e30fc6de8dfe966b2c0c8608b34a15b3fc48564f119a4a28b41d087c30e91432e4e389df1481367e2338fc4a097384c6228ab3201e00948254f9599962d2c1d2852b1699339e79a8ce69f7b384c6c18eed169a390471d83a520163ef2535cd250a3a29ac21f4c5d8cde3172754ce3f1b0734746c18ea91f2a3182754cea91b3e347475490cb080211dc7884d9f9b3e02a408e8f10a1972f0c5818e13219628a46c190d713be3aa460c8f1316e226fc5ca90391cba3bb42db8f46a1833d9c3aa8cec9d533aa48608f9518c234746ae8dd31d5234744e78b03219628a47548d5d21823e546308d1d1ca23c442298a0117222a6c4ef8be115ca08b470d89a921ee3ad462b8c8d14ca3c7275aceb51b3232345f28cb51b163f0c0b3909e9d6b384c5818a9b15ca114c1168e1b1b1a158c5f090f70d2e2f0c5008eb51f12323465a8d951f8640e48278f191dda30e462382f11c51273e4938e2e9ba7367c5748f5d124e38ba728cd1d21962a9c7288c031d5243047ca8c611a3a35747ae89271c5d39466cf8b851ac2323465a4f5d95ce2a6c5f0822d17fa3d743dd8a8b1c361a5c4d48f5f1b3235b27cacc151d52347471b50cb9a3a432a575ca0f13513e967098bcd146a3e927a3cb371e8e3e227f6cfed16522baa69ecd3d13cd2bae6768aeb18a635524dfc823137d3aa64b68ea8993338ec7764e6d818e15e46fa4e3b968a38ec5a28a5f1cda410271dcd2f164a3e227f8c9f113ee3d62847cb25165231f26a2ce1314a6311c63e8b29054a2e0c5a685991a8a2f5c8474b939c2630b47c78cf8938320fc7e24e6d96523e227a3cd551ccf403c6294bab9c26294c2cc8a41173e40245d58bd71ccd3f1e8248d31197a3f1a733ce131a4a1664733851d1e8e13547364b9995562aa473f4a419af6290269ed035021a34f275bceb713ce2c047c48c370d662e643598c3713ce2c047c489c115ca33b45c98d1d1b0631843c290d6938330043598c3713ce)) (q (ReplayFast.packedGroup 6 0x249c0738e13168e3ff47178ce11a3a3ecc71f902901da33fa6ebc47d0b32419c0768dd69a3302b46784a0f9a32283a799c1b718ea26a454d8ae715d21d0c7998be917e22a0c6cc909c941f3bb45c68f8f1c7534665ff8d191eb635d450749eb953638745738e29074a332c574904512da27ac5ca8d6108a602b47548cf10af242f424c86971352004c0db8f5f1d5a31b46828c751a8225b47da828b1dda2e347c28355058a3e3c66285a71c7535067bc800f13ca1c440ef8d4117b62f545c68cb31a3238ea84ec4b907ae3a22714cef718be41144b68e29213a2d347bb90491c3a41144b68c1515ce0bc47b98d47036e31d468c8e3b138e3e3c7e24e298f0a318284ecf77209243bc84e8e1d1c523bdc62f904512da30444e3878518c22b9c54d8ae11c762ffc84d8f99015240bc5418cdd00161a3c6c6906d1f0633c482b8cf4a13738745739045023a114c84d8dd0a13b41144b68f772092423c7ce8e1d207e38ec4e38ae19f1e3f1270ece1d15c22a2c84e50ef89aa43ba545cf771516332c1d290491fda41144b68ae113be2e744da8fc317863612570ca8b19960e948478d91208a25b47bb8a8b19960e948248ae11c3a38845618d7d1cda38bc71b8ae518222aec71d8f3d169a229c3dd8ca118fe004c7984e6da08a249c4b64abb9eee2a2c66583a5209241144b689c71f8a3e3c7f64e21a08a02b44b64f3d9eee2a2c66583a520923f145298fed0b323dfc79e8f47148e29325d5c46714622eaa7bfca4f0b323dfa742ce851f89387677b8c5f1c3a3184822878512d938768228a8b19960e948478d911f8a3ddc824896d0af238747cc8d9508a60d547548b4d08ee031c71080131a0a2aec162896d0b4e39847364abb9c763e3c7f64e1d9516332c1d28fc5211e364454c89ff1f66387460c8abf15763dcc5a690450af20b147bb8ccb074a4124847896d14b238ec2d38e611cf6311c24c8df5017633bc7708d890a5a2cbc5908ff29cf741144b68f7719960e948248a591c7639842d382c51a963d1c66e8fad164203b467a8579093241f41458e7b18163a7c14584c9021641bc7034e7b9cf60b8a6a5ca5317ae18747374a59a11e296403d8f4711463eb270eca8b19960e947e290451eee41244b683551c3a2a2c66583a51eee41247f6904512da2a2c66583a51f8a39848478d910b4e277c4938a53153215e46018d4b13fe3ecc5c882c5173a26d424c907d08260b8c05d8c7120da3b8487189f919ea288c5a58bdb219a2db46b19063188e36242968b2f180e2eb270ece3b1f1e3fb2730cccb074a30dc240854f1cc138867108ad71c39374e6e98c609bb32f4c6ae4a8b9eee2a2c82483a51bb23bdc62f904512da29ec53c80ad19e212b45538eed10ca41ac822896d1dee02b46788a8b154e3bb44328dd918be2a747188c03208a12b47b98ae514fa2a344d44e318f0a3182835cf990f0a31848358ae51536114c5638e310d2e26a40098ead18da2a3463f8fb517ca2a1c7bc8c3f00523fbc6594aa79bb241144b68ef7015a33c42568b911eee2a2c8248cd10ae6317c5538d611f32039c6018a9d17d641143c2896c97d7318424c8ff917d22fac5da8bf920720e9461b897b01da2dfc7bc8771051623a46fb8cef1c0d40e681c84f1195a327c6be8b8519552a2e822896d151641144b68ef718be43246ec9045095a2d544328c151ee62b946a38c1d0f76316260eca9b15ca30745f290d0a1931e146304a8b815a33c2546cae5095a2f846cc8d4a96ab2d54822896d1dee317c5468dd9154e3e6454e8c031ac233442b9904512da2e440568cf11ff22fe46008e3b179613c464f8cad19562b846be4a8d8f0a31827fcc49915ca08b45f08ff9151a2a2c782869f068a328c79a8d9908263a0c58f8643219235b27fcc49915ca08b45f08d9b1ff226a40db8f5f0f7636645834aa7954e3aa46ca4b559bb22d548708b9315d63d048224aeb9f322a645729045045a2d341d2896d015a33c424c8aeb151a2a2c1598d35140232ac6018be11dee317c8228f351fda3a0c51689fb0c86409c61f8c011a122f62500c69f194205b47c24aeb89322a645728c031916366c7f68e3b1ebe2bac5c650d197c226a46cc90d095d70d547c74b9397264114572822d17c225b454d80ad19e22b1c87b8aeb165243443dd8f84972741147fb896c96ab41144b68b9d136a3ddc7e18bc315c2277c6c28fec95c32b845c28d609f87203c7e14c998b32419c7f3ca4f1e2537668228dd91fce25b466885731a6232644938d629fcf41144b68cd11fce35f44938e2e9fcf37647f3904512da3bdc62f8b551fce3bdc62f904512da2e4c82280ad12d92e4e6788b93090241144b68aa71b2a2e544ee8a0114f629e47bb84530af22a6c23b90bd1c62387c34b89a91d5a31b47da8fc31cba279461c8f791bfe0e9484a8a2497271e146304b5596aa31848358b93015a33c25c9ca9b208a114c4b68aa71b2a2e544ee8a0114f629e47bb8579217a38c434b89a91d5a31b47da8fc31cba27943a58f79074a41247b58b931fd92d56822878512d93f9e77b8c5f208a25b443282f119e2186c6304c99954e3654754904512da3bb45708d7d124e38ba570d04512da2a9c6ca8b9513ba28045e18fc3145229945b88f4697c72f8c58f8ae0a04f209c81390630636419c64c49f98cba0acc7104a37945a) (ReplayFast.packedGroup 6 0x15cc7898b4b1586419c264883d19522d3428c884b073634b46908df29ca31204728509fa11e36446c48ded0a5a301c63e4d01a11619ac6804a2391da2bba7cbcf9716d9321e67a8cdd20af073482b4a3d9f8a411450e908f170635145a68a3d208a423c5c18c47149e16646438f13146a28b45118d91213e229c6008f45211e2e0c6238a4f0b32321c7898a351446352c84f869f166241148478b83188e293c2cc8c871e2628b451a909f206a289481f8b6d16912cc64b68fdd17322cc466e8fd71eae2e247e34f45950e2d246718b6d215a40fc5124a3d9faa423c5c18c47190e3e4a6a2d09f046e0a9463e4a1da13e40fc7ab8a249663427c6008be1180a2c845988a95153e39fa643d045211e2e0c84f8a49190e28745168a351a8a16145b68b48990f41148478b83188e352c2cc8a4f213e26fc6438a3d144a412481f8f4716da0e845a44c87988e423c5c18599149e26fc6a58b9f179a275464389df206a3e948248f470742295c7a28a5a990f311c8478b830b32293c4df8a3d20923d1c1d08a7514ae321c1188ce31b2d28f68478b830b32311c51e8a3b1f6202446584f1d991a32d24dbc9ed19960e945678f1d136d27b64db8cd10ae526de4f98d31197927ce4f989b713da365a6bbcd771de937166e2857321a6332c1d28acf158537164f78d311979434e8698dc493df26d44f7503593be427c8478b8306aa35ec6a28599046e2d3284fd08f17063dac4e0909f206a40cc6ec8fc4a06b4114824909f19a215cc6988f6b206a2d2284fd045211e2e0c7b589c1188e427c824905d213e412481a8f6aa0bb41745859045159e29ac561908f1706293c8248a2519962704623904f210e30b43a58999169a33e48458c9b1e262f4c7a38c4100a229cc5118a3114de2d2c6f28df1107a199c5da8bbf19b62bb45c083eb19be133c6548e4f1b252bb65a4904496172db45a44a6ba08a15cc6988b48a0bb293c51a905d1dee435c0e18a7521163d1a81ad08f170627046238a4f21e23d1c680908aa13f423c5c18f6b213e2d3481a89c114d632f45b68db51ded29ae7b58a6b1ea936d64cc8f8f1f8929ae8478b83138237647e2509f9ed628ec6238a3d211e2e0c2cc807b1bc93e4e52785991e253df67548d96959f423c5c19045159e3df47c98b6d213e293c3778fd514d63c4c0e68f47209236d46248f55178233027becacf1a6215cc668908f1f8a36447c98f7d14a606445b68c011706427c3778b11146a29ac7968edd19ea3c4c5db8f47188e1d548248b4d1b6a3d5458586b30a32338c27e8ee115da28dc42f8c7d16562d2a77bca4f146a03c47894acf815a32f477c8e3912da2b3c4f78121159527d677c8e3912da2b3c4f78121159527be4f789f51b2d3e5e8108b809f3b1f0c6254d958d663942586cf01161a3c12724ca7914f639226bbce391aee0e946658d949aef27c46bb908f1f3a315c4ff8f971dee3ddc71c8ef9197a2db469885731ad63dac6798b829aef27c44ff8f971dee3ddc71c8ef9197a2db469885731ad63dac3c1908f1f3a421c6aa8b2318a635dc7868ca519a230dc5909087211e3cdc85a8cf4994b1a3c6528dd119822fdc6718e8517013c3671c8ef91eee32f45b689f113fe3e5c77b8d310ae635ac7b5908f1f3a35545918c531aee421c7868fdd12da2b447018e391df23ddc65e8b6d13e227fc7cb8ef71a6215cc6b58f6b211e3e746aa8b2318a635dc3c18d329c073e4c5614ad197fa249c6604f0d8f061a3c3618f0d15a2380a6bbd08f14462b8c5c18cc119c6293c2d083a11b3e435a6b5c783211e3e748438bff1f262b0c74f84811ad635dc6038d0d160a2b6427e4d6b97fe35ac4cf8d3b199a37b475d8c091c993dde7bb8ccb074a423c4f88f9d13c2315c476905a93c33ddc66583a513c23ddc66583a5211e27c47ce8d551646314c50c8f9893c327845cf8fc493c33ddc66583a5211e27847d28b829f332f0c4768b709eef38e47bb8cbd1df13dde6988cd10ae5365666885731a6232f477c4ef79c723bdc698857319a2332c1d28ea916993bde65e8ef89c5332fc6304f2f9e5e3c027fbcd991dbd32d665a9045a08a25b47fb8e291fda3bdc6ca8f771d523bb27bbcf7720920e946658ef71f32411483d85791536317c82284531c3a04745738ae92136386c5f389a9036e366463a8ba121ee3a2283dd04520f625b262fce291f06387277bcef71c52387462f89ff1f6627ac822878512d927ae63089eb1532311c5ef8e291fd92f7e5ef8a83208a25b45c880e7179628346f487ab1bc52a0e7c18eec953327ac822896d13fe3ecc0568a991c3a02a45738b911c523ddc7f69049074a332c668857315062fdc5fe8cf10af2249c77d8c9f09e22f2c7768f3314112a0e7148fed1c3a02a457390451506346400585791b1a404a7c1d08719d92f7e7bb9049074a332c822896d015a33c470e82a300f63de477680e117bd27ae54c8e1d01522b9c7149045197627ac7148e1d17fe2d1467649eb9506002c6c68a851fda126468ccf7720920e94665904520f625b2714cef718be38a463090450f0a25b2533ce3b1a5e12e47764e299c3a38a408e8a669c5338a41d28ccb208a25b468c89eb1b2a3ecc54d90451c3a2ba47ae8ae71c520e946658cd10ae634c44b68f83135206dc7af906d18ea3de40078f33141e375c5ff8f5b1aea))) (q (q (ReplayFast.packedGroup 6 0x33d683e8df9058a190c145830317323f7467a8f6d18ed37167e28cb518222f346468acf1a8a37146a28c112086423c74f88651706292c7e88d4d000e36226e2cdc5136e2b0c2b98d7d1a622ffc65e8ef9168238e44e48acb03e63d4a6c4cb1b1b11292e74f8a311b3e292c4e68ba9176a3cb484f8c251ee1410e65a8bcd191a2b3c45c8481158635f45ff8b6e950b2a6c1788a8496df41145678ac30ae634c465e8ef91c722df46708c1116822724493870f1ea5272654d8ae705e227245b74b418f0605f4385904316812f368478bcd17053f565c28a2320312f368228b7d159e2f3474f8ac30ae634c46708cbd1df238e44db8dc518463f5461f8bc1139a249c5654bcd9f8a41146118b7d1faa2f345529049148227dc4ef8c491eaa367c66049f7a08a2df45e68aa5209229048608b4d211e36446118fd5159e27dc65e8cc119c634c46cf8a270ae627ec62489cf170233445618c2f17f62d2c41e90de93ef411482489f713e22df48568f551fe20d54833816506ce31847f78fbb1e2a28f45678cd1158639848418cf49e2b15cc698892719c129065278ba9178233047aa89df06aa35741b38a40979b2f0c5e650df947a398484f8c1121bd2f368228c2316fa3f545e68acf1e2a292440985991ea22d346ce8d310ae633445619045090221946118b7d1faa3c6460c8f15179a293c5cf89d5211e364451e88131332070c7a88a751b3e291c0c38ce11982337c7378d8318961d9c5ba8f471b7a1a74824830319de2a248564a75949e28f486b8fef201220d453a8cf517ae338c7a78e6b210642b26ced04516fa33845a48d9f12a23672524d045173e293c6118b7d1faa3c4c4df8d9f1492291c53a8cc119be419c41a90491f4a3d1c0398e6e96fb41145678b7d158615cc6988b4918fa2892683cd071c9131f665a896d211e2e0c63e8c8d159e2df45618d7d19e23c3c51e8fc506aa36447c78c110f763dac6008b231e06345c6ca8fd31d6e33d482b8c56944b28945918ab2944b32d45128d17159e2df4561857318fa32346be908f170634c465e90ad20922a945dc8c9f17f233c47878a3d156636547e98c86944b32d45678b7d158615cc63e8c8d1afa423c5c18d31197a42b48248aa51772327c5fc8a251dae133c6088f02956732d463e8c8d159e2df45618d7d1ed62f1451485731a6232f48568a251566412c5038aee96fb423c5c18b7d19523dac4e08fc51dee26647c74b7da08a2df463e8b6d169132a651e8f0f10ca32a48478c010902394484f8d910d3a33bc6088df496fb3c3c4328ca9211e28f45be8c010902394484f8d910d3a33bc6088df59e062c4c6fa4b7d96fa3dac824908f170643c652789c121e234047a34b7d9ed62df44b6908f170627046ec8fc496fb42b465e8d310ae6334463e8b6d1ed62df478788651952423c145839b0a322f4c7668d9097a73c3c28c839b147a2194847820b1bfe30645c180f120312df667a82a316f939466548f0f180239427d6cf4701ce3eb2787d08f17062d347878bd318fa374c5b68b4d1e1e2f4c6e98599149e1d547e28a35149a3c4c5248a570eaa28d48768c41211e31f47878d91159e34c42b98ac319a22b246008599147a352c7cb90632092133c3b38b4b1f6220f461b8eb30336427a52bcce320ce41247a38a5719b208c42588ec89efb3be471c89f31de6276c44d8f270f0a3df2833cd7b13be3d526e9d045169a32f45a48dd31a964122787cc7d211e2c8c5648b8297a7423c5c18cb5208a2f4c5728c7d191a2b3c5648c011e0218f456185731afa34c459a8b48959341142cc8ac897a7411463e908f0d3e2f4c65a8c7d191a2b3c8478c3f1952430c7874bd397a6419c5c18c011591419e8228c7d211e2f4c5c18a4f20ce423c51e8ae517062f4c63f80131a2e1a7434f8f3515362f8484f8c371fb232d45728c7d191a2b3c8328f7b183235f45c58ac29fb341247e28a4d19ba3f646028f389593293c8334f0f97062b0c7b585991dee35f2833cf6b20ce27047898ef7145a2db45a44bd3a11e16645c14c7d97c2423c5748a1d15c62ff463e8b2317a61a7c68b8f3500161a746e88c191e1e2a6c5af8e83169a2c847e2909f1706293461b859920ca3372787ca1d17fa2b8c5e98d1700163c3c6e88ac918321a74081869f18fa2c8c84789e5169a2e0c7e2909f0b32293461b90651bd6337455f8b2117e5374e8568ff11ba5352e7bf8d4a93cb411450e8d1700163c3c6e88ac918322b3c8478e511b2a1c2c6788ac3170633d42b989e51a6232fc5b48cbd1692318467b89db02ca3ca25e9cc7d16462ff45718c111e012a7e5748a9b16be41640054d4ba1de3d1c6a58fc49ce33f743478e70949b2f5c5264a9597322a5454f8e809647423c4538d9098fb411463e8a5f16463dac7e28bd3159e423c5298b83138235744b6908b19522b0c2b98d31197a2d2485690f118a63442845cfc51ed62f4c8478b83138235744b68f8f184a3fbc63e8b21164636445fe8ae3143a2ba45f08acf21161a7c1a28d17194631fc79a8a951fba39fc6ac8eab0016104c7258aa115462a7c7878153181e3c2c67a84cf183e33c45878c111989422e8478d9117fa2b8c6088b0c98fb423c5c18fc514a631f48478d911ed62f4c56789c11f1e3fbc6ae8c250e9626644b6908b19ba42b48198cbd19c633d46988a2d13f6) (ReplayFast.packedGroup 6 0x32d47bf8cd1170a207c2b9896d145234c465e8c01201e34946778fef185233ac702869f194643042098d2a9d8b33c4056896ca0fb34c45a44f039a622d245c8cbff196a2e443c28c609ecf3cac40f84ad1ece3c0c70282c51946104c83e84811d893c0e40f84ad18023a1c7c2869f05c612047818a8f20f930a66148b251652406c58084811bda302c7bc8e3b19aa19b44c18ea31d1e3e6474d4e3b8f8638ea7f7cfef1aba3de45db8cc899df1a7427e8cef218234aa71bcbff1efe38dc59a8cf09c6f02b44b64b3599a215cc59a881f095a30044b68cd11c6e25b462e8cb3196a3fb45268cd10ae634c465e8aa51ce938de34f82e309fa3c0c0b38a8f20fa120471b90211af92cd66988b48a04333442b98c9f20422ee459a8aa51dd934ae5228ced16021f0c0e6848110ca2cdc6958e869f4f418c69a4bd7839a3da2788cf1117ae3da2664cc01103e332259acfed196630246f68481166a3bb25c8ca2919a215cc6988cbd17223e9c7cc89dd14ca3da2526c78518c13dfe66885731a62411271dc1cd166d2ffe5ff8d771bc132ee66885731a622d226f0c84d124e2b2a5ffccd10ae62ffc6988b491bc232ec71d8f7f1ed229344e04de19aee33442b98bff1a6232f46298b451bc241045fe8ae315d239c46628c3f211e27b46758ea713ea33c2662cd7719a215cc5ff8d31197a37848208ae317c22ba484789ed1536331467889c11fde288476e8f79176e34bc59085e120b23c92753ca9b17c218f424c8b0d0d3e0d146518c7f19ce3a9a662ca9b17fa2b8c7388c53168a18f424c89c11fde33ac7bc816d161a0a2c1a28ca318fe3a9e7538413002633147838d9a993328b464c4bff9aee37848208ae315d233442b98bff21c232ec6988649207e32f45a4908f13da3e4c61f8bcd1f1218f45578a92979b33c408689e6a1c335dc8708ae915c62ffc7388ef319e202b40908acaa1c333442b98bff15c639c465f908f18c13e4e5168c471f262c027d4ccd10ae634c465e89f49de7207c7c449f5815a27d24f6c9ed1de5332e6658fa8996b332c8708cb49ef32f347bc50d3a1a627b47194cd199963342751d0d313da3a8a822cce1208934d65e68d3499e3332c6784acba1a627b45654c9f993e32d25a4cb492089423e6bb8a5e9f132f8431e8a9b0932322c780869f068a328c6738c5d1b323a9c2098cc51d0e3c1e41e8f0694bf27b4869878514bd4106665904519a215cc6988ce094bf1ab45654a6799da3cac7774e3b9c76299c7768a5f07ae4102580cf851dda2c047c44c53964a2ca48204ff780163fdc3474de19bc2249c4b64f2b9aaa2ca47958c529bc3332c8228cd10ae637845e68ccb211e30fc5748f6b17c22b8c5fe8a870d3e345c6518b830826311c65d90631a6a339c7ae8cf1021a40044e0909d0be240fc2c28d3d1c8137866988b489ebb12b408584c91989339e3218ce6a11f423c493896c93832d144f3508f95d2423c54d8ae713822f845fe8f5d045a04746f08d171e9241645868c511699423e8228ccb179a25b44ef8cd10ae63dac8478c47197634c48018a4f197a2d246308c8120c628b47d38d351e263e4c86b8b9503861bbc1d08c111cba33c460c810b210e3fbc7a68f791e8e3ae4776508f999633442b98d31170625b48479045179a2d2465e896d145a27ec69a8edf17fa2b8c534800b0d1e345c85b90c314d2002c5ae8d170d1e1ba45fe8ae317c22ba458b8b191b32054c6088e27151e3c12861d0c3168a33ac6088b0c9dbf1e14640508fa11e29146ae8bd718222ff45718d17161a3b7c6768f2b166d2d3658a8ede938341146658cd10ae634c4670508793ce421c7204b8380163784534cbfd15c629a2847cbfd15c62ba48478b4519d9423e5098fed1965284e5f08b1f130a284c5438b7d99ce1a7a7b5cccb208a33442b98d3119c127b666589eca1a7434c665cccb179b0e945e68f6b16fa423c5c189c1169a41248568cc1179228c46248dd91f8941268228bcd1ed6423c5c18b7d209243c48218cdf211e2e0c5278bcd1ed627045188db51e252d364b68bcd1ed6423c5c189c11bb23f12821cbcd1ed619ac2d08f469ba31c2c6e84bcda11e2f348218b4d159e2db45c1904516fa33845188d9f197a16647c990ef20923d544e39066959f3f145678e9f158615cc6989043169a423c5c1904514a62d2465e8d4b0b3241248658f549d3f410c5a6908f1d3e3f145c18b7d1a9616648248e5713be0d546bd4e9fa11e2e0c74f8fc50a9e2df461b8cbd198234c46cf85731fde390a61bd04520862d345268c3716fa27bc7d6896d13be0d547308bab19a2391a7d6d0ad1d52412457790ef1f593a7e74f8bff143a410c5a6908f213e1a7427e8cef1b223f14608907d058a338c8568b83149a33745908c0717e63c242bf8df899c7423c74f8a1d17fe427c6c8869d19de304483e883d16fa32f46608ce31a6215cc6688b4b2086423c7ca8b831b3e28da821d045179a2df4567908f208637146708cc11a622db477c8573143a2ffc71c8cd115863a7c84f8d910d3a001c7708cef1a76217c5af8cdf182221944f9907d1bf20b1441e83031de62d2c6ff8c191fe9371665a8acf1b8a2b0c5e68c8d1afa2ffc50e8b6e9b8b30444328e9f1b8a410c61e8c45211e36447e28d45138e2e0c6cf90091fde2edc5eb8c3319ea02ec6778ee11b11)) (q (ReplayFast.packedGroup 6 0x399c6df8b4508022ccc5428c0114263bba5dccbb9193e2fe47fc80ad19e141166989044a0c72ffc5558cd10ae634c45a48cbd045a2b9454e906315562ffc1168ae5153a03c471d8dbf039a1f0c178840116662a147b48fb91ddd418e5dc9063193e34d45fc8167056619746334eef8f763bba65ec96d19a215cc6988cbd1eb22d224ffc9ff19a23ad45774dbf9b7e2aaa7accaab13fe1e147ac4aab97fe2aac5cc89a9214e2aa486980a915ce3042869caa9199e434a608cc111166404c67850d38e1e21348694ccf924e2aa2555caa9124e25b2554cbff15522aac6678e45196a2f8467880ad12d9391666885731a624112667cb99199e3914768869f2082429c5fe8ae3142e2f8c6088b0ca14f2ffc66590a697c32ffc6018bfd15c62f8454e8b1f1af21a7c79a8ce71d0621fc69c4b1f98062ffc58f8bfd15c62f8454e896d18b23fdc65983551b323e3c6ec8f831ba23bb26cccae31b32314c743881f0d3e42da629cc53168a33aa5f1cbff18062a745718be321562c547264b1f97fe300c54e8be115c62c7c01490b70d3e3cd47414d9998062f846298d99103e1a7c7cd49ff93fe2ffa554caa917fd300e6018bfe95572aac5ffcbff1aee37825ffcbff1e3a2f140788e6719d92f165e28f1d1faa32ea5e2cbff1e3a2f140788e6719d92f165e28a331e3a33442b98a9b145234c45a44a339e3a2ffc5198f1d18c23c746118cd10ae625b46988cbd201e2d22519c0f11cce33b2630ca3318c12f1666885731a624112733c02502d6399a514c22d15ca28a45ff8bc519a215cc5dc8f19193e30645fc81671b163c142298d0694672ffc6688573146634c465e4f1d99763c748208cb517fe2ba45718bfd201633c45c18c4713be18f454d8a531ff2299c5868abd1fba1a7a4efcb83188e2ffc6bb8cd10ae6277c5298f831bb23184515889b1e4e34c465e8aef0f0a3a3429f8aca9d1b3a344eb4dd9a01633c45718ae917c225b46ec89e3187e3de485b828b0d3e3cd453390e51a71294e529883f1f1e28b45ee4b8397fe402c6788bfd15c62ba45c18e71211e18f46418abd1f0a299c622883f1931423e5c1908f18c12e0e5718bff12da2e0c6ec8d17187e42da7c1cf831fda3bb2733ce671aa93c7665d8cd11e3a32d45ff8cd10ae634c48228d7d1cd640046238bfd15c62f845748bff188a42646238ae30052175c85b869f1946427486c841315623d747d3509999663fb48318d350992426469c8d790c862df2735ccf1200239aa6bec96d1afa2b8c80090ce9afb02b46784f1d9e3a41046be8afd19662a7c7898ae917fa2b8c31e8c5902da2c3434f8fdd1d4d3c4e6788f131fd92a7e57e8cd10ae634c465e8a9f18c2293c7c18f7d17192bf666885731a6232f454f8bfd15c62f8457e869f15f62fb44fa8cf095f733442b98d31197a2a7c6308a4f1f062bec7be8eec97db00a45f64afd95fa2ba45ff8fdd213a2c747448a611c82417c5214a4f9456311c5ff8a4f02ca26fc1d0908720be290a54fca9f1f5233c2789cbff1e2619ac2d08a42953f2b8c5fe8e7115d22a7c52f8abd18b232ca55ec16d1d4d2a7e5748bfd15c62f845ff8c4500522c7c2eb8a5f153e126454d863d157a3cbc82c8f430f8e0cbc5a78e2c963b2c746068a9494bf35dc52f8c609ddf3a1c4d44afb95f6316255ec5d70052126431e8abc9cd7311c7898e6b188e3c4c57d8eee9e27293c51686ef122e3c4a735cfed1965433e5fe90cf17052ffe6bb8bff1cd6249c5ff4e6b909a2b2a521ca4318aa39aa5ffcbff150e29e46688f1d1afa311c65d8fd599a215cc6988cbd1fa929e65438c4717fe33442b98a7914f627b46458d31196a2e44572822d16922ee464f8bf902ce3c1434f8d1718fe3a0416e801308a62de46ed4b9197fe322c66885731a6225b45c88b489917322c4b68c4719a215cc6988cbd1692403e668900e93db33442b98d3120892a1e5ff8cd1150e3c748208d7d13da28d465d8cd10ae63c5c6988cbd17fe3c746be90ad19a215cc6988cbd1aaa2f0c65f90191f3a3f9a51accd10ae634c465e8a35215a32ea51accd10ae634c465e8a351786288c5b88bd71e31288e4078a22a15b32fc8564fe7839a399a78bccd117fe3c746be8f17187e207c4538cf119d633b43778e3b146a3f9a78bccbb1e2e32f466885731a613c5e6688bff1e3a35f465f90ad14523c5c64a8b25165238ec59b8b031f1a40dc5774b03960641fa64accd10ae6325464f8c0115ca2f84780869f1a2e3f7434e8c091d0e1d9c6f78bef18163bcc7bc8cf11622279a780cc0115ca304478050ada15a28a45e18b8520322dc4577905b1d522d6c74d858a997f2e1451149ed99a215cc6988a8713d93c5e07c87c31e2d31866bb8cd10ae6318465f8e931f21277e6bb8cd10ae6277c4ed8da91c5127b66bb8cbd211e27b2604cfdd18122c7c5a88a95180a3a22543ccd10ae62a1c781896d17fe33442b989c1191633442b98d31208927065a28d3118a6411465a8a291382294c67587bb194230fc6ae8f1119d93286529822d15ca29ec53c8ca10d3e31fc740801308a62b1c5bc8ced19e23ef40868eae950f34c45a44c8b92da322c0568cf099172b946008c8b103e114c6838a869e0725b466885731e0633442b9907d1d8a33442b98e3712da2ffc65a8d31197a29147bf8d251ece310a692ce3717fe) (q (ReplayFast.packedGroup 1 0x249c4b64cd19556334465d8b8513fd33466688573208a300c5ff8aab197a25b46688573153a34c45a48bb915562ffc601906319da3cac65e822d15ca) (ReplayFast.packedGroup 0 0x19762aac66889fe95572e145554cd199a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040040040100000000040440000020040400000402000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040040040100000000040440000020040400000402000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ _s 11 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,25,34,58,66,77,102,106,114,152,162,174,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b17,b29,b33,b38,b51,b53,b57,b76,b81,b87,b93,b102,b120,b121]) rfl
