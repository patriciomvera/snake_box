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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 48934106603545)) (leaf 5014110)) (.fork (leaf 53565813) (leaf 55024167))) (.fork (.fork (.fork (leaf 4227425) (leaf 55040553)) (leaf 111610833232003)) (.fork (leaf 464449839883) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 140202833862863)) (leaf 846815667870933741150711365654)) (.fork (leaf 99515801968661) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 135805726941411)) (leaf 470758843163)) (.fork (leaf 101716973494325) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 124807791796355)) (leaf 132505178546321)) (.fork (leaf 92918464454791) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4227393) (leaf 4211031)) (leaf 4358453)) (.fork (leaf 85214097530891) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4292891)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4407767) (leaf 4243813))) (.fork (.fork (.fork (leaf 4506083) (leaf 473711993635)) (leaf 121510062301261)) (.fork (leaf 51129237069845) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 708149458509379421723259224078)) (leaf 40134925950981)) (.fork (leaf 4489697) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 42817151055) (leaf 88521357615247)) (leaf 55056939)) (.fork (leaf 52212482138) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4325753)) (leaf 955748349207967563039883952259)) (.fork (leaf 4522451) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1188490447982663666200514658400)) (leaf 4571535)) (.fork (leaf 1059748007188411278803332268172) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 136904835670185)) (leaf 4522397)) (.fork (leaf 4391295) (leaf 4358465))) (.fork (.fork (.fork (leaf 42145980485) (leaf 29139004465157)) (leaf 140204444672231)) (.fork (leaf 4424129) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 649)) (leaf 461765157637)) (.fork (leaf 53823291506) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 4473257)) (leaf 15976151900248694787)) (.fork (leaf 940910596906454227163330347068) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 43891023967)) (leaf 136905372803303)) (.fork (leaf 703197093815532109814848192524) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4506029) (leaf 117110136348821)) (leaf 4596271)) (.fork (leaf 4309329) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 123709622460617)) (leaf 140202833862815)) (.fork (leaf 1247920940039705221736103870584) (leaf 478410187567))) (.fork (.fork (.fork (leaf 53926305) (leaf 99517815234611)) (leaf 139104127393965)) (.fork (leaf 4432411) (leaf 48933703852041))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 139103322218709)) (leaf 98416693764227)) (.fork (leaf 461496689413) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4489723) (leaf 22541666164741)) (leaf 85218258313243)) (.fork (leaf 473577759523) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53331750395921)) (leaf 436126442177)) (.fork (leaf 58022805) (leaf 58384765))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4489665)) (leaf 106115691372703)) (.fork (leaf 792339658304644129070137081888) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 451026428647)) (leaf 4587977)) (.fork (leaf 4243837) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4366867)) (leaf 139105067163771)) (.fork (leaf 1188499817268455153417153937504) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 625)) (leaf 4588001)) (.fork (leaf 53008689) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 122) (leaf 85218258296859)) (leaf 4268551)) (.fork (leaf 123710025162959) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 76424849481731)) (leaf 87420906365063)) (.fork (leaf 136905641205941) (leaf 53401953))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 132506252353737)) (leaf 118209782210711)) (.fork (leaf 130) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 34636696870927)) (leaf 58383297)) (.fork (leaf 4588017) (leaf 132506252353743))) (.fork (.fork (leaf 139105067245789) (leaf 68725718491165)) (.fork (leaf 114912724033613) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 119311441666247)) (leaf 99517413531813)) (.fork (leaf 67626206978075) (leaf 172))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 72018481422339)) (leaf 134705544077493)) (.fork (leaf 129207986053219) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 67626072694811)) (leaf 127008023060679)) (.fork (leaf 990414902064898750246514917392) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 66528305913909)) (leaf 4358451)) (.fork (leaf 91818818592899) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 55237185)) (leaf 98)) (.fork (leaf 141304224751841) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4260137) (leaf 53762445)) (leaf 4456943)) (.fork (leaf 655) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 673482905652448238364382052364)) (leaf 454248047345)) (.fork (leaf 113809185431687) (leaf 451160662759))) (.fork (.fork (.fork (leaf 40132468775) (leaf 109410601984131)) (leaf 119311441764553)) (.fork (leaf 56531679) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1109252612881106658073752371264)) (leaf 99509627953173)) (.fork (leaf 58384665) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4506097) (leaf 4473303)) (leaf 1049843277800734667185996464168)) (.fork (leaf 1228113899115946189564484649072) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 114912724066501)) (leaf 45631544647683)) (.fork (leaf 14844279480323) (leaf 442032743119))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 7129)) (leaf 58384669)) (.fork (leaf 455456154355) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 443375084243)) (leaf 56171187)) (.fork (leaf 647) (leaf 4440517))) (.fork (.fork (.fork (leaf 57285435) (leaf 4374849)) (leaf 4440493)) (.fork (leaf 935920755438411884356153589818) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 40134926082057)) (leaf 445254361817)) (.fork (leaf 31339638497305) (leaf 4342033))) (.fork (.fork (leaf 131406606491791) (leaf 85221614641283)) (.fork (leaf 767577834835439090877182820374) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(limitC h true)⟩,(endC h 13 true (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 39058595863)) (leaf 29140078370853)) (.fork (leaf 56548065) (leaf 5021748))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 121510330736797)) (leaf 30238650343447)) (.fork (leaf 1158785629363652716749034520660) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4538849)) (leaf 40134925950983)) (.fork (leaf 4555179) (leaf 4227433))) (.fork (.fork (.fork (leaf 4571523) (leaf 87421711769627)) (leaf 125909315919971)) (.fork (leaf 665) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4440477)) (leaf 139103322218701)) (.fork (leaf 70926621024345) (leaf 4473289))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4506057)) (leaf 671)) (.fork (leaf 4210975) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 70927023808609)) (leaf 469282267927)) (.fork (leaf 4211071) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 4456849)) (leaf 4342019)) (.fork (leaf 1044890913106887354177939357734) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4407723)) (leaf 4391267)) (.fork (leaf 42334217707533) (leaf 475322802985))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 443777786579)) (leaf 4571537)) (.fork (leaf 11545476112387) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 105014032031887)) (leaf 4407719)) (.fork (leaf 57105189) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 657)) (leaf 41877512257)) (.fork (leaf 1228113899115955198964373258352) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 127007486189767)) (leaf 136905775440087)) (.fork (leaf 4530727) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4587983) (leaf 130304812884013)) (leaf 31339772813337)) (.fork (leaf 4555201) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 56875785)) (leaf 136905372803301)) (.fork (leaf 4432411) (leaf 4227453))) (.fork (.fork (leaf 135805190037703) (leaf 1109271653573446052925511303232)) (.fork (leaf 141304358772929) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 70927023743041)) (leaf 4407759)) (.fork (leaf 57465681) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1049843277800703140339202981928)) (leaf 926053502972486242928262037558)) (.fork (leaf 4522431) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 22541666164743)) (leaf 4587989)) (.fork (leaf 48051224604) (leaf 133))) (.fork (.fork (.fork (leaf 4571543) (leaf 437468783299)) (leaf 106114751766697)) (.fork (leaf 4276533) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4588003)) (leaf 1247920940039705215139034103928)) (.fork (leaf 53330676293661) (leaf 55777923))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 643)) (leaf 18144022437905)) (.fork (leaf 132506789388457) (leaf 22541666230281)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53332287299657)) (leaf 51944013910)) (.fork (leaf 56187573) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 55220799) (leaf 4243805)) (leaf 141304224751809)) (.fork (leaf 132507057627309) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 466060649233)) (leaf 68725718556749)) (.fork (leaf 732911281978543932467369525284) (leaf 467805692693))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53332287234073)) (leaf 4391251)) (.fork (leaf 121509793800269) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4440571)) (leaf 136904835801289)) (.fork (leaf 117111747322053) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 54499815)) (leaf 132505178595473)) (.fork (leaf 52883652708) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 45099130993)) (leaf 123710025179351)) (.fork (leaf 132506789404841) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4309347)) (leaf 473980461859)) (.fork (leaf 123709085196433) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 30239724216359)) (leaf 4358463)) (.fork (leaf 25840603750407) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44964896879) (leaf 55827081)) (.fork (leaf 24740152582149) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 441898509007)) (leaf 645)) (.fork (leaf 130307497500845) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4538837) (leaf 4440501)) (leaf 4571547)) (.fork (leaf 130303739076653) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 14844950634499)) (leaf 4530727)) (.fork (leaf 58384725) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1129071441495734758279226654792)) (leaf 463241732871)) (.fork (leaf 136905372803273) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 52642485)) (leaf 134702322458677)) (.fork (leaf 444985893593) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4325757) (leaf 4588033)) (leaf 56138415)) (.fork (leaf 101716972740661) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 53332287348821)) (leaf 822024830477183337389646970892)) (.fork (leaf 53332690018391) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 55531042086981)) (leaf 4506063)) (.fork (leaf 54532587) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 1049828770395719859609753681960)) (leaf 464718308107)) (.fork (leaf 4473317) (leaf 4342113))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 69823216607263)) (leaf 4596271)) (.fork (leaf 931005867408065628105368862776) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 53328528744465)) (leaf 4276521)) (.fork (leaf 112713566101581) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 136904835899561)) (leaf 55433817)) (.fork (leaf 121509793341517) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1257824460501553204927940493436)) (leaf 1143928535060736335292688089166)) (.fork (leaf 40133852274697) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 836910939368709853920291733522)) (leaf 25839664226311)) (.fork (leaf 140204713140347) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 112706183602251)) (leaf 140204578889919)) (.fork (leaf 22541129293829) (leaf 58384657))) (.fork (.fork (leaf 48930482233353) (leaf 4538755)) (.fork (leaf 39033266823171) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 132506789388489)) (leaf 141304358985975)) (.fork (leaf 4325683) (leaf 4325717))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 97318389293101)) (leaf 861672762837928402911926845468)) (.fork (leaf 4358441) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 107212249784323)) (leaf 639)) (.fork (leaf 137997233119323) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4407775) (leaf 57432909)) (leaf 4227357)) (.fork (leaf 121506572230797) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 40266702889)) (leaf 70926889607285)) (.fork (leaf 4210971) (leaf 53746059))) (.fork (.fork (.fork (leaf 58384681) (leaf 69827109511223)) (leaf 53332287332425)) (.fork (leaf 53959077) (leaf 1168690358751333830316596068440)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 985462537371051437238592258062)) (leaf 4210999)) (.fork (leaf 1143928535577249675705230868558) (leaf 4522489))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 56924943)) (leaf 4243739)) (.fork (leaf 1104319288879598739917588643902) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 55531042054213)) (leaf 4497955)) (.fork (leaf 1252872095844639916863203786938) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 470893077275) (leaf 68726792429613)) (leaf 1054795642494563965795006758954)) (.fork (leaf 76425118900227) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 454113813233)) (leaf 46843117578)) (.fork (leaf 53332689936415) (leaf 57826173))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1262776220732490710621275799678)) (leaf 4407803)) (.fork (leaf 635) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4489633)) (leaf 45501833335)) (.fork (leaf 55528894341157) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4325659) (leaf 54843921)) (leaf 69827243728959)) (.fork (leaf 4424105) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 141303956119769)) (leaf 931005867666333555936184696888)) (.fork (leaf 128106594902153) (leaf 4456929))) (.fork (.fork (leaf 4424097) (leaf 136905641074869)) (.fork (leaf 434515632827) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4473305)) (leaf 123705863938193)) (.fork (leaf 7194383321030331514884) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 455724622579) (leaf 35736342732825)) (leaf 42336097181701)) (.fork (leaf 48929945346057) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4227369)) (leaf 53332555767885)) (.fork (leaf 140204578660475) (leaf 55990941))) (.fork (.fork (.fork (leaf 4538779) (leaf 4260113)) (leaf 792339655980340863884071403552)) (.fork (leaf 141302345244833) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 66526963769429)) (leaf 35736342749201)) (.fork (leaf 58203051) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 55450203) (leaf 120406926254107)) (leaf 4391287)) (.fork (leaf 88521223397517) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 136904835915945)) (leaf 123709622509769)) (.fork (leaf 127007083520135) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 841863304062557166928214392852)) (leaf 4325657)) (.fork (leaf 138004481663099) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 139105067032699)) (leaf 54876693)) (.fork (leaf 866625127531762202371785605150) (leaf 4522493))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 58039191)) (leaf 103915996749877)) (.fork (leaf 140204578824383) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 141304224686305)) (leaf 130304007577645)) (.fork (leaf 141304358969569) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 49796268086) (leaf 53975463)) (leaf 435857973953)) (.fork (leaf 123709622493385) (leaf 13745036271621))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 127008828350631)) (leaf 58006419)) (.fork (leaf 4440475) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1158785629363652716749034913876)) (leaf 53582199)) (.fork (leaf 4473315) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 46734412161093)) (leaf 101717107974313)) (.fork (leaf 4456905) (leaf 4440549))) (.fork (.fork (leaf 31339772813353) (leaf 48185458718)) (.fork (leaf 68726792233005) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 140204578824415)) (leaf 54303183)) (.fork (leaf 4424177) (leaf 4309291))) (.fork (.fork (.fork (leaf 673) (leaf 1247920940039705221737177874552)) (leaf 53942691)) (.fork (leaf 29138736029701) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4489713)) (leaf 4440573)) (.fork (leaf 141300197695649) (leaf 56498907))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 633)) (leaf 40133315338247)) (.fork (leaf 593) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 50064736314)) (leaf 48934106603603)) (.fork (leaf 53205321) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 4563499) (leaf 4555261)) (leaf 123709890928845)) (.fork (leaf 16079734143533146123) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 16084304263614980227)) (leaf 4358525)) (.fork (leaf 57729796874249) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4538769) (leaf 103916265447477)) (leaf 57269049)) (.fork (leaf 1129071441495703231432567619656) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 88521223397525)) (leaf 4407731)) (.fork (leaf 54663675) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 12644987756547)) (leaf 95111044505643)) (.fork (leaf 437334549187) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 72019286745091)) (leaf 4325661)) (.fork (leaf 70926889607261) (leaf 44025258081))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4407695)) (leaf 54680061)) (.fork (leaf 4424149) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 56154801)) (leaf 57088803)) (.fork (leaf 4276505) (leaf 4374825))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4571583)) (leaf 4456865)) (.fork (leaf 48856629288) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 85221748859011)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4473319) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 136904835915977)) (.fork (leaf 55401045) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 95118293082253)) (leaf 457066963705)) (.fork (leaf 1129066605497276867736515969096) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4424189) (leaf 23641312026627)) (leaf 52231030431771)) (.fork (leaf 58384693) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 87421577420827)) (leaf 114912455172233)) (.fork (leaf 1049843277800734667185862017064) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 51129505521691)) (leaf 87421577486363)) (.fork (leaf 85214231748619) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 109411541508227)) (leaf 55253571)) (.fork (leaf 70927023349823) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 53332555702301)) (leaf 132506789159081)) (.fork (leaf 583) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 58219437)) (leaf 53330676293649)) (.fork (leaf 4235779) (leaf 437737251523))) (.fork (.fork (.fork (leaf 4407791) (leaf 49259331630)) (leaf 54335955)) (.fork (leaf 4424161) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4473337)) (leaf 1015176725534081272640691126410)) (.fork (leaf 51407077454) (leaf 460288582399))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 46173003905)) (leaf 95115071070253)) (.fork (leaf 132505178595533) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53221707)) (leaf 448073278175)) (.fork (leaf 53330676293663) (leaf 4587993))) (.fork (.fork (.fork (leaf 4571561) (leaf 4260201)) (leaf 4506085)) (.fork (leaf 437603017411) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4489645)) (leaf 443509318355)) (.fork (leaf 57662313) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 56367819) (leaf 137997098901595)) (leaf 455590388467)) (.fork (leaf 4555177) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4407755)) (leaf 66526426882133)) (.fork (leaf 57613155) (leaf 4260217))) (.fork (.fork (leaf 4440533) (leaf 38655893521)) (.fork (leaf 122606352326811) (leaf 985452865374135659451705769998))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 16084238292916330507)) (leaf 58186665)) (.fork (leaf 1267728283084220674326203465856) (leaf 4571563))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4342101)) (leaf 1030033819615609697566438064160)) (.fork (leaf 448207512287) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4374835)) (leaf 43432789811215)) (.fork (leaf 4292907) (leaf 54483429))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1228113899115955198962762645616)) (leaf 136903762026697)) (.fork (leaf 4342047) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 134702859460661)) (leaf 4489643)) (.fork (leaf 123709622509781) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4440525)) (leaf 4424093)) (.fork (leaf 112711552868493) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 2163392811492445440261135065858036871672676356)) (leaf 629)) (.fork (leaf 443643552467) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4325685) (leaf 112705378295877)) (leaf 4260225)) (.fork (leaf 4309265) (leaf 4456895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 881482221023039860632889884708)) (leaf 1168690358493065901385463300184)) (.fork (leaf 130303739125805) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 86322064891931)) (leaf 250)) (.fork (leaf 141303956250817) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4555237)) (leaf 4407743)) (.fork (leaf 1079557465668652625655670014100) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 450892194535) (leaf 53332287348761)) (leaf 72018749874179)) (.fork (leaf 4391263) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 140204444672215)) (leaf 4260193)) (.fork (leaf 53795217) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 125909316690019)) (leaf 4473301)) (.fork (leaf 4497955) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 577)) (leaf 114912858317001)) (.fork (leaf 122609976598687) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 44535523156041) (leaf 440690401997)) (.fork (leaf 139103053652125) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 762606125262424593148619816980)) (leaf 4506061)) (.fork (leaf 876496006111077417330701516834) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 53025075)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70927023825015) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 447939044063)) (leaf 106114751766673)) (.fork (leaf 4276565) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4440523) (leaf 56515293)) (leaf 46440415236)) (.fork (leaf 35738356211759) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 57072417)) (leaf 52822711)) (.fork (leaf 44535388905489) (leaf 56711925))) (.fork (.fork (.fork (leaf 4588005) (leaf 140203907735783)) (leaf 69823350956087)) (.fork (leaf 1223161534422098876556561989742) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 15971647750865510403)) (leaf 141304224555201)) (.fork (leaf 693292364427837485998026178580) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4456959) (leaf 140204577906811)) (leaf 141304358985919)) (.fork (leaf 72019286728707) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 841863304062557166928214507588)) (leaf 129208120270947)) (.fork (leaf 4571573) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4243787) (leaf 123710025113807)) (leaf 452368769771)) (.fork (leaf 53332287348809) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 469148033815)) (leaf 58384685)) (.fork (leaf 66526426865689) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4571585) (leaf 33538661785629)) (leaf 110510650499207)) (.fork (leaf 57449295) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 53286355050)) (leaf 4538785)) (.fork (leaf 34636696870935) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 141304224768237)) (leaf 123710025162911)) (.fork (leaf 55530505150469) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1109271653573455062323789299776)) (leaf 55958169)) (.fork (leaf 4374813) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 55614063) (leaf 57731139264581)) (.fork (leaf 35737416605737) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 85214097530899)) (leaf 53331750395977)) (.fork (leaf 22541129293831) (leaf 58384727))) (.fork (.fork (.fork (leaf 54139323) (leaf 58384737)) (leaf 53332689952847)) (.fork (leaf 4325697) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 97318390276241)) (leaf 69827243532351)) (.fork (leaf 127008828317795) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 112713163448397)) (leaf 67626341195803)) (.fork (leaf 138003407855771) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 85222151577731)) (leaf 58384717)) (.fork (leaf 469013799703) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 54696447) (leaf 66524279119897)) (leaf 112707257376845)) (.fork (leaf 136901614297269) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 461630923525)) (leaf 131407277777123)) (.fork (leaf 45636067449) (leaf 4424081))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 138003542139035)) (leaf 35737416605713)) (.fork (leaf 86322065793051) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(endC h 47 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 47830836387863)) (leaf 569)) (.fork (leaf 4276601) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 53598585) (leaf 141304358904033)) (leaf 4456953)) (.fork (leaf 68727597867061) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4292989)) (leaf 120407194820635)) (.fork (leaf 50601672770) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 931005867666333557036501762104)) (leaf 4301323)) (.fork (leaf 131407143526567) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 35738356146207)) (leaf 70926620958785)) (.fork (leaf 457201197817) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 47380054034)) (leaf 74225826193411)) (.fork (leaf 55073325) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 139104664461493)) (leaf 1188499817268446144018875940960)) (.fork (leaf 641) (leaf 463107498759))) (.fork (.fork (leaf 35738356211743) (leaf 43488321625)) (.fork (leaf 615) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1030033819615609698665949691936)) (leaf 53778831)) (.fork (leaf 120407060602907) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 5021876)) (leaf 56892171)) (.fork (leaf 4588027) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 46574649350)) (leaf 123705863954577)) (.fork (leaf 44) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 132507057823917)) (leaf 14844816416771)) (.fork (leaf 871577492225609516479488393248) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 35736342749209)) (leaf 53332690001951)) (.fork (leaf 4489679) (leaf 4440451))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4465183)) (leaf 871577492225609516479488393296)) (.fork (leaf 4522457) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 140204578889967)) (leaf 122608365592731)) (.fork (leaf 4489725) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 57056031) (leaf 4407779)) (leaf 476799378221)) (.fork (leaf 114912858284177) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 26)) (leaf 46732801122309)) (.fork (leaf 453979579121) (leaf 681))) (.fork (.fork (.fork (leaf 4292893) (leaf 113810124972175)) (leaf 4555235)) (.fork (leaf 58399683) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 130306155323469)) (leaf 114912724066449)) (.fork (leaf 4571549) (leaf 4587979))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 871577492225609516479219892256)) (leaf 24740957888517)) (.fork (leaf 68727329169461) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4522453)) (leaf 53331750412361)) (.fork (leaf 575) (leaf 4243789))) (.fork (.fork (.fork (leaf 54352341) (leaf 58384705)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4243835) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4522395)) (leaf 85214231765019)) (.fork (leaf 132503030833297) (leaf 4243757))) (.fork (.fork (leaf 53017886822) (leaf 52228882915351)) (.fork (leaf 66526426767385) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 55974555)) (leaf 54494462076)) (.fork (leaf 107211712913411) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4522401) (leaf 68727732084829)) (leaf 99513654485013)) (.fork (leaf 123709085556881) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4243741)) (leaf 35737953542169)) (.fork (leaf 4243795) (leaf 4522487))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 141303419248833)) (leaf 1129071441495734758279361364040)) (.fork (leaf 48934106505241) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4374837)) (leaf 124808194449539)) (.fork (leaf 4473321) (leaf 4424141))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 57629541)) (leaf 70926889394241)) (.fork (leaf 4211023) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 445120127705)) (leaf 110512261111943)) (.fork (leaf 136905775308983) (leaf 4456873))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 47832447000599)) (leaf 56351433)) (.fork (leaf 80814775779332) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 990405230067978467210733617168)) (leaf 52229017165851)) (.fork (leaf 4292909) (leaf 4456919))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 106115557138605)) (leaf 841863303177095435342177665044)) (.fork (leaf 138004481728715) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 42334217674757)) (leaf 4260161)) (.fork (leaf 139103322218653) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 58384741) (leaf 70926889590881)) (leaf 4309293)) (.fork (leaf 35737953558581) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 57990033)) (leaf 69823350956063)) (.fork (leaf 4587981) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 737863646672391243276268879882)) (leaf 135805190037671)) (.fork (leaf 58384761) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4563499)) (leaf 127005875314855)) (.fork (leaf 123709890896077) (leaf 4505999))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 40134926016521)) (.fork (leaf 35736342732817) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 78624276406403)) (leaf 57645927)) (.fork (leaf 792339658304644129070137147440) (leaf 53002939))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 112707257475149)) (leaf 990414901474535384244131266576)) (.fork (leaf 4424133) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 123709085556937)) (leaf 136904298930377)) (.fork (leaf 95115071037453) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 1105924)) (leaf 4522465)) (.fork (leaf 473846227747) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1163730740281207899548793618518)) (leaf 121509793849421)) (.fork (leaf 141304358985951) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 464584073995)) (leaf 53331750412365)) (.fork (leaf 56908557) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 457335431929)) (leaf 138004616012003)) (.fork (leaf 66527500738601) (leaf 4276531))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4555257)) (leaf 891386950410734484999266435112)) (.fork (leaf 4227373) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4358523)) (leaf 4210987)) (.fork (leaf 623) (leaf 4235779))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4268551)) (leaf 599)) (.fork (leaf 70927023611969) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 62126769446957)) (leaf 4522491)) (.fork (leaf 35737416622125) (leaf 4456897))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 1030033818471898054197563752480)) (leaf 35736342700049)) (.fork (leaf 80823433846787) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 55630449)) (leaf 4555181)) (.fork (leaf 464852542219) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 70927023824991)) (leaf 4456945)) (.fork (leaf 4506001) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 990414902064898750246649167888)) (leaf 653)) (.fork (leaf 120406926319643) (leaf 55417431))) (.fork (.fork (leaf 140202833862871) (leaf 990414902064898750246649135120)) (.fork (leaf 139100905971885) (leaf 7147429601283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15942318273025a2f1a5e4c2d1073e0b825e3c4d903ed2f0642d8b3117812f16134873316362c7c42f4bc390b62f0645d81f6977b2e144d48a89150e09740be869117152efe5d48a2d145628945df8a2b144a2ecc1428ad315ae2ef42fe4bbf92ce2b5456d82850bfa1aa40594bbd972a1aa41218bbb92922ee62be8984976f2e0c42a899f145e28b403083cf112e12b44b3877d07662ed645983ec93ff27fc1124bb397520d3405987370d5215f42fe898515ba090c5ca4bb18b86160420f839f05c12ebe47585f305112e5648d8b9513c6279444b84ad00fe116a5cacb8310aa03c43be807f112e27a42564bad974a2ea45d68503129215f440a80b3171e2614121807f172a12b450f8ad705092e563268503129215f4059881517292eb65d48ba5102a140c0598a2314522eae1428ad30bf92e963268ba984021f84121891b174e2ea44f289e917492ea65d482b10e121f84191824312ce01fc55484ac975303c422d88551706278c44b8aa3154a12b44b3861f06461c225d3c9e713d62e964cf8b83112e2e8e3be885497430b441cf841e973f105c1a681070e4226942d180cf120203944214b9d882e2b7c56c8b9c972f216c2e188bb0f0a2e5a5cec9bd006617ac5cdc5fd143e0a125ccc3ed09592e5e1d28b2903ed2e562fe8b8f15ba2614256824300fd2e4648b8b90972718645c8c71f08012e3e5c78a1f144e0a1456a8966971f17f45698adb050a28844b34b8d881e2a143964b8b881e2d6c3964b89927a2e1e4698b8593520cda5c1c6850b352e0634b852a96ff0cf42954b7d900614aa5bdc4f50a552de60bf852a96ef235c2954b758bb614aa5b9c25f0a552dc6394852a96df10342954b6d83e214aa5b5c03b0a552da64bd852a96cf08b42954b658a560f740d84b638a560a740d84b618a561d940d84b5f8a5620f40d84b5d8a5614c40d84b5b8a560dd40d84b598b2218225abc2150c112d561e2860896a7016c3044b51932e18225a7c75f0d0214aa5a6c75f065e14aa5a5c75f0fda14aa5a4c75f09be14aa5a3c87d0ebd2d162b7875e968707e43af4b41874e1d7a59fc0450ebd2cf64c0875e967719ac3af4b39898e1d7a59bc7710ebd2cd6362875e96671d7c0d3844896631d7c1438448965f1d7c21d8448965b1d7c4b5844896571d7c184844896531d7c3e78448964f14ac0e680d8964b14ac1c380d8964714ac00e80d8964314ac4e380d8963f1d7c3b68370963b1d7c227837096371d7c070837096331d7c4208370962f24bc3044b1585ee1822589c7bf0c112c4624d8608961f04c43044b0d910e1822585c5850c112c261d08608960f182401c8296960b18244bc82969607182418a82969603182425e829695ff18240a7829695fb1824115829695f7135c06c4af99172036257bc70f01b12bd61f980d895e7021406c4af192420362577c62301b12bb61c680d895d71ae406c4ae986ba0362573c82301b12b9621980d895c703644ae883695c3036417f883695bf0364253883695bb0364449883695b703642c9883695b3036410b883695af03641e3883695ab036402e883695a703644cc883695a303643b98370959f03642288370959b0364071837095970364423837095931a9c3044ac786961822562c8130c112b0e1b8850101b12b061b8818f01b12afe1b888e301b12af61b885e901b12aee07783709573214c1b84ab7839e0dc255ac38906e12ace4e4837095631ad41b84aaf903e0dc2556c371111a0002555c371041e0002554c371077e0002553c37100ae0002552c3710cfe0002551c371065a0002550c48703612a7e2b681b0953b00fc0d84a9b92fe06c254cc31b03612a5e48781b0952b0a8c0d84a938ed606c2548c44d03612a3e0d889db0a552a360d886cb0a552a2e1b481b0951306c4146852a950f06c44b9852a950b06c43eb852a95070ff414b4a8181260a5a53fc92d052d29f63c7829694f717ec2244a79889216643af4a778436112253ac1b1026620da539c1b1111220da538c1b10b0e20da537c1b1041220da536c9bb052d29ae45f829694d3171c14b4a678e2a0a5a532c3fb052d298e316829694c30afc14b4a5f8f160a5a52ec29700e6182252dc297121a182252cc60f052d295e14b829f0c11295614b87670c11294e14b85330c11294614b81b70c11293e14b80090c11293614b85230c11292e14b80d10c11292620c8296948f144c41b4a4591e220da521c5f7106d290613d8836947f10bc41b4a3d818620da51dc3c1106d28e64c98836946f20dc38d80d8946b20dc04880d8946720dc49580d8946318c441b4a2f906e1e3406c4a2d906e03f406c4a2b906e154406c4a29906e0e4c06c4a27906e009406c4a25906e26c406c4a23906e0d0406c4a21906e201c06c4a1f906e13dc06c4a1d906e12a40004a1b906e04f40004a19906e22540004a17906e165c0004a1582be0a5a509c8af052d28462db8296941f08e414b4a0d8e020a5a505c3e5052d2826000807b106d281e0008913106d28160008615106d280e00082a9106d28061fa800093ff022400049fd924600024fdc627000127e6349800093ef0ce400049f58ffe00024f9c00110e20dc24f8c0010ace0dc24f7c1ef000127b600087d906e127ae00088a306e127a600085ab06e1279e00083db06e12796000806f06e1278e000890906e1) (ReplayFast.packedGroup 6 0x2e9612a8ba49a3f347c13f4b8997121892649cc9309b1358e32c836b04412e2e2788b8a9a9f353c4374cff929e27041704cc583f616d422983670eae1f441ea84e9198a33fc16586ff0afa15cc1538cbb192a2eca6b0c2a71abf15cc37f4d5d86d615aa6adc4950005342634e849f1a11356663a86a11536078a6abc39f1a5d35565af8b65081e0b8443d85d70db611f44e0894e9a330f2468c4d53901e104a695cd2b0df9354627087949a9f1cb43fe87269a9b03146a5c14306e52b466348ad0998b33145d24d4986d619626a3c47d1717102c2eb87fd171535164c6824703ed350e13c863c9a83318c3724d3f86d624a2645cc8b05c134f616586a89a77056403b84e104ce11a434e4cf999f20b8269cc4e108d134de3d286ec9a6b1a746844d3384f22562698c6db0e2134be20f85809987330c4804d2d987621d2695c7a50afd34a61c882c09a4f0b2c0a38d2580ce174a691c1471a43019c4674b9398b22e4a5c8c95f13352e4e1f48707172604d45c84d1f939a347615c8b8982d2324e6498b8904e53416054880f1a0a218a68dcc770bbd34662e7811d08d2345e34e87309a2b105c1a682cb19fb33f42e94d138d3a34461e48d0f8b9e11a2686ccdb0cb1342e34e83951a112f0e5e18825008534261338076970f0e7c5c380a49a0f23bc3dc4d058b9e231c23481590d3a340c13382a500ed340e4be8c290ccd34063ab87d099ff25242818473119e33f60338843028e1dd4290843c99f710f40a3806699f32d7c5b2840f174321ec5c28ba10b013316662825499ef30ec58b820a95a32b4458f8b25037133d607b88f899e72404678c721019e168c4d24cef8f0a145a649c205025a324c20f4ced81ee0e92675c60119d325b41118ce78d16100c5d24ce5933e225a671cc8508e61c844d285a3019e240407286ff03f615cc2da84530eea0d9c2908757087a1f440a383d500ce05dc2e98939059600cc35484171292049c2be8b8f11662e9c4b38985048632ec1534ce190c6203a66fc511036533763d282fc99b70dac4414cd9892a04a265ecac71979335e60a81ac99ab210c0de87751061333e66789e3112e116c5d684730e4226942d180cf120203944214cd3951a0f82668c52915620a4a667cb8310aa03c45d684730e4226942d180cf120203944214ccd992a259a665c7211086269407285a31202033a664caa30959331e2be8737050933164d285a3019e2404661c0e51085327664e89e099730dcc65c81a8998332d44414cbf91de1cea5ccc379028622625d3c9ed17322e9a5c7c34d0ce20ecc2be89490e6e1aa45c74cbd8cca06a265dcaa715562e5265cc8ef038532de5638b5908b20c3c3db4cb586d62782659c7a5129532c609484950b3d32be1c88404995b23bc1bc4cab92961e944ec4ca98a2214e2653c6650f6d329617e8ca38f4a07ca650c6ed1132255c477885906f2075460e85f8993f196464ec36b0029326e1bf849500192ece5568aab12ce27b45138ba7095a2ecc1f68b8f11661aa464c86709777287c51085fd12ce1aa45dd4c99929215f264bcba90a0611cc0d14c95930a090a5d2c1a310d206445d24c9390f62d745b08c93190e1cb45428c9099270974168839f05c1324620782e1170a323e168839e991b321c3964c8b84ba0b441cf841f077616044a7887b13822d74644c47d0bae103a643c9a90d212e165c2817c970f2e1c0504c85902a2e925d4c0b31751320e34288ca990302744994c7f8c6e0b1a63ec79908d931ee081886498f315640f24c77873200ba63ac9b90d4531ce1a4881098e313fc0c54c6f91c2179a636c2690e6531ae20a80b098d325143244c6785ce1ec2632c48d0241318e1d6804898c3260c3364c5f8996058262ec8b10b71316e11f870498b30f9c03e4c5781d6213262ac53f0391314e1c1801898a30d4c40c4c4f91d617ca626c2770e91312e21380be989314245c84c47832a2e42622c8e71721310e2f68b90988309c45c84c3f8e822e4261ec6850df530ee5c883ff0c1130e65c880990c112c5e58b8b90986f07845c84c3580562e42619c69f172130c61a38b90985f13f45c84c2d830e2e42615c2ab172130a65c887771725309e5c88455172530965c880e71725308e5c8884b172530865c8853d1725307e5c881c7172530765c883811725306e5c88017172530665c889c31725305e5c887250c1130565c884090c11304e4888b9098231a142508370981f1b5c5c94c0d876e2e4a605c04f172530264c48b92980f19d45c94c05864e2e4a601cb9300620a5a536ca6d172530065c986a5052d2ffe4a38b9297fb192c5c94bfb85d22e4a5fcc7b317252fde2478b9297eb048c5c94bf38af22e4a5f8c1fd17252fbe1d78b9297db2e443588b9297d72e441aa8b9297d3206c5c94be79726143c5c84be597261d2c5c84be3972210a45c94be1972626445c84bdf972609b414b4bdd97261ce414b4a4994922e4a5edcb9305022e425ecc43717252f5e0658b9297ab25845c94bd38cba2e4a5e8c30317252f3e3e48b92979b251432480d4973f2e7c0934bcb8f5a0a9a5dac3e1081d2e265c4856505c12ece1a68aad15562a9c5d9873712ce15f44f68ba70ce22ed42564bc7974a2ea42818815129202cc2be8985171d2f26599887b0cb6145c5e08581083e2f245c48b31177a0c8421a82e106be)) (q (ReplayFast.packedGroup 6 0x321c3fe85d70da2103c6018cd317da30340ac8c13098138266408bb90dfe011c32284fb0aaa025c3418ad917620c841808b3310f62e141688d57104a010c28b895f13361c74431880f0152104c12888f91b1218e423e8b670b5a0be41d187c515a62ab45558e0919022ee437f80470c8a13ec2aa80970d062b645d8832106022ccc43d8b8505a2355c41280430a2e257c4cd871d10c6203c20980a904a223e46c4863908fa102c5b385ad05f21f145698c71123205645da8d8908fa2ab45558a85081e210c2eb84f1120e068c67185fd0c2e31c464085c11c0631bc0798396976b1cb464387fd0bae1b442078c03181a2a0c5da4e099c0a38245dc86ff008e191427d8555012e1a0c56c8bb106420c0447c8b3310f62e141688d8908fa321c2eb840f0346355c28b895f13361c74431880f015207ec2da88430eea148421e814700ce174c1658cbb04862ecc4c2857d1a2a2aac55681271bc2300c20587fd0da225dc64088ad104a18e45b385ad05f2193c5198b1d16322b245aa87b7150619947008bb50cbe1dbc5f28bbf14d2018a704c72d150a103c42185d709e2241c0d18ce30bfa185c0798c81163e2c64016839718ce31bc7018d0302b1381e3bf88d1005938165dc86ff008e191427d8555012e1a0c56c8bb106420c04599887b170a0b446ab88250086145c4af899b0e3a218c40780a903f616d412888f91b1211f45b385ad05f20e8c2a58c3915a628cc65d8b1f16322ab455586550fc6127420781590bae340c60984f1190e31bc483872d1086068c68a8ce3024e17f46f08617136e314c3bf81d5158a197a701cc8116362c64701854d10ba01dc05280950b1d380e079839697632b4c543840f17721bfc023864509f6155404b86831512210c3968bb1190e23e42eb847d1b112ec656c8ad715aa1f1c180899b06421c7451581a310c617f440780a919c536b62318dad176221ea6e2cc57182a313c6e2882e9c033204601832b131e02940218c050caa334a6ffc61306cd32165448a871bb92e6e640871897532ea41424d2b98020414530821e9b9f052c6e78d2b0651325e0d18adf15b211cc64b8c85173533a60728ce89bfb2b1c5aa8b150cca06a41948dfb9a0e070a6fcca33042137de5908b270f6d37d639089a50b46033c48080e50b6a22b43ba876f0a422fd46914df3930a16f2559c2fd156537c649f86f714b137be03083cf133e320a6f6c5a7096937ae3e3899a9bd31c744314de7949208926eacc0117ea018c22e83ef17552e1e5c382e0977f15145d54ce181521c7467049f18cb60f242e784690d3a1cc45b189f1054e04740d185b5199e1bfc2b980a9101e218c38e899b12be0c845df8dd5108537966328b1b163a0b32653cb55194d378e5118a291756041c39089a50b46033c48080e51085378602584d102c62e9c1d98966997f2c243db8cbf08fd2f062e1846306be032410c8173058a00a42f2887f0f5a1cc4153869d178211a428b85cf0cb60f226efc0f108b6215444b89e3170537766458ddb974232326ecc70d0795375e2b98236971726943904bbd88fa29bc5398a8715122ef45c58639052a029460481b49bab1dd41658dd38a4233ee67d85d2956731844ca8ab30b1d37464338dba97570d344a487370d522eaa6e7cc170c2201e26abc2e11aae2f026e6cb1718ba20a26e5cb1d16322d6430e87b6991f2ef464782e097732a9c66781a297772c5c62e812b11f52e3e5718ae115be2b641a68b8f177622cc1428ba70e6e2ee44b34dc980d62f943fb4b8d96c62d7c5c2c25d170a321c5c64cf381ca33ca6e3c49506fd371664e88349b87111460f89029b7731746008dba9b8327fc6dfc951043936f60468b55189e2aac5538361001a0be413c89a306fe04a447f898b189a1d4c4664dbb90ae2fdc2ce4db9982a20d464e8bae993f36a464f8bae93fb27f416d4db798d62c7c58c8d03134234de69b81f298ab31541ec4db5915a1dba6d9cd8f02b136c612e86389b5f060c3fd89049b5b118c6498b2f03ed36ae58b85f9027e20a26d4cb191636084a5ccc89f1731369e61d845916b221d26d2c1831b470be44eb8b349b432c5c1fc87ef0341367e0bb89389a270dac4194bcb8642347c10c8173058a00a42f2887f17961cc45e48d1297432d6c5b0840f17420b8266dccdb1065367621e84b29b3733640064d9988e632142fe4d97804e18444ca4b9998ba2c5c26d8459173135a66b48a85191536562d3829a9adb060c6b64cf996ca21ec2c08cf9083d348e21e8d2306c5364e1c880ac99f32d8c67c8a850e5a0b846438d91873e09741684d8f981a27726c5c4f11b15337666e894a9b1b11f42058d8b8bae1ff45c64d89966621ec5988d8903ad33b645d8cec9b130b844e081f7129e361e36d82469b0b1c7407f4b97972e145a6c1c2d300162a2a6c0c85b0a2d35fe58c8b1b0dc535a66b2841f077616044a7887b1ad20b826becc6b13b935ee28881ba9af313243b74d779782145a68ccd19054d35d663e87229ae7173c3ca82329a5f34bc43d4b9989ce2e642fc4d7190861dd42904d6f814a103c5c286389adb0b7402c4d6b8ad60dac05a4d6993822d846b3c47d0e5a1ff42054d6589e20974168839f05c1355664585c308c60d7c32d84350a2e0c8442d8d550e2133ae29d8cea99d306ac6744ce79136339a68ecd1d003d) (ReplayFast.packedGroup 6 0x2a3c4d64dd39802374a5d9cabf189a1fca700cb171c0133165918c730e6934ae62e8d2a97772c445dd4df994da37e25decc6b1779379e62b8de69aff31846bf4da998c236a26d5cc5d1b5533de6408cf69a0731ac6814dc398fe370a669cc0319a5372663f8dc8977f31ac41d8be70a5d36266c483ce95db31ec1944dc1997e309c6d34bfb94922fec6e04cbf98762ccc5558b1d16322d6465b830f158e11641378cbf0a6a292c305852c9a87056446388629b4f2a3458e8b19196e369c6a1841a99db12542ea4dd398ba018c129859c9a4f31dc3c94bab974e15f45d582cb03452e3e5988d74973b2c543328ac7175d357e67986ff108607ec2b985b51abe2e743ba8243024e14845c7843d1a4e068a5cec843173a1dd46e9879a9c07219c5308dba952f092415e8e089c0b131443186e70e392ed660883910f81378636389d907221e9441c856916122b04525852c999331940844ce5958214b26e7cb13101a31ec5ab8a79188a05ac6e74ddf8c3e0ac422d8ddf13d227946724ddf9992377a6cfc7570fa20f546cf4d5780520b145c6c1731b5b086468fcd1f01920d7c6d682d1171a118c6ab85c299d733ac4214ce386be10d2679c84319e6325a68ac683190f025c6d9c555179713ec3228ba2978305745e3cbc7178232145e54d57990a0c825e3ccf917812e8e0d18ba307c6071448080cf0b4626943908473178e090c6af884319d60ea41f14ba3808e1bfc1d48ba2999f333c37f8573155a0a9a5d6c1a3154a2eb2667c1a3154a333a5d1cbb9054d357e65d82a693e727cc6af8ba293e72aac1534c9583462a8c5d6cddf08e62eb25d1c1a31546333a5c1cba31705378e5c28de30af92e165c28c9513e627946c54b8593da36244b34d8b933e2e526c4cd891b16036446183709b17362c41b880b01b1362e00088db06e136266c48d8b000217841b84d8b906e0d0c06c4d8981b205c41b84bb198fe0a425d3ccbb04862ab45558671130a22cc5d389669c132ccc56c8b670b5a229417c89570f9638245d8874318ba0d8461c8ad3131e2c4c70088fb0c8e316c1e64bb19c122ee437f80470c8a13ec2aa80970d062b645d88321060223e46c4847d1b160dbc4bb82290dea2ccc43d8b8505a2355c28b895f13361c74431880f015207ec45685b5082603fc128805f0c722d9c2d682f907a60e8c5698aa71bbe2eb465d8aad15561dbc6d98bb903f622b43b785b51b1211f4599887b15a62a9c6ef8bad19762ab45558c870bae103c1708843073e1dd420f85210b0210f40d184731a2a338c39081270bfa26946f084b3176a32040118e04976b1dec6c4847d190e175c2078b31165a2c7c58c8a83176a2a5c21281591c06340c0528c6f077a2fe4276807703ee1eac6764db38e5a210c0d184731a2a338c09385fd1bc236cc2da88430eea148421e8721134a12cc5dc88ad0ede32040c08e049b672fdc2378c0110ae1baa6e8caa71bbe2eb423981a29c0b02943bd8e0317ee381420e865f14d237444e94e059c0a31bc3f484c510ae2f4c41382da9c0b31d434484e71276319c3ac82330cbe122c22e8a69141e23226c5cd8b0815382661c8b3315b22d9c2d682f906c221ec5dc86ff008e191427d8555012e1a0c5d88321060223e46c4847d170a18e41688d570a2e257c4cd871d10c6203c05481fb115a20940218e091c0a2bac6d98aed18e216d4128840b15a62a9c6ef8bad1976090c5568aab177e2ee405481fb115a16d45538ddf175a32ec1218aad155613c46438977120e1cb442187750a4210f40a381a300ce11cc68a8ce3198a174c09385fd059637845d989850afa37546fa4bbf8bae103c542872d10861ff43ba89770da2148421e81470346019c2398d1519c633142e981270bfa0b2c6f08a2714522ecc4c2857d1baa2efc7008c3306c622146df4bbf9086300c638876f05662efc5298cd3181a24640ac4bbf8b6a1dd439089a50a4210f425983d110ce274a6eaca5b161e2c5458983630cbe37543b74df58c2e37d47008c35014a03cc04583969beb185c5dc80a903f622b437f804708261dbc60082b308de0f441cb802d0dd629a463788c518ce37d432f80770cde327a700cc5d0bf136ce6d9854f135e38026d9c40f0bae321c39688d9067e38063b780a5162630d42fc4e059c0a38245dc86ff008e191427d8555012e1a0c56c8bb106420c04599887b170a0b446ab88250086145c4af899b0e3a218c40780a903f622b42da825111f2362431c847d16ce16b417c83a306c230e465d8aad155638045dc81fb115a16d46c4847d081630e45698cbb155a2aac64387fd0bae0a5420786550a9e26bc421876f014a2c4c61a8e030bf231ac05b81a31a2a338c09385fd1bc2289c514865f01f22f4c6d980110dba0872700c72d150a236419f840f014a1dbc2eb8c351c062c4c27885f9093a241c62980b7034634540938de10cbe234407c8d589c0b2ee437f80470c8a13ec2aa80970d062b645d8832106022ccc43d8b8505a2355c41280430a2e257c4cd871d10c6203c054825111f2362423e8b670b5a0be41d1864f1c0a38040fd85b51b1211f45698cbb155a2aac542840f1086175c27889070346345467181270bfa378430b8e070cbe2b146534e018e5a321c5da85d71506103a653cb1d1632329a701cb1f163205646098c4309812ed62058b1f1632))) (q (q (ReplayFast.packedGroup 6 0x33927c7ca330f4a21647284f8d97be06bc70b4f8b97c2083433d4f8994960a2c4b74f87951a044c6964f85951a0b5c6964f83951a028c6964f81951a18f46964f7f969e112c6724f7d94661e0c7284c51946611847284cb9961a315c61b8ac7182a313c33784b710c232e41494daf982a315c2678dae9b4331743dd8da0959b2b34628864293ff292462b89fe9a8329d46a04f7b94de31c42864f7998fa14127bbcc5b013d3dd66008c5d0dd53dce6008c5d00c53dc66008c5d07a13dbe6008c5d043d3db66008c5d0b393dae62e8b170a353da662e8b1711f53d9e62d83cc9ecb31e45a5835a957f313455f88cc9ec7305462b883499af315c66b4f61982a315c4824cd198ae30546684f5f98ae30541494f5d98ae30542944cbd962a313c65e4c63963a318c593875098d331a450e89749eb7018425688970ce23a025e6ca1d179930f662f8b1918792e0e4cf889712362e0a706ca79028622ac7064f5994f212542d98e0c9eaf29e41b582351c192e9653c87a50dfa3832690ca7902b638325e0c843037a2f0430986c899d3210c67481bc9bff210c5e08dfe9d07274c1b18e831a4136764e983631b3a2e92692c9d31d0634925c5c9d31b3a2e2a673c9d3019e339a680c3631a020f542744f5586c62e9406785a29a7b068c69e85fc9b3336640d14d9f9b3e068a7a9c1a305960d327a8c1a308e6140a675c2850bd6049a6c8cd9105c1338e170835105e52e261d283211712338a677ccef074933d667a83a4990f0c842628c8712be017a68ec3210086347421a4d858642118c6714b9197220c8268acd1506020c826a8c159046636b46a84db39b6609440ac4d3982b236b469c4b8d971a18cc1194bcb846636145e54d57854e01dc6ab88df0239375e153876f1bae33aa68bc2a71a2e04727a7c0330bf9353e6a7840e9b6336c40524d1f9a3e16542624d538dce13125d1c0771aa62e8a6c3c87b1b0e07da698cd3110f53d3643d8053010d3d2e45d81f69927324c0fb4f498086118c35d4d798086216c4124bc7978e35e253bc70d12ca29da52cc70d0b5e29627a3c70d06213d1638687d297d3169c1c28be89e87169c1134f418b4e098a5b3c1430fb62d9a59ac1430a6e2cd2584c14308fe2c2279fc14313bd3cf624a81c116693cee24a81111611304624a874f18213ce624a80f49e6f12540204f35892a1bba799c49508353cc61b582e302353cbe1b5837d16693cb61b580c118213cae1b5824e9e530dac40e4f2786d61da2792c0cd109e2fa2518c0cd0fd628c26fcc0cd05f637e2791c0cd12d13c860668662951724c441f8a8a9e3f24c42a08be899a724c42618cd29e3b24c43304f1b92620c32615c535047630aa78cc5350f462c22572c5350a2a2b9278bc5350332304278ac53512c53c4e29a87a09e2314d40c24f0f8a6a1682786c3910b5a2d9a785c3910eaa2b92784c39103a53c1e1c8818c9e0b0e4406e4f03872223ca780c39109553bfe1c884b89dfb0e444d14e118c7e0b647084e138c7e0d647094efb8c7e09345184ef98c7e00d277bc63f12813bd631f834e9de718fc3ad4ef18c7e1332777c5b106ee2a2a776c5b100362fa2775c5b10b9a28c2774c5b10462334a773c5b1111e37e2772c5b113893b8e2d887629dc316c41474edf8b6219da76ec5b1027537ce4b3865f0766058a6efc9670cbe37cc6ef4edb8f4a22945b34ed98f4a004c59a4ed78f4a24546154ed58f4a15a45844ed38f4a09f45724ed18f4a195c6084ecf8f4a066a766c7a50cd13b2e1308e109d931f7c6694ec7914e334a762c15519a53b0e37c8cd29d831b446694ebf81be2a2a75ec43914ed3aee0e58be89d730c4c5f44eb7845e296275ac3df14b13ace25d8a589d630e2c7094eaf826e37e2756c4a31bf13aae3e18df89d5316346fc4ea78b5237e2752c8c114613a8e0b68a309beb076c6fa4ea182a22d9a74fc31716cd3a7625f8b669d37029c08d4e99908a2cd274bc87316113a560ce8ae49d2723dc5724e918bea3042747c98d0e213a360eb88f89d17203c0544e8988a60d9a743c8490a413a1620b81269d071d5c1854ba5934a2e9273fc4d11cfd3a064598e7f87da2e0a6c7cc4f0f8a196417c842d0eaa005428f8497083a2b9264fcc61193d2e6663a8b9897f7315c5fd4e0798ea381a6dbcc751b6d365e6308d9698d731ac6c74c6d98da120273ecc6b000939ee637842a9cf331bc3a64e7798f6262a73acc7b0db139ce63d86789ce331ec1dc4e6f98ea0192736cc750661319663282cc9cd7319423a4e6998ca1e72733cc530d553996627851e9cc7313c47f4e61989e17fa72fcc4f105d3976633806c9cb7314c2854e5998a600da72bcc6d0041316662c85769cab31fc2764e5398d61302728cc3903a9393e63f875c9c9b31ac3ee4e4b98d6054a724cc6b0631391e63a86889c8b31d43f84e4398ea139a720cc75134138fe63680fa9c7b31841e14e3b98c2265271ccc61042538de63080589c6b31842c74e3398fe269a718cc7f0c0938be63f80d69c5b314c4df4e2b98a6205a714cc75136d389e63a81e29c4b31d42ab4e2398ea0e5a710cc6b0369387e63f83349c3b31fc3464e1b98ea1a8270ccc750059385e53c882a9c2b313c4644e13946a2082708ca8f0f4d383e632873e9c1b305c03c4e0b98c21b8a6dfcc7b00a1375662781a89beb) (ReplayFast.packedGroup 6 0x41b66a68f5ea0d740b48138fad20b541a6278854f067e351a833cb331a5e359437a8dd116062e2a832cb331a5e35944bb8c8514d237fc67d8d710b6a07ec7458de9172241747b98fdb17d62fe45fa8c911a022d64831cc91170e1c4c61f81df1f26149c7174ddda0ba35dc2378a471c3219546ee5061a0ba35dc48389771ee211bc5238e190caa377282ed05d1aed417e82d897714c22b644338d711ee216d40fd8e8b1bd22e446bb903b20bb153c19f8ddca0b72b645998d651a5e35c46bb90598b6a27ee5c88ce199c207ea7dcd02d204e2e9c5158fb915523eb47a786f51d0a412c53489fb14161b745db49fb9c2a1ef44fd8bb6a0a741548298d711d0a415e67d8f52a0ab2b4c5d38c991a7a35c467d505394d237446b890530dd23c747018b8aa0a728a45138aad154e283c70a87bd20a327ec7404b7396e607ec7458ad917920f245198c6f163e2c648228cfb201641343c38d431a0621dc799904f963a2c645aa87d50f6d41365fb8e8b1bd237fc5998d2f15b22f241e48d0f18de2c6c58f8b1d163234d444f904310ee341415d88011aa641245328d0116aa154c3db8cdd1c69412e5568cbb154e3eae6f989e713d627b47d550498b3e35944bb86ad1ba63dcc6408e6f03fe38246468b591b62411e61f8f80a08b2ab465d8aa71ea62eac7428a27145237cc3de86dd1d01410e44f903896e72ee4522c5b5148a36d2818cad917722e4481a8de91d1607ec2da8db5148a03e481750419ea635c467d4a4594662ab45998cbb1a5e35c46b28cfb0dea25dc7a98bab1d0a289c6f98a69141e36ec5228e14a06f2ba45738aeb0e8602dc81b8dd115b23214820903b172237a474581fb0b6a35c45198cfb17563d4c7428b331a5e359437a8cbb155a289c6f99031171541065998d2f15b22f246378b1f163224944d5808b170e41046818c4310ee2dcc6a98de91746052c81c5041966634bc07c8d650dea2b645e483c9146637445568cbb1a863a2c0fd85b51ae233ec7a98bab1d0a289c6f99031171540fe0a59038a06740cc681503d992633ba81dcb311fa940e66998c4b1b5140de56c8d77205e40dc816902719fe2b645e48c6f17722c7c58c8d0320723f1c74589ab011637a47df90331aa540e66378b19163e340c43b8ad9172237a44928ba31a663ccc58e8b19207222dc6258da8a073052c3db503781f240d65e483c9177236cc6a18fcf9f9e2e42819cc4316e540c65148a27155a2a9c5818a0b18571b747404b0394c6047c70a4b73874634a408a8f3f1aba121461c8aad186a2dcc167886b1c1217147c28b0318552dce61a902517622dcc2e28e08a05f40b45988f4b1af140b65dc8deb1a2a37a47e74f199e323e765258b4f0a6a182c6724be1963e2c646238e52985730ac5f08f9ca05728a4513885717ee2f4c4fe902981720872813ce8d16622ccc6c35025963e2c6c71f50238a861fd4737502195ba2b6c768501f965233ba80ecba10b85406e64285c2a0330c941f88e6ea02f267c0308d891e2d405632a854f1d81404e61b8f5ca0232b5c56a8c10a01f28945158d3d175140361cd8f6ea0172f1c6b8500996e22df4736500797022dd47364bad95be3c3264acdd1192a2eb476850059c5e336c57650039ea23664569891d175140065d18de90cb62e441e48d5f1a1e34d27ffcd3d17513ff65868241186e26d45d78c9d1ebd3fee2a1889f054a38e468187a915a134ee7a88d9915a62ea26d6cdad037e1b0c69d4ff999fe34c27fbcc0d1fa53fd622b8e229fe7350c5d14ff18c2e388a7f7cf97010637c2743cc991d0e33ec7f68ad31a793fb67a98cc69fd711741f78fe99e9e331a7f3cc3719a13f966cc8f51143e2ea27f1ce85137a3d3c50f8cea9fc3279c4f58fdf933e3d6a68acdeb1a2a37a47eece8b1abd3f6e4bb8a830caa134c7608be51ee53f662f88cd29faf303c7c64d8d89e236327eacc931e913f4e73e8c6b088631a27e8ccc319e13f3e7458fc69f9b25dc2788f23191236c40118c051d913a3e7d68a89150e3a3c6988ce316ba2d846a74fad9f5a33fa7e5ca6f14e2389c36a8e249f9328ac6cc8a2515a63d445d44fc783f635842da8fc599fa3ec27e1cba71db13eee7dd8c909f8328945d48fb914563d3c6638ba71a2e34f42da8cfc9f6f33ec68b8fb69f7f2a245438fbd9b6235bc7ddcb5b19192aa65e38d7119f628ac5128c991f5f3ebc69e4ddf9bbe2aa432f867102c52aa65528aa917293ee66ff8d9e9f6f16d46b84fb596562d5c6f04fb398663d8a7d8ca2b144a2eaa7d7cf5315a6331a641ca2f145a362410e8c829f5b2a2454384f11a8d315e62b8a2d145628947a98d3d15ba2b6c5698d8b198e333262bca2d144a32645d48ad715aa33346c54e7f80c212b444b89670cbe09ac3da86d31cfd328662e8b171941320e4cf8061190536e65868c571b713a0603084ad112e259c1d98e809f57018425688970cbe012c73f4fa9980231741cd859c9adb133c6308d6c9c2f2f7c386800f1c2d3e9e525870d0c0625ba7d2cbe10b4e1b7c33d4d2d951a050c4a18d2c9f472d3c24a876119c93e865f080cd111619ea7cfcbe11262162433d4e51946614d415b8e509f3b0e4421180ba9f372d3c1c8883919c93e665f0863f00aa19ea7cbca4b0c7e10fc4b74f9597be16c43608e169f272a343d284831a593e465a787a501b6)) (q (ReplayFast.packedGroup 6 0x125c65b8f331d2542a65998d2f1aca25dc67c8c6f174e2c7c58c8fed1f8a2f3c24b812b21522fdc6e98a511d4e31c43a38ac712a6199483c903b016a40d46ae8d02a1532f3c5dc8bc71b6a07ec7458de9210e410481d4f11966641cc6978cf9190a40dc8488d65174e3c4467d90a71fd92ec65e483c918de2ab45558d71201616d4095819703f63a547458f3f1bd22e4481d80f91356022c6a18d53170e310c4358c350c562ec2844cbc51aa53c465e483c91a1e31bc5568aab1ae2402c2da812b032e07ec7498e8b1a6637a45c8903b124a022c69a8f11170d42465998d2f1aca2e9c8488a61214e42947f65091966634bc6b28977212231c48448f7317ca2a0c76050918cca2ccc6978d91150a32346b2897719f22f241e48c6f155a2c7c5558b19212242a46b289770a9e2fdc7b950a9a076125c7e28f0b19f60e8c1e98bf71ae2340c7b985b5190207ec7378e8b03fe37a46a188011aa542465998d2f1aca25dc67c8c85174e2e446f48e8b03f616d46b88cfb1fda2fdc5e78f73152a285475350a78be24262852cdff1a4942265998d2f1aca33e4642854f1bfe367c4bb8ba7211233ec6b885b503f63a2c6f48b912076125c84c8cc71e9e380c6925089974e3fb45e78a151d4d41ce81b8c6f205a409c58f8b191aee196c67f83c91a1e41cc6bb865b0792343c81b9089164242948448b2117722bbc57a812b214e35dc32d83c91a1e40b48138cff18de2ee45c88fc7124a26ac0458d351aa63efc5e29031011d429e6f48e8b03f636d47458bb91f8e40b48138cff1aee31bc5fb89251356022c8008c87178a023c69990a71d1607ec2da902d204e33fc6e88977212242a4337908f0a9e0cfc7de50a996362c6425b8e38a14f13c48488db0a14b3f047e28b9119f637a474581fb0b6a35c2839d02f06ca065c24b8fc11f8a33ec84d900b1ae22fdc2da81fb1d1637a45c88b2316be2d8c6c68977213e323464490a31ee632040118e6f1b62167c3768d331946340c6a1878720020e5483950a3963e2c64529909d016a32cc6ae86ed1a0639bc6a18c81214310946068ec0a13f31bc58f8b19150a427405a8cb31aba1bb46818e6f1a861f9c15d8d6ea13b2b1c83c509b892e3f1467d865b0792343c7e08b21172237a474581fb0b6a35c284ccbcf142a3a9a84bca831d81425644289510439424e5f18ea6a1230e54839508f9ee629946b88d22a06334cc788c39520e542266bb865b18de2c7c58c908903f63a2c6f48f1115be2bbc57a80f9135640d48188d529e2342240fd8e8b1bd235dc81b865b0792343c7e08b9116c62c8c816902719fe31bc58f8b19154e3c4484481fb1d1640dc5428acc9e23323407c89ab0116350c6a98f111b612b366f48d770cb60f246878fc117222d7c591902d204e33fc6378b1f16322a9c07c89ab0116350c6a98d6f1e23340c24283a31e2234a48128bc5059e2b32846cb6316be422e8408d90a11335dc81b85b5210e37a47458d77206e31bc5568b1f15562c646af9089025603e481a8d0315ca1212844cd7721122bbc57a8b72a113357c63a9037155a2aac78581ed1ccd42068408c909f8b2e9c8428c98a10f421c56f8fc51721421e5d38c991ae233ec842cd3d143e3fb2841cd6f1b6242065428c8ca0ff287c7a74a4594be2fea820ca1512a63a9a6eeca6110ce3dc2838c54f067e41f66468c8896e72ee47e38d5f18de2c7c58c80f9135640d464390319a062f1469483a2a06f40b48138ad914662bac57490372062107483d8cfb20162dcc67d8dff15b22f241e48b33190a34bc6b885b503f63a2c6f48b91207641f45328d0120e202d46534b739aee40bc67f8b7317920f246878c6f16362c7c58c8e8b1bd22e4407c8925011640d469a8fbf1a0611041ca8ddd10ed2dce0fd85b51ae140c681b8ad31f7240dc5748aeb15b22ee48188b731aee2e446f48e8b03f616d46da9053209641047425031a06e2b645e483c915d62b4c6378bb9163e2c6471585631946340c8188d77207603e44928d0503f629126eecd331c6941c67458d0f18de2c7c58c8d491aba340c6a1854d10ba34d48388b86a0fb2b646428d710b6a07ec7458de9172240ec82e906b12ee2fdc7b9507b98de2ee46e88b331f622eac5138a2920f63ec45e483c91a1e31bc5dc8b3301f22494045907d20ea400469a8d7703f634bc6da8d6517ee41744bb89071bba3dd283eca29144e40b48138bb91ba22c7c58c907d1ba22ee45998d2f1aca25dc83f8b331a5e35940a68a29144e2f241e48d0f1ba22c6c58f8b191d1634d46f48d431722340c43b8d332102124c3378e3518ee2fec69190612015420625b8da8a0ff07ec2da8db51ae2380c5c5507d9aee2e4481a900119fe37a46818e8b10ee07ec69985b51b6a35c45fb906f20e631dc5fd85531a4541ee817903b1a5e2e446b28de9029a3a2c0fd85b51b6a35c483d9001096e41e405a8d4920e631dc2a98d2314ca2fea83dcc6f163e2c643c390351a0621dc7998ca6a0eb2ccc58e8b1920ea35dc6978b87072a41cc17e8cb3096e41da83acfb11772374458d8b1f16322e4481a8de91a063a2c43b81fb1a6616d46da8d7114ca348c25b9074a0f32c7458c907796aa1eda83ac66f1c7141ce58d8b191c7a124c71a507196362c6433788611c7941be0a68ded20d21f347b94ca5994a38e27f7c91f1fdd) (ReplayFast.packedGroup 6 0x35cc81c88770b3e340c6a182bb10022e1c54b8d529b5307ec6da8743209943065dc90c11aee2b645d38e8b1bd22e44554874311a240ba860c1fb1b6a1d0c468902ea17f42fc05a50499a9238d2819cad917920f2458f8b191bd2350c8198d52a09b2ccc6978c8518ce31bc58d8b1f1632096c468903b2166400481c88770d9a340c6d982bb10022e1c6438c3506560e5471a8dc31c5e0bf44358c3f1db542ee83189bd217633ac7428f531bfe41345308d24a09b2ccc56c90631d0a2b4c7a78a2b1ea633ec6b885b503f63a2c6f48b911aee34bc6c8906b12ee41cc826903b031202bc7b88f730a8e11bc5f28ec11bb542ee5d390bb1fda41248608d770cb60f2468790bb18ba41cc6338c6f1b5243046379073207e412a6d4cc4b0f2234d46d484311e263962824c1fb0b6a35c467d504d96662b648318e8515a63d3c5158f5319f635c42da81fb1d1637a45c88d771a5e2f245748aeb20e6319c6378bf7209a0e3c1fb8d5320f23ccc82450c383ba41f281fcaf115ea3a2c6bb865b0792343c6338b1b163a2c6412d810b207e34d2860cba721763fb467d904b20e6319c6378aad155633e46b88bc90b6a0f240fd8d0f218233e45d38fed19f635c42da81fb17920f248398c6f211143067498d3318961e446d48d34a1132bc457a8e8b1a1e319c58d8b1d1632096c0858d35207f35cc81bce6904ae42fe6a48c4b1c7142ee82590bb15b22f241e48d0f15d22bac8398c6718de312c3c88d351b520bf46599078a17707ec2da8d7119f62eac5138a29216d2a5e54b83b11cdd2dce5d58a29144e42da839d07316e642ec85f8dff2176288c50f8a21144a418c5b9902d204e33fc6378b1f1d0a3d4c7a78cfb15be3c446b88bc912ee16d41e481fb1a1e3a2c6f48b911aee40dc83190bb143e3a147a78adf144a3a2c6f48b91207e3a2c6f490632176287c7428f4f15be2f241e48af515de31bc58f8b190f0e0e3c6a18d53178a18bc6518a66a07f249481d50379a6a40dc6258bcf17ee4254680903f14a23a9c6388747208621dc6825037a06e41cc83190bb143e3a147a78adf144a2e445e48af515de2dcc62e8c6f2076396c43689ab1a7e422285fd04b14d2283482886e9133a42f678e8a25179e2fdc7738f731ba62a54545503f966634bc6c88f731ba640fa533c5431a0542ee81b8ba71fda33ec85d903720e6418c4de8ceb20963a2c6f48dff14ce37fc81b8b7320e6418c5d38fed137a33ac8258c6f216235da533ca6715be42e45c850bb83f616d46b850b9945e28b485bc7bd0dba0872533d063205a409c67f8ba71fda33ec78886f5198e299c7a750b59452289c5568aa7040e0bd474050b3990a33e45c84a3794d24182858ccf917920f246878b331a5e36446258a69205a409c67f8cfb1e2225dc5fb82750e8a374c7b98d351a0240fe6468ba100462c3c2a98b87186e372a831cdff1b3d2dce5b98cfb207e418a533cd25141e2c0a855c5830ca60872831c1fb0b6a35c281fd03718de2c7c58c8e8b1bd240fc816902720e633fc5b98cfb1e221bd46378aad154e35dc67c8bc91bfe402c1e48d0f20c6412c62590ab1442288c8288a5b14ce340461987bd1d02160c8588d34a157312c839904b206e35dc6ff8d9f19f22f241e48d0f1d1631bc5d38cc7215a40ec4928d35215642ba81fc65b210e40fc1e48bc7146e32146878fc115de2bd43dd902f01f224944d590351a6a354c5e2808f0c5e40e465185c11a0540fe7458de9206e41cc5b98c6f210e2e445e38adf16422c8c67c8dff1b3e26f481f8dff1b3e40b4813907319fe33ec78886f5143e3d3c742904b20a2298c692503f99d640fc825839d04ea1f548008e6f2086167a81fd03f205d42c62a98dcaa15f33e458d8aad15562c647498d33029638e2856caad154e1eec7a78a27145230ae3de8c2aa1572f241e48de918de2c7c58c8aef15ea03e44d58d431aa62f14047862f2072328c2e08d02a0c740dc6ff8d9f137a3a146758a1f1e9e1eec81d8bcf2081372e58d8b1920da38f281fd073206e31bc4928e2d200240fc0874f11a05a409c5998d651f5a34bc6b88d770b6a07ec7458de917222d7c5b18d8c96e740b4813903720e633fc6378bb9174e2ccc7d88f531fda3f147428adf15e62bbc57a904b141a2dcc81b8fc5174e3fb47d88c6f21522f3c8204b7389e235946978d77172237a474581fb1b6a1eec8178bcf1356022c5b98c871b6231c45e28c351dce1c5c4ce8d7b20a2296c1958f6aa1532b7c5e483c917722ccc58f8b19215235dc81d8d2f0f762d546da81fb2132429c7458c710e8e32446a18c47117a3c42854cadf17722ccc58f8b19172237a474581fb1b6a1eec8179099214e34bc638874719222d5481a8c4702d63c466818d5d1f0941465068a2314422ab45538e150f7a4142839d073166634bc67c8bc90792321481b8d911e222e846488c8d215233ec6b885b503f63a2c6f48b911b9641cc81b8f11211d372e8058197207603e46a18d29958e3a2c6f48bc90792343c6378aad163e2aac58c861d1a0621dc24283a31e662b946948dcb15de2bd425b8bc51a6a0cec6a9508f990a33e45998d2f192236445d08c8d215233ec6b885b503f63a2c6f48b911bfe35944bb8bc9079231bc5fb8dd314ca34045ac908f207603e40458d43170e187461b9062a11f2ab45558b1d1632)))) (q (q (q (ReplayFast.packedGroup 6 0x431c816902719fe2ec48188a33143e2884512907318ce31bc8318bb9155a2c7c58c8cbb1b523f147a78cfb1d0a3c446f98a0d21363a2c8628de9178e421a84dcd5f17222f3c7538c710f22400481c88771a061d1c6d94da995be1eec670cb9119c236d2844ce8b03f5431e8188a3320e6319c6378d7719f22f241e48d0f218e35dc67c8bb1206228cc50f907320c6422467d8d71201616d43dd81fb1e9e36a47445089976240c45198a2117722ab465d8f531f8a3a143dd8df31b6a42240fd50c7a07623148638cfb1ae216d40fd8e8b1a6a37a484d8aef15ea40e40478bc51356354a84dccf918ce2ab455590391d25431e839903114422ab465d8f531d0a23446f94e899d0a412a5d8cbb103f616d47449031144a431c6af8b9120e6426c847902f031240b48138cff1466319c2af8bcb1a7e33ec788897720822f8c7b98a611a4934fe6378b1b163a3f145778af515e226ac7348c8704ae34fc5e24bb1a062289486390732136423c817865b07922ec4816902719fe319c6378e8b1bd22e445908b5f16c636348208b1f16322f5c84e8d42a11f2ec48188a332122423a84dd0c70cb60f245d8902d204e33fc8188a33144a41cc633849721363f1467d8f111ae216d40fd8e8b1bd22e445918b5f16c6427c64690a71911431e5d89031146635dc848908e976340c45128bb1218e41cc6828d5f172228cc0fd85b520ae428c8008a2119762ab46f98c6718de042c5e590371f8a35c467d49fb98e2150c7538bd71b6540de58d8b1d16322bd45789036a1471e4483950579d0a35c482b4d058cb60f24816902719fe287c5108a2518de418c5568cbb1d1637a45c88adf16422c8c5af8b631e9e36347428df30f2234148178189015e424a682ca0d18ce2c7c0e890931d4e32045eb8e6f1a6e3412863cbb1206228cc5108a2520e6319c6378b1b155a2c7465d90b31bd23a2c0fd85b51ae233ec7a98fc51d0a2bd45788df30f22400453387c5195e39a40858bca94cf2c6c58c8c4b1c712ec68189073166635dc67c8d2f179235941e48d0f176240ec4628189015e424c8258e851ea633ec6b885b514ce40c48398bb118ba28cc6338c6f1cb640e40874a679a6a07ea849c97714d228348498f72976335dc8188bb11aee33e45e483c91a1e40c450f907318ce31bc8318b1f16323a2c6f490c11e9e2bbc57a8a6715ea2bbc7458de91aee33e45e483c918de2c7c58c8787071e350c6a98bc50c5e328c2a18d0294cf34d481c8877011e2f146a9880114ce350a5d8c1fb0b6a35c467d8f53218142266bb8cf917920f248398c6f211140ce63885431d4e2f5c6a150bf96362c6485f50c1966634bc6b289771b2228845568cbb1d0a37cc5e78bf714d228347538f731ba62a546ed5031a0c626f45d3903119d643048198bb11aee196c1e48d0f218e34a455450c7a0e640c483189bd19d643045d38fed19f640cc5d890c72062418c4de8ceb218240cc0cb8bc72145431e81790c7118a2ec46bb90010cb60f24816902719fe31bc58f8b19210e2e445e38adf16422d8c6af8e8b159a03e40458a851a8632346818db1022a30d41958c431e7e0e5471750c79bd23a2c0fd85b51ae134a60958fc097632e9c7f68cfb1666321467c8d2f1ae22f246c88bb1201616d41e48c8d032e07ec5428e8b192237a45c8903b01f234a46a15033a0c626f48188ceb21822e9c7f68cfb20e640b48138cff1e2225dc8198d770cb60f2468790c71f82125c6ff902f17ee06247b98a611a49431e86390331aee2e9c8188fed19f62e446f48e8b03f616d46b850a3a0622e9c7f68d7119f5431e8198ba720623fb467d902d204e33fc788897720c6331c8398adf1e9e37fc8638d5f1d16418c5d3903116c62d7c5918b21206635dc32d83c91fda33ec816902719fe3c444bb89bd19d643048398c6718de2fdc84f8c8d158e32248518f73190227ec65350c7a05e06246ee8d2493f739bc85dccb30dd940ce83189bd206233ac8609091211d40c656c8bb9174e40c46bb9033206235dc5758ad920e6319c85d841d205e31bc58f8b1901f2427481a5033a066430405b8db5155227ea84ed09d152f35ac681503195b22f241e48d0f15d641cc6378bb916662c7c58c8c851a5e40c45998d2f1aca25dc5748aeb15b241cc6e890bb083a41d40fd85b51ae233ec5d58e03171540c681990c1083a02dc6da81fb1d1637a45c8903b118a03e40458d351a862e1c681903110ed41d65998d2f1aca25dc6428bc90792343c6ff8e8b1bd22e4481d88c5031234d483a8189166634bc6b2897717ee3dcc5308d24a0eb31746378bf701f2022c83a8f72a0673a147a98cfb18de2ccc56c8ad315d62b9c6ff900b1b3e1d0c7a78a2b1ae216d40fd8e8b1bd22e446bb903b1a5e03e44d5808b20662e1a860cba720e642ec82590c1198e2ee454b90c7152e35dc8608c6f1d1637a48438bc7218a234481750c783f636d4831904b20e62344856902ea18b3a2c6f4865b0792343c63387bb073a3f045c88b21164639bc2cf903904b6400254bcba721823fb467d8c8519f235c480585b503f63a2c6f48b911b52234481d4da997920f246878c6718de2ab455587bb1d2640e412d8d34a18343045758ad9177236a45998d2f190a2b647458de917223a2c6f48ad917920f246878aeb18ce31bc58f8b1904b623440858d352076) (ReplayFast.packedGroup 6 0x34d481f8de9077a2e446a18a2d145e283250ccba715a63fb467d902d204e33fc78882290dea283c85490311431396e72d902f11a238845c88de91d1607ec2da8d70a06f12746be4a1994d22fdc5028a19142e0b6a5b9cacd2152412c8318ba716e640dc56c8d0520aa16d40fd8e8b1bd242e45c85037998e3d3c5138a2918552dce67d8b729a0b2b6468250a39aba2f82710ca7114de389a843cba71f623fb456c8b9095532ee45d38bc71b6a2aa40fd8e8b1bd22e4456c90869b9742cc8448d70a153418c4de8e8519d63d4c56c8ad319f63d3c682ca2b213542b66b984771a692b3656690ad1aee2ccc6978d6503a2426285fcbcf20812b368568acd217e2ccc6bb8d2f1aca34145e790409a0b34146bb8cf917920f246878b331a5e35946428bb920761eec6da81fb1d1609d484c90a91a6a1d1c6e550bfa15a287c5668d77166634bc6b2906320963a1482b8f4f178e1eec81d8bcf2081372e1de8d429a0b287c6bb8b331a5e359437a8dff20c62e9c64c8f4f1a7a3a148288a631a4942be0a59090a15b2b3483189bd174e42b45698fed19d633ec825909f201542b6856903b2062418c4de8ba7215e42b481d8d0511a22b34831904b1d0a3d4c7a78cfb201635dc8258e851ea633ec6b885b503f628a45138c6719f22f241e48d0f1bfe2c6c58c84071a6a2c4c62590951a0230cc2a9909c9a0b2ba457590ad20762b346bb8cf917920f24687903120c634147428f531e9e33ec6b8900b0b6a07ec6e590c71a6a33ec6b885b503f63a2c5e290be9b9735dc67d8d710b6a07ec7458a29144e33e45e483c91a1e37fc8478d35178a312c84a8d01161630cc2a98dca9a0b412c5748aeb215a40ec6bb8cf917920f246878b331a5e359437a8dff2062283c6828cfb1ae216d40fd8e8b04ea34d485f8e21140a298c6924d059756289c5148c2aa15f331c675904b11a2418c7a78fc51aee33ec6b885b503f63a2c67c8bc90792343c8638d35178a312c857509f9aee33ec6b885b503f633e45e483c91a1e37fc13a8d3518961d146808b0b1866052c848c55320db41b46bf509d9ebe35366a68e0a9a7f2f9c16d4bc59bd22ccc6bb8d2f1aca241c6c88cf917922f12847ca29144e418c4de8aad154e04bc05c8e7e940b38545028c2a9c43359414a82291432287450b82db17ca2ffc5c3858b1a86127471050bf829642fc83c4bc5978a185c22b8c8d1aa62e8433e8655170e26bc70d4bc5966635dc6978d65120e33e45e483c91b22389c7148655093a2e846a18c8d0b1623645c34c2b955a2a9c6155045894a0cac57650ad959a396c8568acd0e86402c67d9044a15b2b3483189bd174e3f146638ceb19f6412c856900a941b08a45e987bd13fa087272dcba715a61eec7f690b1a01633ea4fac3bd09ba127c6a18d53170e2f4c4138bff05b52b366bb8cf917920f245998d2f1aca241c8188b1b163a31745668ad315ea2bc44fa903b20ba42c44a98e1b1c46424c63385072096415c2da81fb1d1635cc73481791e26396a858c9f520762b345699063137a33ac82588d11aee2ccc6978d6512ee41745348d911ee2241c8188e29154232347ed8ba093eb40c44fa8acd15a6418c4de8ba71fda33ac684904a93eb35dc8608f5319f635c42da81fb1446288467c8bc90792343c5998d2f1aca08a483189bd155a2a9c5e78bf713fa342473f89f501723a9c69a8c711aee43047a98cfb1ae216d40fd8e8b19f22f241e48b1f16321d1c6a183bd1a06410c43b4d09966635dc6978d911aca25dc5349073170e33ec6b885b503f633e45e483c91a1e37fc13a8d0921612b366bb9063159a287c7a790c0959b2b3481d905d166635dc6978d6512ee37fc8189063205623448258e851ea63d3c6ee8d24a05740ec82e8b331aee34bc6b289071b22418c70d8e29209a412c7428f4f0c2e2ec664686551741413682e8b331aee34bc6b289771b2229a47b88aa1191a3f6c5d04acd98ba35dc67c8aad15562b348188aeb15d23a246bb8cfb1ae216d40fd8e8b19f22f241e48d0f209a2bbc69a9063137a2ab45538bb11d0a3d3c5138a2904ea02e40978e7ea09b35dc67d8d710b6a07ec7458cf917920f24687904d166635dc6978d65045233e45e483c920c62c7c58c8bb11d0a3d3c8158d431a0621dc799904ea09b34d444f90bf209d2b3678581ed1cb12bbe6f48b331aee34bc6b28977045233e45e483c91b22418c24f84dd077a2e1c6a98d4317f241cc534904b1d0a3d3c4138bd305b541ce5fc8dd31ee632340118ba0a18f289c51490aa976309d48254e899ea62dcc7445031977240c45128bb1218e41cc6708aef218e2ec48188a331b512bbe816902719fe40c45198fc519f63c445779073206228cc5128e8b1bd22e448598b21205e429c5664aef83f616d46b84ce195be04ac6705073a0e640c45198bb1218e35dc6d4903b015e2ccc69790991ac936a60cb8497201633ec7e250c7a062289483990c71b522bbc67d90c519f6287c5109063155a32ec7a78e851be641340fd85b51ae12bbe6d490c7176240c45198a2520e6319c6378bb91ea63f147428adf15de2bd45c88de91d1607ec6da8a0d205e23144d59001190e40e40478bc4a18b2b7c84dcb911ae242266f490890b6941367458de9216623448174a0d979e288465d8aad1be628345998d2f1aca3a9c638904c9b53)) (q (ReplayFast.packedGroup 6 0x409c67f8f11045242546d48dcb0cb60f245128dff1cb62c5450f8ba719322c7c58c904121321d1c8178c7106ca065c24b8aa91a7a2fdc68089fd1896087405c90010aa641b46bf8c1d183e0bf46518e53206a350c7ee4ce1a16636a472d8a33144a40c4816902717722ccc67d8fc5092e338450690b3144a36a45198cfb1f8a2b7c5dc8e5b19c22fdc5e78b15144628848188dd1163e2c64114909513fa348c625821d142202e4753900118e211042a9906d1afe307460f82fd1946394c3a39034941b3594697902f19fe41a45fb8bcf143e254c50a8eab1bf23b9c78e8a0d12621392506c09b07561cac81f8f751c36388c16d8aa10abe28344e78f76941b31cc538823ca14735c42da81fb1d1637a45c88b5f214536a68598b331aee34bc6b28da9179e4102852c97720822f9c5f18f731eea294c55090151bb536a66bb8b331a5e35944bb82291b2242cc5198a23143e288472d9031174e326481d84971b5234f45e78bf7214a27f4530821d1ba628446468ea70be22e82859cba721663fb48318cc71cb628347858aa902563d3c865865b0792343c7e08dff1a0228a45138d3f200204bc05c821c95eb02340b5832b2105432e5148a27212934fe2208b11186634fa85cca29144e04bc05c821c9e173c2c5d390b31bfe34947f64f0b974e42cc8318e5b198e3c2c7a78bf71bfe2b7c5068fed19f6372c85c902f205a409c67f8f11120e25dc32d83c91a1e40c45308fa91ba63dcc233854f1ae22f047de85b5186207ec7458de9172228b45178fcb18ce2c5484a84071a0234d469fc66f21213c2e62e90b32172396c5568aab163228d4733810f03da3ccc563866516aa37dc78550a396c641c285cd0b3141a396c24b8ba71fda33ec816902719fe3c440cb8aa920c6331c7a789771c0637fc692508da11a426a843cd491c1542ce5068e5b016e2aa48599087080e319c85c8dff20d6349285cd08718ce42cc203902d204e33fc5068e5b016e2aa45748aeb1f622eac8008d051ba22e2c5fb8a6120de42e417e8cb320f13f3e32d83c917722f2c6b98fcea0d72c5467d8d0517ee41ac4bb902d204e33fc6ff8ad90cb60f246878a611f523dcc6e9905508ce153c2da8fbd03f62f047458d35186237a41ca8b91145a28bc84a8d010cde41b2843d0b3141a2b64818908719f641ac4838e21172237a474581fb0b6a35c2843d02d204e33fc8598a0d1cb602dc55490311756421c6f48e8b03f616d45b990a320d12dce5fb8bab1f6243245b98f731eea38a4529846f1482040431a87971b063d0432a8d3f19a543260a08f1d0c6a38a470d86170caa360a851ce5b1ba235c44bb80b71552380c5c550b3941a396c05b8aa9083a3744599902f1a5e42cc6b28de912ee3a2c0fd85b51ae233ec5d58e03171528365d38a0d21463fb46638d7719f635c42da81fb1d16319c67c8bc90792343c5998d2f1aca25dc0a68dff1cb62c6c58e90c918ea157c2038d731a6a432c57a8af1025639a4805817920ba2fdc6548f7314ca34043378cbca1972c546ff9063155a2aac7498e951e163d3c66c81ed1cce2d548658a451a49432e5998dbf15da1d4c0b58b66a1932ccc6bb8d2f1aca25dc72d90632076125c6d48f4f1c064292522ca29144e31dc2a98a451a0142e65148a271ba22c6c58c8c4b1c1631dc2a98a451a45428e72d841d207602dc5068d77166634bc6b2890712ee37fc81887e32146402c82e8e2316e62fdc7b98a611a49428e6bb8b33141a396c20e903b080e319c67c8bc90792343c6978d6512ee053467d8bab1ba22e2c5148a271cb62c5405b8ae915d630e45dc8dd116362c647018db503f634d4625907916aa09bc05a8f191a9230547058d2318ee2912566c7e3166634bc6b289071c4625dc6c88ff1148e32347ba854717422f9480a4b739756291c5fb8f74a07f29845fb8f72941b2ccc6bb8d2f1aca241c4bb8d911cb640c45d38a0d15a604ac24b8fed207633ec8058bf720ba38a470d8f750caa2a846ed4a0d966635dc6978d65120e37fc6c88cf91cb640c48318ba7155a2aac50680b71622065c7f68cc71d263a5481d8cfb1e9e356c5d88d71144e28a42da81fb1d1640fc6408b331aee34bc638865516e632446148b531a5940fe6ac8c8d1742312c84a89af1a022e1c619903e941b2ccc6bb8d2f1aca25dc8318ba7141a2ccc6bb8d2f1aca241c67c8bc90792396c8188aeb15ce2ba420e903b159a35c480585b520ba07ec70d8e8b0caa12746538c911a86428c05a4acd9cb6107481d8ae715d62ccc6bb8d2f1aca241c67c8bc9079236448188bb91ba233ec5d58a2714522ec4640905d1b6a07ec7458b731c4e35641568c8d1ae62e846259095135e348c5c38b0d186e077c3a985a5159a3d7a506cfed198e33ec7a7900b1c06429281fc1df1ebd2b366608e7296e732046bb8cf917920f245998d2f0caa12746488d43188e2f8408a8b531a592ec67148e1b0c2e2ec272dce5b16e628945668adf172237a474581fb0b6a415c8258a23144230aa50ccbd70e8e3a9a72dcb73143e418c7a78e852096287c8318f4f1d0a288c5108c2a96e72b34818902d204e2e9c854904b16e62b7c5698fed19f633fc6e58f11120e396c5d38b7315a63fb467d902d204e33fc7888acd1b962b7c854904b0cb60f2468790311432234412d902f17ee35c42da81fb1d16) (ReplayFast.packedGroup 6 0x329c6de90e6a11f31c432a8f8f192230a45a98f929bcb31c424e8f8f1826350a684cad321de43646bb8b3319c233e45e483c91a1e34bc6b29031174e32645dc8b31165a36d480581fb19f634f487684071396151c69a8d0918ee0e545c38c9319de301c7c64d098cca2d5458a8aed05e232a46258b9ca1db40c46bb8cf917920f246708e8b21da2ccc6978d65120e364468486651d1637a45628ce11aee33e45e483c9166634bc6b289071b2240c45e28e4d1a8603e47138c7308ae0ab46a98d73204a3792684cb8721be2e8464688d90c2e3862876cac518e21274653909f9a8609bc6098e509bcb3564646502590d640943a9808f19da3792726cc131232427c726505f9a5a3df284fce5109092f167458ce11aee33e45e483c91a1e31bc5e290b91a6943be6708b331aee34bc6c88d6514c2417487190ef020a2f946468ba10caa425a86ccd77166633846978d6521b22f3c82050d9a1b233ec83189bd213e2d546bb8d710b6a07ec6708b331a5e35948188ac920be402c58990ed16262b4c7458ce1166635dc6978d650dea33e45e483c920622a9c61a8e01001a1afc7998f3519da328c5d98d0921d235cc2af908f141e298c875508f98de2b4c7458ce11aee33e45e483c91a1e418c8258e851e9e2f148478d349a1333647458ce11aee33e45e483c91a1e2ccc6978d650dea39346a18d09141e298c4688e150f5e35cc199903904ea34d2684cce1093a2b4c5aa8b331aee34bc6b2890719f22f241e4906320963a147a78d0920c62b4c8258e851e9e35dc67c8bc90792343c1ca908f1a6934265768c6721c943b65c390df19220fac8678f83183e30a48768e00a13f33ac825909f14c633845998d771a5e36446b2905d21c63f6c5d08d08a13f427c80550ef99c22ccc6bb8d2f1aca25dc530905d1ee543b66568f7ca1d71ebc70a50e995922d5458d8b1d16320ccc73587b70ea6439e1f58e08a1cb3a2c687814b066634d46b9854d055a389a871cce1166635dc6978d6512ee41747b850e19e9e3a1286fc655150626bc86f4e4d963e2c646098c431c99417e5698ce118ea2ccc6bb8d2f1aca25dc6c88c8520c6417c530905d1e9e3dc47428105209632347ed8ba0a1b333845998d771a5e359437a8f531d0a412c5d58a0f11a22c0a670cb331aee34bc81d90db19c1437e6028ec0a06732a42584ce199c240ec6bb8b331a5e35948198b151b82429c6485033a06633846ff8d371a4a3d4a819d033207633845998d771a5e359486f8b151b82429c64850bb958e1f5465390bb1cd9437e5998d771a5e35946708a190dea33e45e483c921be31bc6708a23144240ec6bb8cf917920f246878b331a5e35941149063137a2ab455386e1077a2e1c69b8f5319f635c42da81fb1a6a2f3c5ff89fd04ea436286fcd431d1607ec2da905713ea074484c50dda096096c4fa4d37944628847428c2b209540ce81d87d519c235dc6e890331d1607ec2da8d71171635dc81d8ce1166634bc6b28d37162a37048538c909a6f35dc81d8ce10faa40cc74581fb0b6a2ccc6978d650dea415c4fa81d1213140ce5998d2f1aca286450a8cf917920f248188b1f163240cc69b8d42a1b7436c6c84d09820a323269bce431a6e340a86cc0b91cfd286650a8a1893eb412c5319051a0a2412a670d03b1aee37fc5998d2f174e33844fa8fed19f64364522900b1a12349286dc8bd124e4202684cc81166635dc6978d6512ee364453090731ee22e1c08282bd191943666bb8ba71fda33ec5998d2f1b2240c458a90d91aee37fc5d38fed206234943ac8b1519f635c42da81fb166633e45568aab21ae167c7498dc11d3a12446848e44a1b3402c86c8dc119222a1464687ef1ed200346e38c4b173943665aa8ac70eb22c546bb8cf9155a2ccc5558b1d16322a9c7498e951b8e3ccc66c8f351cc632dc73b8abf0ea62d9a86bcdc718962e7286ac1e9157d434e867826e9a1331bc7458d7719f22f241e48d0f166634bc6b2829512ee3644530903f17ee41cc6e98b87191a1b8424f8ba11a8634d454a8bd318d723f46355091962a2b1461c877b16aa28348488ca69937326c7004aef96f239124facce1158a30e481d9031163a2c6458a87590ef62d5450687b72123309478c826e99c340ec6709063137a2e9c8488e5b19c227d45698c391aee35c42da81fb1d1633e45e483c91a1e40c4564877b16aa1f545069079184a09bc6598f190dda2c4c7218275201631bc5778d34a1233fb4675904b1aee35c42da81fb19f22f241e48d0f1bfe1f5413a8d35212234248255091a122402a522ca451b2143461ca8aed1a1a38d2867cd7b1ca2433660e8e00948b0fe426d9080a1232c4c84850b7944e28a485b509198961d146808c33212127d65698d771ae216d40fd8e8b1bd233e45e483c91a1e2ccc6978d65045240c4831904b1d0a3d3c3bd89f520c62b4c8258e851e9e35dc67c8bc90792343c44f908f1a6927d64fa906315a6412c742908f1e9d27d669a89f51e17410c2cf8e4293eb31bc4fa4f77974210947604a0d95921dec8278fdd9e663142670ccfb1ea63a14670904a9aff0fe426d8e0899c333ec5d38ce11fd9396e45e89271c1136a66198e0099c333ec5d38c9915a634f45138f531d0a28a461550b39ae216d40fd8e8b1bd22e445af8b6320f940c681890b3179e28845118ce1205a))) (q (q (ReplayFast.packedGroup 6 0x3f1c8004be795063f32852cba71932380c69e50efa1b22aa486c8c8f211a43bc6e84e51991e43648468cfb14663a227ddcd91067e153c7dd50ef97162b4c5d38c99191e43648468cfb1a7a35944bb8e02a1e729945fa8dd299c336440b5808d21012da660e8f8ea1b32ccc6bb8d2f21b22da4670902d204e33fc6b2816b15ea3f6e86f8c90946f05ac0468e0896d32da451b8ce11bfe2e9c7ed8c670fc6101c87990ef0a8e394456390d9190233845998d771a5e35941b7890712ee33e45e483c91b222c6c58c9041143242945f38bdb17c6388c7608f7518de2e846488c8d16d61c4c54f8ca7170e38cc05a8c771a92357471a8be11fe539466928feca1e733847ed87e3146e35dc5998d2f1aca2e9c8058cfb21323fb27edcd77174e28dc5998d2f1aca364467090d919023f6c8798fed1bfe43bc6924fdb946e33845998d771a5e35945d3900b19f63fb45e7904096d328dc6708b331aee34bc6b29063137a2da446887e3209642646754b69946e43646408ce1166635dc6978d6512ee364483189bd16d233ec80590f319d6412c53490731fb62e1c3898c9096d328dc6708b331aee34bc6b28ba71fda254c84c4a37946e2b1461c90d919c235dc5998d2f1aca40c45d88b15170e437c6488b6b16d2329c1378f19184a394251bcad321b232046708b331aee34bc6b289771b22418c51b8cfb20164334468904b1d0a3d3c5d88b8721be2fe45d08e4d1ee9433651b8cfb1aee402c5648d710b6a07ec74590d9190233845998d2f1aca241c67c8bc9079240c4866909f1aee2b4c6708c752056418c826902521c2412a726c46f19192ec638987891c1128de6708f531d0a412c4688a3703f63a2c6bb8ad3174e326469e90d919022ccc6978d65120e36445d88ac919f22f241e49031219a409484fce1918e2127484f9078a04b37a46378cf917920f245998d2f1b22359463982d5055a185c6a98d73191a40945d090df170d436686c8dff1a4a33847268d77166643d43f18d2f1aca2e9c84c8feca1eb35dc5998ce116aa34bc6b29031159243d458990f121ce380460e8c1f186a2e1c86f8c9107d6417a878d0d919c239344688dff20963a146928f52a1eb43646ff8d2519c243647268d771592234487a8e85209643c482e8ad318ea33e45e483c9174e32646e88d3d171635c456685b503f63a2c07c8d43123241d2878cdd120162e2a87ad0d91bfe34947a94e4da1b237fc69290f51c9943b63bc8c8ca1eb43d486c90eca0c30ab470c50e7801a3ccc5888ad3158e31ec87350ed9bfe34945698ba7193234f46e890ed03f616d46b88b8aa1eb43646708b331aee34bc6b28dff174e349487a8d771ba243645c58d710b6a07ec7458dff1a4a3d4c742904b16aa338467c8bc907922ccc6978d6520622e9c64c8ad3159234f48308bc7162643c46bb8dd121b22e2c6b88dff1a4a3d4c742904b174e32645698d3d20c22f1c5898ac90b6a07ec7458b5519c233e45e483c91a1e2ccc6978d65120e40c45538c351c02003435f8f3319b23cd46768de517662f14874908f1ae6350c15690e51c4e2bb44928d0aa1e32e1c86f90f1192231c424e90cf216143d67f68953213142c67c18c471a8541866708b331aee34bc6b28a6920c1431e675904a9c9b2ccc6bb8d2f1aca33845d38fed179e4102866cce118ea35dc67c8bc90792343c5998d2f029617040b390cd15a628dc72681fb170e34d431490c7205642c2866cce11aee33e45e483c91a1e2ccc6978d65120e364483189bd219a07ec69a90f519f6402c82e90f319d6412c8328a691fb631bc8718ba11c522a8464650f5974e3d4c7f68e851442288c855904aa1e7241c4a990a51c3139366bb8cf917920f246878a3703f63a2c69a8ad319c231d46bb8cf917920f2481890c719f6402c8158c6f0a9a393251bcad319c22ccc6bb8d2f1aca2e9c64c8bb90b6a36d46b88cfb1ea634f47428a37209539367268d42a18f2e9c64c8f531a7a3a14863904aa15b343c8568e8aa19b33845dc8ba70b6a36d46b8905d19f643344a98feca19b2ccc6bb8d2f1aca2ee45d385b51b6a35c482b8cfb2096424c7f6508f95922c7c58c8919219e12146814bab99f62eaa86ccce1166635dc6978d6521b22f3c8204dbd8b1638d2869cb531a1330fc7c950d9a1de35dc5998ce121b233e45e483c91a1e34bc6b2836f1bfe36448188ba716622cb46848fed19f635c480585b503f6434c2038d351a7e34046de8b8721be2ff45d08c93191a33bc46c82df180e022c72a50d39aee2e9c6848fed19f635c42da81fb1d1643bc8058b3319c2436458a8cf917920f246978d911aca40c486990ef174e34247f68cfb2016436458a9031186a38040068dc7211d434e5c390df174232446468b5321a631c424e8d43188e34b47c181151af643345f04dbd962a30d4700800d1b8e423a869cce11aee2ccc6978d65120e022c6ac508f98962e72684cd771666338463d90d9162a34bc6b29031158a34248478c6721a62b145698b15186a38040068f331b79434e5c390df19220fac8698ca6a11f342486c8ac51aee2ccc6708b151a5e3594818908f1a1243645628ad318f62c548188c351c02003479990e6a11f2e1c86f8c9116a643c4638908f219e3e0c35f8c1f1c0143c66708b331aee34bc6c88d6521be2e84646890701163562873c6651b7b) (ReplayFast.packedGroup 6 0x33ec85e8c2b0cca412a7e5cb55218a29c45378fcb1c3231bc3f28c811f7e24948688bda9b832e746fd8aec9857418c4de8ceb141e281285eca2d2189428e5d38bab1fda33ec66390d91552196c1e48d0f20c63f047a790a31bb93ee6816902719fe3ee45998d651a5e40bc7268bab1e2233ec7e28adf174e3fb450a8fad09e242f486c903118562c540e889cb1b82363464484912176150c81a8bd7181a37e403885251fa530ae7dc8ba7175640b48138cff1e2233ec7f68f531d0a412c5118a211855424e78e8eaa9bb742546804fb99f7242f486c8ddb19f6372c817902d204e33fc84981d12131376e86c8aa90dea42f46338bab174e3d4c7f68fc51d0a2b7c5458ddb209643740858bdb1f9e36dc860902e9f7342347dc509399f643645548a61052a25dc5d59063137a2e9c6638ceb2126412c58a905b15be37fc86b505b99f6436455489771756196c1e48d0f2062418c7e08f4f1bba320486a8b2120b5424e83189bd175633ac67d90d921262b7c6b885b503f63a2c6f48b91145a28bc6155093a0c62eac5d38cc721b22aa44bb8e031e9d36de56f90d9143240d481883bd024a36dc6389093190239146b18a669fb317c450a8be517c63f6475550ef97ee3db2545cadf151542f6816902719fe2eac86c8aa9174e374459990bd21de3a2484650bd9aca3c446978cfb205e3fb47e28b8b205a409c67f8e4d15be28547888cfb1ea63a147d684f121b240c485e8bb1162a1d645aa8dc11b1a322424885f1150642ec2a1903517ae30347558df919a601c429280231fa636c447e8bdb093e0e547228cb115d941ce3a38bd71dcd393649388bd1b1942f65308a150dd242f44ce508d9bfe2b7c86c908d1a4a2a2e7d8909aa11b2e2c6e84e89a1de2b7c816902719fe43647448ddb1b9640bc8468b1521b22aa45308dff15be0a544bb8bab174e435c7f64e89a1b22aa45308bab21de2b7c82c86f51cb6412c67d8a0f18522812846ca252135435e5fb8fa9178235c42da81fb1d1637a45c88a2d145e435c84a8bdb1a0219bc61790aea1af2a1c544905515122a1c5378a730eb22c5456f90d9206237046448c8d092242ec2a1903511fa2efc6378e4521ae167a82ac927117a41f26edd0d9155229845d58ba719f63fb46ed8adf21b2286481a9031158e150c827826f1952312c5ce4ddba05e429c5998d2f12ee36445d08c8d17ee374a64ecc9d1ec530a6516909aa0b3418c4de8ceb20ae289482c4e5b974e3d4c7f68e8513e943be816902719fe2eac86c8fc51bfe33ec6e5902f21de34925d8d04b14d2414282dd0d9172237a474581fb0b6a35c27dccbab1bfe34947e250ef9756436432d83c91a1e3f044bb86f5155240c48318ba714c243bc86c8aa912ee380a877cf4f1d0a331c50a89f513f6435464087e7124e3dc47b9810517f232346d849fb96422e444fd50d5958e2c545aa87d5154e413c85d826f0e7632a47878d071cc6435473b4d4789e207744028d4697572eac87790d915523ee486c8a33215223448258ad90fc632045699031205a409c5d38c9919fe151c82d90d90a8e40b48138cff0fc632045d890b314c2396a82dc4f11f5a416c67d8bb1185234f46d890b3206a377442e8c09095e3c747918ee90c6a3fc475f4fb9975643bc6408ad315b243645549031205a409c5d38c9919fe3ee46ed90551bb6436455490ef17563ee4816902719fe31d46408ad3166642346978e88a0ab13c47d6905b1b6233ec5fc9055185234f481a885d1812386c86486351ee63dd4529846f19a62a2a846c97721b22e9c64c8c8f1b222e1c84690df17f233ec6488f751a7a2d6c7265015950640526edcbb121dd3ee67dc8baba1de43645d58aa89cb725dc7b98f7117ca2fe40828ec11f7939461de8db6975732045698ad921b240c45d38c9916662eac7288e5b03a2151c8178d2f1b9635946c88cfb176230a44bb8d3d170e40d45fc8c091eea3b042378dda9ca32ccc7288d2f1cb640ba5d5cc8121b228cc8548ad315b240c45d38c9916662eac8258e5b205e34bc6e58d651b2233ec5d88c2912ee34f45c3903520e62fe46048a531eea11bc7bb8c8c9757283c86c8a331cb640bc6e59067175528363e68f4105b543be816902719fe2b4c56c90d9155240c45d38c99166643bc6978a0d205e3ee458a866520aa30a481a8b731396101c5ed90b320da41ac7d690691a7a42940a084af1e3a03e47798ee30c6a2efc7fa8c6896e740b481390ef141a2ccc697902f1f7233fc51990d915523a247d6905b20d22dca859cdff15a62e9c64c8dd11716349483dcd051a792dce67d907b16e53a2686c902f0cca37fc5548977120e3a2469290d919f62fdc530903f20d6374c2a789251c4242ca614cc1312323f72744c97715a643645548ba71932374469e90a51a0a2e2a82acad921b240c4638849d1fba304c81a507b959228cc56c90d920f603e448c90349fbb2b247ee8ca69f73436451990a915a62b6482588d11f722e446f48e8b03f616d482a8d0519f63a22506cb551592436451990a915a62b645549031212228343bd87d5209630a4827873b196634b43768e091cda22047e7810b1f722e448449052a0db29846ff8ad315b243644bb90a519f6341482a85b503f62fdc7458fa91bd22f045c88a2d145e425468085530cde30bc8364bdb8cb60f246878bb91a6a)) (q (ReplayFast.packedGroup 6 0x35fe5a78b491da943564cf8e809a7f06046b350cb97de3ea26a2cce31a8940a672282ef1c8d38266b282951afa30245c3504f9ea22ea2863cf6d20c71b547b74fe19fc2333285ccd611bc6377c64c8cc319e23d426efcfe11bbd42a66658fc8a06343648188a33215242e486c9063218e33ec6bb8b331a5e436442b80f3201640ec522904ea18f3d3c74286af209542a685486af209540c686c9063174e40c486c9063137a287c2a290c6a0633d3c7428cc71757188482550b3a166348a827cb1321b2314c82750b9a1b22e9c64c8f531a7a3a142a2904a9bb725c469a4fa38f5640d65408f8ca05b12c473650d9a1b240b46ff90351f462a2c85e90b71bb53e8e81a902d15a62e9c6e88cfb1fda288451190951a4540d681a8ac721b23e8c5ed90b9205a2b7c5d58b11162e40c45998c15186619bc7048bae9f4740b486c8fa3217a42dc8144e0993b2070c6f08cad16b236ac76d4fa3974e33ec8168ad31fda288451190289e773cec5258fa2a173199481a4fdd95023f5a84dcad9145e426a816cbab206a2c44816902719fe40c45d38c991ba23f747888cfb1f8a34f456290b9206a40b48138cff1fba3c4467d8ba7193234f486c8e091452289c8144e09896e2f6a85cd0b91c1200346e38baf0cde432c69150b99452289c86c902917b5382681a8ac517562c4458b90311ba22ccc8658d23182a30cc3378dab1c122eba817c655180a26bc7744d05926a384a7eecfdd1a0a418c5d3902f206a43647ee8fc51bfe2eac5138a292172425469f502f9e9e331c4a990989a7f2f6c69f8d009c1338245ac8de09fbb40d45628bab16222c5c8188a3721ce2d543328f691c02306c60e8f191fba0bc41f58e7716fe3822814c12f2051341681a90d91a0a3f1467d8dcb205e436432d83c91a1e3f047e28cfb175640c44c790d516422e446f48e8b03f616d46b84d05a06a43646828cfb1b9640bc5d58d7f158a28cc5889031163a2c64187877b219e32841378cb71c12401c7b4800d1b8e312c5d750ab9f1e2762682cba7193234f486c8d051452289c5d59035162240c46e88a3721ce380461990951a4540d686c907f206a42ac468904aa0ff3a14854907f1ea628948628cfaa15743648558adf15a641648259035205a409c67f8ba7141e396c37a899d1e2233ec7f68953179e3b9a72dd0d92156396c54590bd15be2b4c6ff8d2521b241648258a6313ea30aa72dd0ab15a6374467d8e5b171543865898e011b5605ac6c650aba1b241fc816902719fe2e9c64c90ab21b241fc8258a0f205a409c67f90e121b241fc69b904aa1c33f148708dff1a4942ae7888cfb1f8a34f48258bab21b22c6c58c8b1316aa28dc8558bdb029642d457688831a92312c70550b3962630cc2a98d9b1c0142ae5148a27215528160a5855315d934de86c907f1a6e283c37a90d9140a42ca69bc6f5141e43645d38c991a7a2c0c8594a05a1b233ec6148a631409438686c907f2096418c5d38fc519f63c4437a90e116063fa285acdd10aa642d46914c2995b230a281ad0d9206a34dc56f8ad320b2412c86890d91a6e2b7c5699059209640d45d5898f1f9d43468178b331a5e2eac6708fce9a6f2ccc69b902f1a5e359481a8bab19c2434269bd02d204e33fc5d58d371e2233ec7e28d7f177134de81a8bab131e434281ad035205a409c67f8d371fa640d686c907f20962e9c64c8b33141e40d45d5898f16f940d68178d2f1b96359467d86f51f8a34f458190b29f9f319c5698adf21b22e9c5998a0f03a2096c0858bdb1f9e40d456f902d204e33fc5d5903116362c7409290bb024a2b4c56f8bab20623ec45898e5113f542ee5898b551ca238047b48c1f15f21fbc7348d8d195e3e1a81ad02f1a5e372c6b28cfb21323fb27c3c4591f0d39465aa8b33001a1afc6bd8cd9096239dc736875308b23b6a4fdd0d919f642dc85e8dff175640c47008c33212a34027d8d0d920622e9c7d88fed13f6286472890349a6f2b4c5d38f1119f63fb47a98d369fa7436456f8ad320b2412c37a8fd3151642f485d905118553f4e56986f51ba233ec72d8b8aa17737fc5318d249b37366c57650b7945e4312868d0d920c62e9c64c90d121b241fc85b904aa1a33d3c69e8cfb1b9640bc5dc8cc703a242625bed02d204e33fc5dc8fc519f63c445dc8dff1f8a1bd469290d920fe412c8318ba721c2331c7a78a0f16052ee65d58b132062413e564877b219e09bc827507fa0c63a1483f90a8a1c3418c50f90e113e939ae1788aec9f7333045764bab97564364554902d204e2e9c67f8fb91cd63ee45dc8bcf208139ae7888cfb1fda254c816902719fe3c448348fad1ba239ac4a98a15095e2f3c7734e6b97163f2e50a8a611ee63dc45f28be3020a37e47548d8321472a0c7644bb997722eac5d38fed1bfe34925dccfb917722f3c8204bb9a1b20a544bb8fb9205a409c67f8bab0cb640c483189bd17722e9c58d8b33163a3fb46758cfb21462b7c7e58c6711a21f8c2af904b1f9e2c5449b89cb158e398c86286c713b2371c5398fc7195e32cc7458e6b1cd2329c6f48b7d05d63a746a9861d206a23545df4fcba1b22e9c5d58fed19f640b48138cff1f7225dc85190bd20c626f46758aa914c2241c37a8b1b163230ac8258b151f96418c4de8bab19d61bd486c8aa914c240b48138cff1f7225dc8518ba71fda) (q (ReplayFast.packedGroup 6 0x358484f4bc59ff235e2643ccb5002a3732676c33f0a9e353a830c55f20c1342e02690e9a1d227625f0cd61215202e4800895113e6333c8298fe1172a394c7e88b1d159a375c5f088572006330c6784be19ca627cc66790531fc22e546b090a9017240047e88951163a2b346eb8bd11abe279c4f28ccb02822f8472989f3199e414c7f08b951ac242a405c90011fa2254458e8acd1bae332c5e88141158a30e46af89e713ca107477d8ccb0f9a3d040a08bf71ca62c346258b911916219c6858c2f186e33a428c82db18de33b487889ab190e1ea45e28de5182a27646548d7f21e937966ea8c4d059237947094d0b961a30546258d0b10ce12bc0a08b0d182a312c65a8ea1002a2a3477790cd21e2185c83a8dd5189a0b247098bcb063a157c86450cd961a433468a4d0b9b5e3d7c7b18027156a12dc6ea89d91afe3b625f0cefb19961f347a08bf71ca62c345628c3918962f844338ccb0f9a3d040a08bf7161a30546258b9121e22f146e689d9002a32a46bf8cb51f9e33a428c82db18de26ac64387a921e92f865f080d31b9a276400a8cb51f9e33a428c82db18de342c60e877b1f1d342e5868dcd002a352460a89d91afe36e46f08abb0ce638e25f0cccb0f9a3d045fb8e53161a345464584411b9a005465a8fcf17c233a461b851919da0b6a872cb0d19be32d487a8015156e3752847c0ab055a384a874cd7f1bc13dfe3678cb51efe3b525e2c3d720ea37961568bca99db31bc5868c151a2a13c46458d791e6a34c42208cff1b1a36c45ac81d91e32321c3d490f49e6b2cbc5e150758282319c1eb90c917960c740558e12959b2b1405b90b49b9b2b1c5d74fcf82f630bc7e74f01986630545888fb31b7232d445b90a51d2d332e7018ccb1b3142d658885bb186642d4803817b0d8e070c7808cad1ece3732729ce531d1637a46db8e530cb60f246878d171d1637a42da905113ca1ef46ef505d977e417e6ca8796a1e30cfc2a78d829ca727cc66790531fc2394c6c550f5886238dc6b69025804e3a62826cd5b1b5e33440138f3ca05705041838f9714b1427e6618ce6a19b30547fa8be19b5e2f0a829cd611941394e4f290890f7a377a750c6cf196a35fc7504e4b9c96394c2e48ad0a11335846504ff58d9e32d46bf8edb16b23b54852ca4b1efd419e3638fb51b4541ae011907c98a311745814c8b9916321467c8b911bd23a2c6b08cc319cd322e6428cf9172237a47458ccf13e6322c5b08d611bc6330c6788f5119323f846c58b951a5e359405c87bd2002377c56385bb096e31445698a3508e2413c4a88f55161a37540e18cad20da41aa628cc8519f22e446f48e8b13e6333c6b08cc319e23d4464c8fe1172a362c5b08d2f1aca02e48008de30f7a377c2dd8ac712ee32dc6cc8c511752380c5258dd720ce2c4405b8b57009a401c36389d9002a25446d18f8f196a2c7460e8dae9917321467c8b911bd23a2c66789f3191642946c689771ac2378c6618cf11ea232647f08d8b172a02e43de90011bbe2b1c2dd84b71fea2b4c51a8471209e25447aa8b0d19723754841801517fe32d48448c330aa63342844cdd72006429c6448a611ba632327facde91d1627cc6678f5119323f845ca8d611bc6362c3de8ddf0b762b1c4bb8cb71b322ea47018dd7162202dc80386c703863c046568951163a30cc85a8dcd02f63d9a852ccff077541ae6eb9003214e2e82836cb0d025630cc6d54c519bd23a2c4f98ccf1ea232647f08b951ac2378c6c587bd1bbe16ec5638977196e36645d48e031bae2c4405b90070d8e070c6e38f9b195a419c6d5804d183a31425b9cc3319a1419e6f48e8b13e6333c7a88c991fc22e546b08de31b161ef46ef85bb158e25dc65b8d991752380c61c8dd7162202dc80389d91daa30544a88b1c9917321467c8b911bd23a2c4f98ccf1ac2330c6788f5119323f845ca8d8b1bc62d645468c3b16ba1ef46ef8ac7191625dc05c90010b7612dc833847112a23d5460a8b0d1bc23752833c9f3199e3d4464c8fe1172a16ec5638b5918762d7465b8d991752380c1f58dd7162202dc8038cd393b237846128f8e97e32fc4669505595122a1c82a4f7788b23422669c8e51bcd2ec6791809a9d1309141598ffe9ac711741f78ffe9fd303cc0408fe894cf1b8461e50d79e9e24746634d9b9b363daa694c0b71a51416e5b18b5f1b1a42366f58d7916ca33fc69850638736418c7d44cf59cfa2fb46078cf516ae18440138d20a1832b447244db78cb60f2468790dd17222b845718d8b1fc2414468b85b49fc33f844f68ccca1bb315c67d8d711a2e16d2828cc991ca2289450f8d71172233ec56f8d3c9a8b353c6a24e519ca22e445158d7113f733ec7d74e5195b233f47f650bb9f62403c56e8adb21753ec656b8ad521773f845ca4d97899e365c6b68fc29f5f3ebc64c4b7da1522e446658c969fa7060c76c4c9d958e12dc3378c9d1ba9434661990d09a6f04ac69b4c8b89e2322a5dcc9b519a2337c6904d6989e235a2868d0d11f653f3e7b190d185da3d725b4cbaf1b722da44ec50b5896e30cc3378db89ff70ef47fd4d37986637124facac9182624647c74c2b801a373272dcc89004636c282cc49908423a02803c4b7175d38365ab86111c1932de50f8d61219d28165aa8a049fa33f448274ca199323f447a850cf9996366258eccc31ea9) (ReplayFast.packedGroup 6 0x2b365638b17025643a472f4cf598323342846c7bd2171417e82f90539b6e37a474589f3199e362c8298fe0a16b2a047594be1916e3ea60b38ed499972984865505fa0be332c32d83c91a1e345c2da8fa9192e35c45c54fa997223f246b88b8a9d1f12dc747506ba1062fe47b98dd320d53f0652f8bf510ce3db2729cba919fa34f282dcb3d1b7d417e6658b7d1ac23a2c4f2865b0792343c68b85b520a2417c82d829512ee394c7e0905b1996394c5be8d6113ca196c1e48d0f1a2e16d4828905f12ee2b6464b8d7119f602e469a8fa918a62f845638d71216a25446914fa98cb60f246878ccb16fa358482d80b91a6a12dc56389e51a2e16d4828905f0b762f446b88cfb192e33c45b28b5f15b23a2c4bb89511a4637dc5868db517ee29847018fa91ba634f466a8c8d17523f3c82090a7143243946448d43077a42327e0cb9114e629bc7e48fc11ae233d46788ac5017234d45668ac5187233c42da8d7112ee314c05b8db517ee29847d48cd512a2348c60a8b0d1fea3f3a566c9511a462c3456690071b6a276400a8bf714c227d465a8d431f9e004466a8bbf03ea3ea26fbcc15096e2b1c2dd8b17162237946ea8ab7156a3ecc780c36d19be32d421890a51d2e2d5c3398da31d43060c70550f5886216ec220855321ea055c7054be19b6a24747018ffe9ca7196c1e48d0f1a2e16d482889e50f7a377a867c867219d43ae531810b21d5332e6f48e8b1ac2427c6f48e8b2112358482d89e50f7a377c4bb8ccb196e358485480b9200227cc66790891fc22e547e88acd12a22c72665cccb1bad41d665b8d611fa202dc6658dd6a0b7416c32d83c91a1e279468b85b520ea394c65b8e8b1bd2414482f505b9b6e37a474589f3199e414c6a9cfe11b15394e83a865b0792343c68b85b5143e36647298d53196e35c45c58a251722196c1e48d0f1a2e16d46b88b7d19ea2b1c82d8ac70cb60f246878a251a2a2e4468b85b51ae233d45b28e8d1e9a338c5af8b7d17aa284c5ee89e70102254c7738951017212bc6918d3517c2305458684b71b6a3a8458b8dd5156a3ecc65a90a516aa3a5a82dd05b061e3c041878ac716ca289468a8e8d1e9a338c5af8e8b164a2c845ea8a1317ba279c6878c53032e36d45f084af16aa02e48398d351a860a941de8a971bed3c064a88b15173a3a846914d53a0ea37a47458cb697c329845fb8a6d1ba640fc8658d4f0be22a447578fa517d141d632d83c91a1e345c2da907517c23f246b88b8a97c32f847458de920ea196c1e48d0f1a2e16d45c88c971ae22e2a83ad07513ca2f847458de90cb60f246878d170b6a414482f8b7d1ca6354c83a89e517c23a2c6f4865b0792343c68b85b520a2417c6f58e8d1ca62a1c5448fc11a8a3d346718d4f0cb60f246878f010cb60f246878d170b6a2b1461c8d711f9216ec5ac89511a4630545868de1200d3c0605c8d349aa72e4456c8b211646325c5d48d7119f634f45e88cf51aa62c4458b865b0792343c7458de91722325c68b85b51ae233d45b28ac712a23c046914d539b6a2fdc42b8e030f9a254405c8f411a4634d45868d531bd237ac7468b9116ca2d7c32d83c91a1e345c2da8d71192e380c4a88d2302822c3478e86351dea215c7a68ce319da2b1c70790611d42397a6a9d05b1aa6034c72090331b993c067808de5156a397a669cac51872334c6e64cf584822544691507593ca2f847458de90cb60f246878d170b6a414482f907519ea16d47e48d71171533d65c88c970b6a35c45c5505f8cb60f246878fb11f822e445708ae3219b3f845ca4e8f9baa409600a8ca9196a335c0c19024a0eb314c5f08e8b1bd237ac32d83c91a1e345c2da8e5320ea3f247e08d7115d610746a28e8f161a25446914e8f8cb60f246878e531d1637a46f58e8f1af243345e88fc11872345c2da8d711f922a245438a6f14e62b1c5518e8d1e9a338c6a78b5912a2348c60a82411bc23c646ea86b704de2adc1648d7318c6157c3db8c5f017234d487a82a518de350c710905f19e941d67298be11d1637a432d83c91a1e345c2da8b9115b22ea46b88cfb1a7a3a2c6f4865b0792343c68b85b5172235c464b89511a4609045868deb16ca3a347a68ce316be36345638c5316fa41d47458de91722314c0cb905b1d1637a45638b91161a090458b8c15192e33c432d83c91a1e345c2da8d9717e633540bd8fb30d9e32d48528b551da9365e7458de9158e2e445b28b0d048237945e88cff1a62196c1e48d0f1a2e16d48288deb1c1e375455b8ab505923ecc6b986cf06da337c2af82ad196610c44fc80b91a6a365c6d28c6f1a861274713810108d61e5c7798ee31e8233d416d882718d141d66da8e0302823c7477a863520ea380c3e68f4117ee2f441208b0d182a3a2c6f48b9116ca2b1c629865b0792343c1b28ea11baa2adc55a80b91a6a2d546a990e521ea2cdc7b15075a0b633b470790611d4237526a2ca89150e3a345978b5d1a89433625b80b91a692cde60c8f189aa731bc26e82db104e354a750cc1517222d945938b2113b200546598cb51d423ed45ab8c190f6e2cdc6684ea1802a32d43638da30ff6335c0c180b9200136965b282a51bee382c5ab8da49bcb30cc58b8c150d8e00547da8cb51b461fec7b14e0f896e02e48005061989a0b246b9855f055a418447a86551c1e04e46a74be197c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b1c67c908d1b023d2c67f8b2516422b7c56c8c7f1886104458a866516aa39245aa8665162a10445638adf15b221dc24281151b8e33647898f3f155e2bb482d82830fce399a724ce49183a3094610900515ea1f9c79d810f0d9a399c82d8dfb155f398c5578bae9c9f34c46ff8cf9211a36045b48f4b1d0e33fc5b18b5f164a2c845718ae11da22e5460886cf0a4e3f8443b8de31a0633ec62f8d710b6a355c86790831886392460e88e91a022c3446e8f5d168a393a82dc411162a19945aa905b1c9d433e8008c070f5640d25e5c1a520692da667c8b97211938360b2903e973f40044bb8b6316be29848354ca5964e2c8456387b69d0f12dc5928b2115c62b8474385bb054a3292743cc1110ee0a946814de399322b7c56c9084a00334c45b18b5f1b1a33fa652d08d1b0233e465282dd1e9532965928b21194a340a82eca5f05be2fc2710cb531ced2b467938d5d15a2340a6efcb851bbd3d6e64c8c8b19e23d4282bd057209542a66c28d2f0b853f4665b8d611fa1409e4f98ccf172a3f846b08ca09a630eec6988b2f1bd6409c8468f4b1b0134c66f59027211a34c46c04fc795be367c56c8fe29a2b26f46cfcdff1b3d37ae6f58de91d1634547e390a893db27ac4f3899f13da3d6a829c9f3199e354a6a6cf570169434616e84cf21a2060c6a64d79944628a47dbcfb71f5d322e6618d171b6938f671e88a91c6d3c065948c92a05b32a48164d3f892240a2850ca832141396e2788e5b1b622d6c69f4e8f9b6230246448e5b084a428a606cc0d214543b62af8907190243b457a50cb94c2432c6744fcf896e2b1c8038af11ba943b686f8e2921da3222861ca6b1ba6430c7b94bef97ee25dc5308e031e9e331c48e90a71ba641f286bc85721ad40365f7900c96fb283c468870b1c2934a64c38ed49ca71e246c64e5197f2374c7b980231b0527c6678904e9a0b185c682508da11a2d8c4f88b91145e196c1e48d0f21ba289468b85b51ca235c467d90bb1ca634a46ef847116fa35847e48b611f9e348c05c8e8f1a693f3e4f8908d0cb60f246878b631722254486e4e8d958e12dc7324d29a11a2d8c4f88b910cb60f2468787bd21b9418e5f790629ca7312c4f8865b0792343c8468b631722437468b85b5145628947298c39145e39446b88cfb21762df46b08fc916c21ef44a880b91bbe348c69a8ac51b0e2e2c4f8908d0cb60f246878b63172243745128d170b6a394451787bd1bbe3f246b889511a462c3460a8a2b1ca62b145be8d61017234d46258c3919f642ec6788b6118a634a420e8db514c212dc8338ab71d1a25dc8658cd51e023f3a746d08d13e22df432d83c91a1e2d8c5c890dd1ac23a2c5178a251a2e16d47288d7119f642ec3de8ddf16c228ac7298c39017234d46258ac51f9225446919067059235cc55a8ab7096e2c344fc8deb1d1a322c7d68d790abe414c5378a7301f241747104d87961a419c8038ab52049414e6a182a520a6335c0c18d86a0a732d48528fd293e342344f88de91d1627cc6679053146a40046c58fe11ac2267c6f18e8714422e7c74050019bd23a2c829908d211235844f98ccf1fc22e544f287bd1bbe11c48548b6112a202e482f8e8f20013f0e6608dbe9d1f2c342dd8ac7096e3a3c8338dd50ff6308c4ec81c31f86009c7064b1d9866417e6618f54a0a737a47458d61213e414c4fb89f9189642346f48e8b196e35847e8908913ca417c6ef8ac5187227cc6678fe1172a42a45478b611916254405c8b1d2002305458684b720ce2ad45b48de91d1627cc66790891fc22e5465b8d611fa230e4562906705922f2c55a8ab71bee375c8678a61180212dc58690a914262f744f389e518a6107483a8141060e12bc7918ef31d7e36cc1528efb215234546c18a8314b2292c7e98fcf19ae33a40c18519211e2f0a5b4d0071a162da27e9cc150d9e337c76a843116ae3f4c7054ebf9dc63afc7fbc4251fed419e25b8b0d182a3a3c6ea87fb20cd417e3de9052a11b423482f8e8b1b6e37a282fd05f15b62b748468d8b1fc23584650508da0be2b6c56e8adf1916196c1e48d0f13ca345c2da908d1d1637a45be905117223f845ca87bd1bbe35144bb829519c62a246468fc9150e29bc53984b713f2312c56384711a1e345c2da8d71171633c46f48deb12a2348c5868de51a6e37546da8c890d8e276400a8a6117ee3c146518cb51a923f3c66a90cb20c607d45e28bbf1e99338e05c8d349e9b3fec6a14d4595122a1c7458de91bd63a346878d451e9a338c6a78de1189611c42da8d711f9212dc69b89511a45378605c8d349a6f2d6461d8ac7182a2c348748dd49feb1f54576508d9ac2427c82f8d611986423456e8adb21123f845ca8ff514c2297c6eb8d371ea93fd6846905f1ac23fd46618b7d1bd2322c4a88f551bc22b7456d90891fc22e541208b0d182a2b1c6b08cc319e22f5423890a91a2a284c51a84b71baa1b1c4ec8015152e3c146518cb51a923f3c6748de51bae2fbc1cd8f351ff636cc3a390032125378605c8ba29a6f09045868c15158e11c40958d37159a397c3fd8b4916ae3cbc00a5093a1263db279ad0031eda25dc2578d8d1dce254c5e24de588e22c341208ac7096e37544ec8c15162e35fc6f24bc59e6a2f1254bcc3b16b243a24fac08112a63aba6bccf351a6235e27fad05f1ac22b4c8278cc319e1) (ReplayFast.packedGroup 6 0x31bc8168cfb1bc627b46668d8b219e420c5cb8b1515c640b467d8de313da2b846668b951c922d9456f8ad9048233cc22090671ab6337c65a810f05e200546e68a051bee05d4733506799e633e48468ca515c640b467d8de313da2b846668b9504822c545b28cd119ae306455a8ac720cd2e5e6918b9717fa40041b78b6316be301c16f8e551c3e2a646468c89152627e47c64cf399f242346798ca59b0209947a54cf396aa33e4846902d19f62b8c6f189ed15c233345ca8241162a36042e18cf319f242346c08b291e9533ce6778f4b0ff6335c3678cb3219e2b8c8168cfb1bc627b45708ccd172a19946798c5f1949433e67c908d172e42348168e491a6233e46c08f4b162a2b8c67d8de313da2b846668b9519fe325c8678ae31bc627b45708ccd12a2362a867cd23048230dc3fd8f630d9e356c66f8cb51d9a32cc08782f1002a433c83b8d3119f236047a5841118fe33fc3708bb4a0ef29e461e8665162a2c9c5908dcd197a051483b50cf84822c543fd8c371ec632d400a8cdf05e2356c087841118fe127c5dacb1515be2b643328b55173a2bb457a8e6699bb065c7004a7d981e29f441681191f1940b66988d710b6a392467c908d19fe170c5b18b5f15c62b848168f2d016a19945aa8ca519ba3d245da86e1219e420a5dad08d19f2170c66e8f49158e19945708ae3205a3cb405a8b55194a2ed418f8ed10afe27646b885b51a2e39248008d39172e317c58a8a7915023f5c61e8c7702de2bb40ba8bae99bb34c45708ae3205a3cb405a866516aa329462f8b951fc23b442bf8b151ae216d468b8cff20020a545b18b5f19ba34c46cf8dff16aa378c8468cff1b0240045b18b5f15be2b6463f8d5f15da2bd48058bef1a49337684190cf1a722f4c81b50cf98be392467c908d0b8601d40ab8cef219e355a816c665211a33e42e1902d1e92267c6b885b51a2e39246379001052a33746a68cef1ffa34e42c580b91aad3ff61bd8bd9093a303c6be4d4d9a6237fc8468d8119f235c42da8d170b8640b47a48cdd1abe2d54563899f162a39246378cff2002241c14a8b6316be2b7c56c8c171882353430880751aae34e42038bd9093a10846258c6b191232346ac8c53173a3ff47da8d01162e3a248054d4d9a9a329266ecd31133e33e48468cff1b02400414a8b6316be420c6b58d3919ba2ca47a54cdd9a622d8c5af8cf9211a33fc8418b55133e360480085c319de301c1bd90351e9633cc63b82a50b760b746528cdd1c15357e67c8d5ea05b34c458a8cf91ae216d468b8e49211a33fc5b18b5f158e2d54816899f1c92127c05c8d56a05b420c8168d3116c62d7c67f9083133e35c42da8d171a1e3924637900106de0a540cb900b17f2416c26e83bd1a3e34e45ec8c09002235f42128c89191a06046fd505b933e02e46ab502d955e40b44ec8c81131e32cc8058ca517f2317c82d8d0f18de40041b78b6316be13741de8d1f1a7230248508e1d19121944646505b99e62e5a6fdc6511c39357e2088f4aa05b2c8c590902d155d39263328d311c9233e48468cff1b0240046af8b6316be2e5c7a58a811bf631dc397841120b6420a6fdcd31211a33e42e18dfb1e9236047a58b97162a392467f8b2516462b7c56c8c21167e2cf40638ac716aa30945b48e4f021e023c5768e3f1c82267c2dd8e37086232a45578c531cce400414a8d5f1d162d8c5af8af51ad6350c6a88d1f0d2a43b2720cae315c23b4417e8c4b1c6d30965aa8a791c922b8c5708c251c9229e45aa8e410afe357c4cf8dad158e2c544ec8aaf0ac62d5456f8ad915da0cac7334c259e5a2ed405a831f1849308667c908d172e30848468cf91b023d2c58a8e4f16aa36fa610cb5514f22c547248dbf0afe3b346598c3d1949416e6038f8d1796275482d4dad9b5a33ca720cecd1966309661e8ca49c9f2b8c5708e4e9bf733e48468d811e962c545718ae11bf61cbc5aa8c251a622c8c5908cf9211a36047a58dfb0e5e2da42cf8e6f1902023c58a8e41032e314c5cb8b6316be33fc6109083180e2a04724900106de357c7458b25167e2d0459e8e3f168a0b7c5fe8f8d1c6639544ea863b1a3e350a5a2cd311bfe2b1c58a8cff192e2d945718ae1168a402c5cf8d2521ca3a0a5a2cb15192e2d945718ae119f643946914c259b7e393e17888831e2e352472750e59bc619bc66b89ed199a43945ca4dfb99f242345cb8b151b023d2c6108e491abe2b8c5708dfb1a622a0467f900116c62d7c5918b211a2e355c69c88fd1fae31dc3d58c25210537ee2da8d7119f6378c4f68ccd172a362c6d68cf298432c8c5908411184b1f9c737859f044233646898e73167a370a82dcd391a6935ae5ec8011206d340e05c8d34a06f302442e90369d0f30dc6d74b6995c62b846998c111c9f16ec16e8e369c83034c5918b2115c62b84720859f1b8e30442dd8dcc9c9339247278ac716d23a1c5938b25164219945aa8cf318be340c6b587b699e734c45b18b5f19fe420c603900119e631dc81a4cf39a622d543328b1516c62d7c67c908d19fe420c6038ac71b023d2c8008cf3192e416c58a8c0719f242346c08f4b2002325c1788cdf219e40d46ab82df0b6a35c469187fb0482335a82dcdbf168240d43d582df1aae16d46b88d23171630541208cd70d9e32d400a90a5155e3b546298b17173e36d2724cd311c9e)) (q (ReplayFast.packedGroup 6 0x2884511821ca137081c17a8d8499e740c456990d9174e3d4c7f68e850e16412a6ffc665189637fc6798a8b185233ec84d8cff1e2205345328bdb21b2314c58d8b1910ae3d3c85e90b717f631dc705843119522e7284dcc2919f643645d3891d2136331a679cb331aee34bc6b48c4b21b2314c67990db210240ec5c38ac7173a27646598ca716d63f6a679cdff19e62fd46bb8d6912ee2ccc6978c4b1e56281c6f58b331aee34bc5038a85192230fc6d34deba0763eec6f58d2b1a493cae6798b15166635dc6978d911ad237fc62590d918a62cc45968b8721162b1c5aa8b9d13b200540e18cb31e56341c6538aed18e2349c64f8c6f174229945fa836f12ee06047b78a9f1b912e8664690a91741281e5328bf514922ccc6bb8d2f1b2235a46008c8d174236ac63b8a0715262a4483d4a07a1b235dc5998d2f1b2232345d08d6918a62cc45968ac7173a27646598ca718e22a0c7608c0b192633ba83dd07b140e280c759507b9aee35a4524907b029a27fc5988b2d043a27e47c68c9319dd36ae86c8c531b832c545aa8dc099e737fc6808c289bff312c6e88dff18962e9c5998cf3189636aa679caa9178e35dc6978d71194233ec6da8f5319e6378c0fd8e7f20b233ec6e88bb7171541665c38e85162a2f241e48d0f21b2314c5568aa716aa2e740e18d0715da0e5482c8d349bff348c6d5900a9cff2ccc6bb8d2f1ad2436462990db207642045c390df19222b1c5ce8b6b13b232cc83c50819b221e243899080976f297c6bb8d69029a2cc45968bfd211627fc6498d8519de2e5e5408b969b572c5c58a90d918a62ccc5638b55173a43a40e18c1b195a38046d5816b16cd2f6e83f8bdb084212645db8d85172233ec6f48e8b03f616d46b84deba1b232ac5d350a9980a2a0c0118ec095df220c66c8d130b3e2bbc6e15005987e2d4c802508b96622cb416f903c9b0b33cc6f1821c992f325c6c28c93165e422c8544d9f992e42a27f4cd9f1fd13f8e6cf8fe297872f0c6f54d1d992e28ac1598d1c9f5b325c32d8d1d20363d225c4cc97171134c67d68d309a2b345473f4ae5992e2b92749cc971d253d3e6cf8f4e9a0337fc6804b67992e2d9a74ecc971d393a7e64b8e9e9e1b325c7864edb992e3b6a74acc971d2933ae68a8cea9da7325c7694ae1992e3612741cdff1d0534966ff8d2499ff33fc6984b91992e2e426c7cc971b1d2f2664b8bc895c7325c2714de3974e28845138fae99e72e9c5118a291f5d32ae12282b31f5d2c860b58d8c95eb34c457a8cfe95bf43645d3808101e63eba614d0d9174e247442b8faea0f7285c50d8eb893f72e9c86c8165010203cc80589fa951737fc5d38c991ba2348c6808a8b20f63f1284dd09b1852425286bcd9f21b2435c5d34fdd93aa3f7264bcc4b192e43646298adf20622c845638ca719562e7264bcc9719e616d46b88cfb1bc6377c57189ed15c233343de8d8a99e733cc64b908d1b0233e47e38ae315c2419c6ef902d1bc6279c67d8df3172a37dc6ab8feb196a3d2c5838ad920162c2c58b87fb182a429474b898702ce434256ccd9f1bfe34c464b906715be2b646ef8de319fe40045b18b5f17de3492583cb07160a2c0457e8cf91bee355c5718fc715c2325c833902d13ce37cc5ca908d1b023d2c16e8feb189633cc5b28673116e3f4a7ebc61117493fae6988d9f1bfe2b7c56c8c9720ce377c6f18cfb19e633fc8008b6316be3fac619900b17de34927f5cd311bfe367c56f8ad9192e419c6ef8feb15c63f1c570902d13ce37cc5ca8de319f633cc67f900116c62d7c6688b0b1a4a2fbc8054feb99f237dc6ab8cf3211a36040c18f4a9bef325c83380b920592ee661b8c411771419e8468cf90b86419c7a488b519f242346798df719f6170c8338f491fd63f5c6408d5f176a095c8358ca5161e345c80086f5164e2c8c5718ae1141e23448758e671c2a2e346ab8c4d189601a47348f5f022e3b443674d5fa00225dc5f58c332016134c7b9506b9bfe34946fb4fd79a6233cc5878feb211a33e42e190671e9237dc67d8cff200225dc5b18b5f1fae402c83884d31ee62fac5da888320d53f5e6798b0f18662ed44418e67140a355a83bcb551ce141ae7338a051aad3fae6ff8df714c63492833cdf719f633cc67c908d20ce3fac52d8a69201632945aa87d518662bb45da88829fd734c48338feb1bee33ec6798cff200225dc5b18b5f20d633cc587906718662ed44418e67140a355a835d00b20d630dc5da822120ee2c8c5908971093e39ba83bce671aad3fd65aa8ff49ccf33e48468cf3194a2c3c5718ae10ca6267c6258ed11ccd2ed667c908d19e632945878ae315c232d46688f2c9ccf1b3c7af50679a623fac6fb8cfb19fe40044bb8b6316be263c3f3906720153fae6cf8df719f633cc5718ae115be2b646298feb18a637dc67d8b231642399c5aa8bb519f242346798ca5161e3364576898f20ed2ed62cf8e6d131e41da7f5c99f1b163b447f086bf1fd6402c585898f1b5141de2df900a9ccf227c3298d569bef2b8c6f189ed15c233343de8d8a99e737fc6798d011bc6325c6ef8ae31bc627b45708ccd0f7a362a833ca6920d533ce4a88c970e8a40b25cbcc0705be0dec7c64bf194be2fc2867cc4116a24012816cfc715c62b844cf8e499f56362a64bcd3119f2423467f8c9716c62d7c5718ae11c92) (ReplayFast.packedGroup 6 0x32ac8374b299d6e35945948d2e9f833f140a68d6519323d446988eb71b3e0f246878ded0f9a3ebc68b85b51ae2215c7e08b8aa1b33f146b28d311d6e367c1e48d0f1af22e126a9cadd15b6354a75bccff16ba2d846c64f899f5e27b25e1cbc3211a3f1421089e713ca2fd45328a49029a35946f687cd1a623d1444e8c011f12284c75b8a5d15062a0486c8d831bfe2d746e983c9166633fc6298d0f19de31147ac8bf514ca37b43e688571ba53d66751824507de3d246258e4d08b23e0c7c08ca91eb22e7469a90891bbd29fe81e901f9666407c6974eff97aa3bb25e1c14d1a622f0c67f90af09e232244f389e514ca3d146f68eff14fe2a546dd8ded0f9a380a6ddcea317aa28446dd8eae94ff302c53f89e713ca2fd45328ded0f9a05346988f451ede3b1c43385f11d453bfe7908ebc9b771a1c6dd50af96b6359c67f4bc397ea29946f687cd1ba604146ddc9e713ca37b43e6814d1a623d146dd891d1d45421e16e8ac90e5e2d540a58b15175e334c00a8325210d27ee39784cf0ff62c3c5028cc119ad2a1e54390df1aca367a53aca6f14ea1352553cc9720fb2a1c544907c9e972d4c0b58b1315d93fe6366800d060a30d45898e011ed638c4579879f1ecd3b3e7678cb3169a1eda725c8770542392a6c0cd81165e3fe45c38fbf1b3d318e3a38bd71af92b0e7418d23197e402a6dec2a51b792e0e19980c71ce943066e18e2f08f230748604f59901a18447ac4fe19bbe3f8417a8207170537be7e28d7119f642144f68b851bbe0bd41038deea19328ac8644ff7950e3fda868c7fb161643427dacc171f6937f66278c7b1bf934566c4899f1a293e8e60381a51f45418e530906293eb28545e789f4a1ab362486a50bb945e42ea7c8ca4b1f213e9650d8fa49f33286c7cc4b4d969a2b0c6314c6994e631a25e6ca73179934be6c08d2f1e952cce69785c2959b2c445664aef857a2bba802c7132009433e27c90cea08b2c4c8224dc5961a37126e0c6651b8132765868c9ca00f2b1c8034cdd96223372875ca0f21d528165878a049fb32a0c7ec500d94c24032606c425181936a65858da8a0e7285483950d38e26434a7d9cb0b1f653f7e5c28fde9f632e147d84f018f12256c2b08e7519b6370a7a7ce851e9e33aa842d08519312e265708f01171140f68468b2b165e40f2598cae10b86324c6488b2f1a5d43662788c8919fd37fe2788d311aa940c65d5904f1ae2348a5d5ca1f1ae2348c6cc4d819b0242367e2908c955b27446898e2e997f2fe40c08d2a9e9f2b4c7a74fc59f8a32fc61d8c19155a2d545d59031158e37fc58690d918a62cc45998aa713f62f0c6258b9d215e36e436389d9002a070c6548eff175a32cc7948d0718aa249c2488dab20f239dc6e881df0a862ddc73d857116362c7c38b86b31cad32fe5568b55175640c45638dff161a305486c8c5316362ccc58f8fc513f62f0c65f8f1921d23a7c13787170d660bc45d78e63124e124483c866f15ee39dc5768dd10a862ddc0ef8e579cae39ea5e1cbc320762be27e2caad206243646298fc5155230a467d909113f62f0a554caad20624364629900b155233ec56f8c849f8b2ab47e28cfb21ae402a556d0311bfe2c3486c8c53155a2aac7f48dff20622c3486c8c5321ce28dc6d44fe99fd237fc6198b1716aa2eac8188ac7161a305486c8c5318562c5c5aa9031158e37fc5868c1521d130ae6158e629fd33f147f48cfb1786263c6d48ed30d7d31ae2128c6a97571994818d03119f62eaa818d03119762f0e5988bc2a0632d546ff8b0f2062305486c8c5316621f54825900b162e263c6d4800d195a336479c8f3b113239dc1da8e6d201204947b2504ba1b224748188ad321b233ac2df904a97872f0c81d8dca95f333ec57c4f9b94963e6a57ccc29155130ae79d8af918553fa686c8fe9174d35de5fc8f6ea16b2f7c85a4c85a12240ea6ffcdff190a35dc83f904b151640c45568aa7040e0bd46c28cfb216e42f47404c859bfe40c464290c51bfe410c65d903aa18b41fc54590c5209633ec3de82071b0932ee8188ad321b22ab465d8aa717b5410e5998d2f21b637fc8218f11212a35a45e483c916622cb484d8d710b6a07ec7458f0b077a350c7ee8c9319dd3c2e7888dff1e15410e6808baa9e1740c486c8c531666227c785904308b2167c69f8e9ca13737fc67d8f531d0a426c8254dd1a1b2314c59984b11c8a390c24884591d3d3c467888dff17920f246878dd11a6a07ec2da90571ae233ec84d8d22a12b3c446ff8bc90792343c6e89095172242546ff8dd11bd23a2c0fd85b520ae35c467d8d2305ea36125c8cd3503f616d482b8d7119f6348c17a8d849bd332146ff8de917223f6c5fd8d71194e40ec67989e91a022f1c8458af49fb732146f48b9118ee2ccc6978dff20622b4c86c8aad19762a9c5d58d0121162e1c7ed903121b2314c58d8b33163225c424f8e3520721f142cf868f0d9a39146e1857b09223c345c78c3f186238ba7edcbdb2075329e59990db1a5d2fee5998d2f1bfe33ec67990db20752f6e04088b517b527a68188ad321b22ab465d8aa709a609145ed50959bfe42546808baaa12b27ac4f4909497b733ac7d54f119bfe2eac680903115a62ab465d8aa71e2237fc5d585ef1a013c467d58ceb110a3c425d5d03115a643645d38f531fda3a145d54f118842))) (q (q (ReplayFast.packedGroup 6 0x4222826cfc5209943767e290dc996f3f1465b50b99f8a42e2810cfc52041405e7e29016a0233f148084f2d9f8a3cb27a4cf492119345e7e28d169d333f1474c4da39f8a368a76ccfc51db13cf67e28f3c966b3f1459a4e919f8a3a42677ccef211930467e28c109aaf3f146ab4ed19f8a3b426b0cfc51ac1375e7e28dd69de733c46f68ef29b572d647c94c55998633c469d4dbb9d6e35943978d2e973b1f347a18bf91caa301c7ab4eed9dda38cc4a68f989ca7394c67f4f598f563d5a6ffc759092e3732837c2491a112f366f68fe4981b022c46c8c071ca92b3e16f8f569daf423475b8d65166633fc2788c45187e33bc16f8db09faf2d5c6208fd695972b2c5678ed69a432d5c6248d209beb3f1452083c91a1e345c2da8d7119f63d4c74290d9110a37d264acfc519293bce7a88fe519323ec277bc3ef17513c5e7e28a4f14820f246878d170b6a35c467d8ddf1e8a2a7456b8f169df3099469749ef95ba3eac5ca4a478566377277fcfc513e6333c84490cc992b2b5c56a8f16949f3f1456e8adb1e2d394e3898e52964333fc0468b2093eb1c2c3bf8d3a9e5f2b1c8748aae94833adc520504197aa09148204b89a03e2e2253fca7f2119407e846903d191e407a7abd08d207a35945948b3319dd331e6758cc7110a25445c290d49beb254486a4a419aca34c46cf4f759ea232643de8dde953f1eec3f78f689a7b348c7a88c991a7a3ec48274f1b9442289c5d44d199f8a34045ae900f2062367c68c85b49ca3125c20e8fe49fab3f548464f45a10a377a877cc93191e2b8254ecadb15aa33f667e9084a1e33f146b08ca120a53c865478bc39b1a33fa710cfc50faa2d545ae88bd08b23e0466c8f3d15da2ce47104d3d9a462eac7a88add15b632648664ba99f5e3ec45d48d3d1bdb2b7456d90cc9fff125c20e8ffe9b072a145ae8c909aa7267c7d78d531f623ffa4f6d08d13da05346b28cff1b062a3c6c68b591a623adc5998ded0f9a22745e18f21190243c472d8a9d1e9230fc22c87d51f2643bc2bf8f449e433f148468bc313da05346b28cff1b062a3c6c68f2116b234c475b8d9f0792343c68b85b5166637b43e684f1029222746008e51211a2f0c4f68d83029a3adc6b28b331bda1f3478d8a9f1e923dd45f58be314823f140a68cff151e36343898c3f16b23adc52d8df507e217048698f850afe149c7ab8e711c622cf47974df594b629440a68cff151e36343898c3f1bda1e5c57690050afe31bc7c98c711fe23abc6fa4a419ee211bc6fa8a1514813dd6846814d1d6e35945998a9f1e92360c4f68ded0f9a3dd423789f51be939466d88bf91ca23dd45278a5b08de156c6fa8f9913ea3d2422c88bd0faa2bb42bf8c951f26267c5f68efe992b35c42bf8b8b192929064a98eaa953f053467f8d83151e36343898bc313da2d646f687cd08b21f548698bf70afe3dcc7a2ca5b15d92f0e7e2908d13da3c840a68d6519fe360c6988eb71b3e0f246878d170b6a35c45e18b331e8a22846f687cd09e231dc7db8e5b1b622fe47ba8a9f1c66301c67783451b393af65878d9c9e4337b43e68f211c0637d2790cd831bda1f340828a61123a43ba7dccfb919a1286e7a88fc19932377a7dbceb71aca10446974a178faa39d26facfc5029a35946988eb71b3e0f246878d170b6a35c467d90d9113a3e2477d4ad19a922b442448e349d93267c6a98fb11fc9360e846814d1aca34c444e8d831d6e2ccc4f68ec918162ca46774ec9829a34c444e8d831bda3b245e785f1142a3aba764d08d1f8a05346b28ded0f9a2fdc67f8d31113a360c6b38eb7166643646cf83c9029230047648f491bea3db47ba8a4f1cb6285c77d8fb717a62f444cf90271d16350c3708fc09f6f052450b87d5029a35945aa8eb71e8a3bb47c585191f6e3f140a68d651a623adc6cf83c91e8a177463786e105b62f4c5e88d43133e3a2c8134fb7995634ba4f6cfc5029a43646b28d311d6e367c1e48d0f1e8a215c48e8ea31f6e27b250bca1714363bb27c4ca271f1137d6600814917ee37d462d814d21b234c478d8f21113a3af45ef8eed142e3bec5208a4703ce27bc8468fc5029a3adc6b28b331a6222746c18ec91e9233fc6b38d9f0792343c4f1899f204e3be472d8ef7093e04bc69a4ef7829a35943ea8b551d6e32ac6974ef99f8a42340a68d65146a278c4cf90271d1622745fb8cff1d6e2ccc6988d831d923d246b38bc31b3e0f246878f4511423be477b8ef309e23c846068bcd1a8641bc7e28c6f1aca278c4cf90271d1634c475b8d9f0792343c68b85b519fe13c472687d50a863f046d883f703b234d470281ff1cde167c66c9011140a40c2837c12f1a6a28041de8c6d1f8236c47bc8e1c93df17644f74df5829a43646988f45113a286c7c581e71df5316e5ee8bd11dd93b26541814d19fe3c8483486551d913f063ea8b551d6e35946978cab88223c025e1cbc3195622147ef4cab9f8a42340a68d651a623adc6cf83c91a1e345c2da8d7119f62fd45328b3319fe32ac7e2814d1aca3adc6988d9f0792343c68b85b51ae233ec5fa8a651bda1f347e08c5b123a374a62dcfc5029a35945e1899f193234c475b8d9f0792343c68b85b51ae233ec7e08a1f1a7a408467f8d67092224740a68eb71aca34bc5fa8a6519fe37b43e68f731eda320472d8c5b12b615846fa4cab9e92) (ReplayFast.packedGroup 6 0x3dec7a38c090f9a3d0c0a08bf918022f745ec8be91f32253415d8e1c9e8f435442b819f17a60aec16d4c7b98f62ca472b8f2110ce0c1c7a381411de22fe46b28eb716663d247d28edf1dba298460090d919de2f7c6038e47133e284c1bd8df110ae1ef462d8f99129a14645c9803d1c261c0c6a08e5d09a9391e75b8d65166633bc6038d2f16a633fc7268a410792343c68b85b51ae23bfc69e8e8b1a6a2c3c132897115da15fc5bb8d4313aa2f4c7234fcda15e359c7778fcd1d1e301463889ed15f2284c6388a35060e376452083c9215633fc7268a410792343c7458d351a8636ec4b883bd1dae02ac6b987531102408c6588e729daf0ef44338bf91f4a30044b88dbb1aca33fc7268eb71eae34bc1bd895b1f2a0b7c76b8e7305ba220c66c8d490b3e38dc7378ab116f23cc2855cd611dfe42247e88cc319e242ac4b88d61198633c451a8fd121123bfc75b8b5512a21ef482f8ddf161e133c7288cd2a1572e8c6a18c130faa07445648c511bbe2c5472890ab155d27b64338f1d17f229844f68a410792343c68b85b51ae233ec7a98e8521b2267c87890d51d160b946a18cb71f4a3d646e88f56996f34d465b8cff1c9a25c41de8a0519b2167c7218e6f18e6067c6298eb0996f34f44ff82df1ead42e66bb84f11aca33fc6d88eb716663d247d28ee11dc6317486c8d311dd628cc85c8f211cae32dc51d87cd1e8605045fc8fa51eae0b7c6f64a3b94762fb46228b6d19de3e0c50a8f1d17aa24747554f83933e3e0c4ea8c6317ae42c251dccb71e423c7422c8a3aa17333fc69890af1dde17c47e64ab39ca22b145d74ba5974a2aca739ce73160239d26b6ca051a1a35b276bc9711e3a050467f8e4d14820f246878d170b6a35c469e8a0519b2167c7218e6f18a631cc62d8eb10a323e62776cbf91f4a29844f68c0114820f246878d170b6a35c467d8f531d0a43645248f5705be301c4ff8eed13ee4352723cee11dc635f4858c4f318d239f251ccb5319fe39347318a3894772d4c67f8e4d1f2615fc51d90b114732c3c7104a3b942a29041e48d0f1a2e16d46b88d3d1a46267c5ea90031d5532de65b8c071ead32de67f8e4d1e422d4c638874718ba28cc72b8f8315462a9465b899f17ba28ec51c81050f9a3d0c1838dd91e4605045fc8fa5180229041e48d0f17d23bb47cc8c77129a38746378e471aca33fc7268a4107923adc76b8c471a8634bc7458ba31ac227ec82f4e479f261bb42bf8a1718f23b2c6398e471cde125c4b886f11a6a2e8c6b990eb217142c63ea8e62996f28cc52083c9196e2b948588e8a9f072d4c67f8e4d14820f246878eff1d1634d46a18dbb12e20ef45bb8c470ac61bb42bf8f831c862bb45278b151cb135de2788cff1b622fe47d28a6121b234c46bb8cbf1ee6219c7778eeb1506301451c8ee89d0f3a1c78bca41079233fc2788bed188630fc6a18c89084a3ba2743cc371552127c71786cd000e3a1c6ad8f170cde2c347af4aa999fe0af41248d8c9f4b3e947298fb714820f246878d170b6a35c467d8aa91852321c43389511aa5321e6148bf5190e2aa42578a611eda35dc7b78e031d6e35945998cff20d23d246298a410792343c68b85b51ae233ec6a98faf1a762ea42108cf1154a330c66a8d61186234d44b8849f16aa424458a8fe09f4b29041e48d0f1a2e16d46b88cfb15523e242578a61180233fc86c8d3109e236c472d8d7717f232fc8068867215e354c7528c8917ba3e9460289f717d1424667f900515da2bbc6c64c29990e29041e48d0f1a2e16d46b88cfb155212bc7018d531a762ea46788d230172330c66a8c2f161e33446b08cdf1a6a0bc45024d47883a377a6bbccff09e236c472d8d76990f29041e48d0f1a2e16d46b88cfb15523e246fa84af1996314c75b8d651666418c7a48cff201a396c5548a410792343c68b85b51ae233ec70185bf20063ebc5d48d231bbe30dc5878cd104821d646434aa9895e2aa448e8cca95532aa45308d47144237d26a3c91d17ee359467f8e5b1a8e3adc59990691e9231fc6408a150b961cac2578c0114820f246878d170b6a35c46e98b9b0be22a44614899f1a7a30dc5878bcf21b228846b28a410792343c68b85b51ae233ec7a98e85142a30a486a8eb716663aa47558f991e3e2f7c677909118de27f2848c7d5219d30a65ee8bd51d523abc7cc8be8955312bc48e8aa89e4b428c7d08f249553298467f84f11ee63dc47ec8105215e32227e5cd3112a609147e54af98a3a13c467f8af7215e32246028a831eb2385c7ab503b89e233fc57b90af191230145418f59135e19547628e171ead2bde7ac8af70de637447ab4af795ee3d641fb8bff15312bde6038f569cc70d145878aec9caf3d5c0d28c071eb22a047ca86f317fe0fdc54c4b1f9eba3ea6367836d19be0bc47cdc265161e30545768f9b1f5137465408dd0963730cc5878b53068a311466886cf1f260c945d24ef394820f246878c8b1eb63bca54cce551532387a5bbcc4710a23e4a6e8cc07034a3e526f6ca6d1bda3d5c6038bcf1dd941e6603837b1f2937b65ef8f56a04b436469880f32049423652083c91a1e30d461b8c8b1ea940960408efa9d0f1b346ad8eb71aca3a1c6974fc59f8a40926bccfc51af13f467e28fd0a04f3f148134d879f8a361a7adcfc51eb5322e7e28c8aa1eb3f1487a50899f8a)) (q (ReplayFast.packedGroup 6 0x330c7e58dd71f1230cc6fa8f549f4b1bcc8578e571f1229041e48d0f1d1634d47d28df514713e968578e5714820f246878d3512e236ec67f8e4d16a63e947dc8f4b05e2337c6bd8eea9473307c4b88dbb19fe39345a98fcb14820f246878a3917d633fc7268b53215e29041e48f4b0afe2ddc6a182bb18122a6251ccc8b1eaa28e42bf84591f253bae5898d6519fe43843a187bb1a32312c7af4fb99f9629041e48d0f1de6322c7aa8b0f1f713e967c48df49f1f25c466c8d33142e2cfc71b4dbd9a6636f2580cd611dfe417c5858cd11ab600346d08da90e863f427bbcb011eed304e58885bb18262b1405b8f8f13b2401a85ccd351eaa35846614a3f9c3628fc7124d2d962238027e5cfcb1a5a42e47d28f8921b234c47758f231a5a33fc85c90691f4a34c485190b90566219c51a809b1a5a35dc7298fb719fe41a452083c91a1e345c2da8d7119f63c847f8861716a631bc70c8e0718ce3b2c85c8c671aee3c845478e531f6e31d46b28a4107923adc63c8e731a5e15fc441820321a635246898caf1e0e370c23c8b43198a117c1f5832518ca3f4471a90ac9d973b2c63e8dc30d9a149c66c90d315da2c541f58f44a1473bbc8518c0b1ead3bae7758a15048a2f3c7734fcb99fe42e48348fa51f1243646988a471f963baa696cd771ca63edc67f90b920d231d47d28c5d1f1229041e48d0f1a2e16d46b88cfb21b234c42788c710caa1f8c4a98c891dde3bac5a98c3f1a5a434c0828617146a291c15990c908f615fc2938141060e31bc7178dc31bb2307450f8c7d142638446288c791ce22bfc58a8e2b1efa3d126bbccff217241a47d28f8921b234c42788db11aee2fe45548eeb05663d0485c90d91f123e946988aa91dd60acc67f90691aee05042788db114820f246878d170b6a35c467d8f531d0a4354172819f0116341486490af1dde1f8c5f34a8599fe34c45424f419e46026c3e68f4117a2022c16d90c914861f8c7114a85a15e2f9c7774aa9a1723e9450a8953048a2f3c77350b99f1233fc85c8eb71aca2ccc7a48aa9150a28547d28a410792343c68b85b519fe13c47db8e1320e62f544a8891d1dce31c42f88ff319121bb42bf87f90a4e2d6c5a98c3f1b8638bc50b8b3d186230dc05c8d7517563d542bd8cc31cde376c6b050b99cb642e27f9ccff09e231c42f890d3191141ce7d28eb71aca2ccc7a48a851c2643c450f8e8b1f6e2aa450a8a41079233fc278891d179e41cc7738d430be2310c6448e2f16a62ddc2934e1394820f243708e130dc2127c52083c9123a02e48398ff29c2743c4745891d20e6350a542ceb71aca2ccc7a48fa51f12290467f90d91a623bac5428e5b1c2643647c48a410792343c68b85b51ae233ec7a98e850f7a1b7486a4e139c263c5c05c8ba29e2f384c51a8cff1cb63edc6408a410792343c68b85b51ae233ec2788f171c2633fc72d8c81151a36344a88a351f6e3e948188a1b186e2bbc61b8e8b1f9a1f547a14aefa112377c20e8aee9437286c506503194820f246878d170b6a35c467d8fd11e8a40c47458759186e3f347a14f1799122d4c61f89511e2e3edc51a8c371436283278bce2f0d9a149c66c8d09055e3d14818875914712a167c48eb71aca2ccc7a490b9150a1ef478b8a8521b23e247d28d311dd628d45208ba32122254450d8d47186e2c3c7db8a410792343c67f84f11d1634d44b88e87200a2a0c6444d47a112351c7e85091948243647c48fa51a623bac78b8ba3150a3edc7299091186e2832848cfb71ca63e9452083c91a1e345c2da8d7115de377c64c90891ea225447458d351a4625c458790909c2728d46b28cff1cb632044338fa51dc23b8c7c48a410792343c68b85b51ae233ec7a98e851d6e2ccc86c8d31133e43c486a8a1f1d160b947018857110a067c0a08d3d1c262c3c6398a9b1ace3bbc86790f1133e29041e48d0f1a2e16d46b88cfb1ea63a1456b8ad5202232546c5859f05e23eac3ac841d140a39147728d34a19f3d143ac90cf1f4a3b8c5208ee51745433e7a190cf188633bc6a189d517a63fda7e6cee11dc629041e48cff09e2310c61f8d43191229760088bd91fed286e52083c91a1e345c2da8d712062348c20e8a1a941b29041e48d0f1a2e16d46b889511a463d4464c8ddf189637025d1c3c918de127c37087e91746350c7028bd3104e2fdc701885714192bbe7db8e531aca33fc75b8b150eb240146978d8d12b62bbc73950919d0e29748484f1781722a1686c8f8914820f246878d170b6a35c467d8f531d0a43c486a8a85143e43c474590d91f1229041e48d0f1a2e16d46b88cfb1ea63a1486a899f1f6e394c7d28cff09e2127c78b8e5316a63f3422c8d089f9b394c4cf8b53187e3f344b88f8914820f246878d170b6a35c467d8f530afe28e46638d3c9e2f32245418f17110a38bc69e86cd19b22812542c12f1a693b968788e8b14820f2463786e11a862f4c6354f439f6e394c75b8d651c5e1b3466c8e7312b634ba50fd0d91f1229041e48d0f1a2e16d46b88cfb1ea63a1486a899f186e221469e4fcda0220abc7c04f8994820f246878d170b6a35c467d8a211f1142e685c8a811ead42e66bb83071e4613c46b28cff1b623adc5998f491f4a34c485c8fcd143e1f347a18f4102822fe47d28ee514820f246878d170b6a35c467d8f531d0a43645428eed18f6) (ReplayFast.packedGroup 6 0x2b946be8aa50c1a37645c04effa15e30d47298fb7187e3bfc6b28eb71a5e42bc61f8b5316b62c4c7298fb7167a39c466c8ff89dff38c4366852719b2434c2e08f4aa1e335948578eb70ac234ba58eccff09e22c744a890f0963b2c746448cff151a36346b08cc319e242bc7e58dd7186a2c4c87890891dfe3edc67f89510f7a417c6ef8cd11ab60034870906d150534f68578c351626394c7db8cff001a1b347b58e2f1b8630fc5bd8d8c950702dc7f250af9aca3f2c75b8b3319fe13c46d890af1b1a32245418c051a7a267c567846b14922c04567872b0de634f44cf8bdd09e233fc6d890af191230145418c031f122ffc5e890790caa26bc0458ec71d8638747928be9204a186c16d50799aca3adc59990791e912c066b08dd716262c8482f902f186633445808cdf1e920bc432a89af1c363b146338e171ead41e669e84f119fe36c48578c89133e2b3c2359079189236346ca82bb07ee312c6864d9599fe39342788db1215e322469e899f159e11ac83c8d8d0172312c686842514820f2468784f119fe36c469e899f159e02e469a8bd117fe1ef48578c8908d641e4524872b14262f746028c031f1243646988d7d1216365478f90b31f3d3126745899f14820f246878eb71aca2ccc62f851d00220dec69a8d4319de36ec1de8b5118922e92859d0b318a60b6c75785191d4942ce6dd8fcb14820f246878d170b6a35c45aa8dc11bbe32647ad90b31ea1343652083c91a1e34d46dd8d6519fe39347458eb71a860ef4697895b05ba39cc6868e36a0f329041e48d0f1d6e35945998c671c363d244b880b91a69386e6028a831f1219544d7808b1d86409470d4e179d6e35941bd8d2f1c2e256c63b8e7294932b3c0a484f119fe36c45248f56a05f3adc6b28ef8959f2b3c2788d6519fe36c48578c891a7a267c7708eb7166640bc7a48e4d1b1a29041e48d0f017241e42788d6519fe36c48578c891a7a267c7708eb7166640bc7a48e4d14820f246878ee31d16350c69a8971077a35b46974ee3959e359467f8eb7166613c46d890af191240bc7a48e4d1b1a3f2c6eb8c331df22c0283ccf55198635847458d351a8625c41de8dbb1d6e3594697895b05ba39cc4418c4b1a9238da690c0751a412b3e2788cff1b6242bc6448a831a7a267c56790791ead3b867708ee314b940be541902e9a7b13c467f8db1215e3f2c7798d3d19fe36346198b2116263adc6b28d2f12b609945aa8e7105e2337c6258f5e9a7b29041e48eb71aca2ccc6878d170b6a35c469e8b2919de13c467f90af19122b3c5418a49029243647c48cfb1ea63a1483c888521a929265678bfd14be29242788cff215e32246028a8318063e2452083c91a1e345c2da8d7119f63d4c74290d917e227fc86a89f713f2385c7c58eba9e1f059c5764b819f963bcc5908b13162e3bfc7458a410792343c68b85b51ae233ec67f8f6b21c22e045bf87ef18a639c417882031e1e325478c8caf210a059c56382b51bbe2ecc66490eb1ae542be52083c91a1e42bc72b8f23159e2c7469a8d651d6e34bc7918acf163a3a2c7dc899d18ee2d4c61d8fcb14820f246878b3319fe37d452083c91e462b3c75b8d651a5e31dc6878d170b6a35c468c8b2116263c8c63b8c331f52312c7af4d199a7a348c4cf8f511932312c68c87bd1bbd37d67798c8b1eb633c47aa8c15161e133c3fd8cd71f8a1b3c7d48e4d1e9237d451c8ddf197a3cbc0a28f911da934666b28b1308823d2c1788ca91b9a04ac05b8d189f532d4c61d8fa8963b3f2c6b08dd7163a2c7a784c7fb19ad3ee67918acf18ee35948578e571f9629041e48d0f1d6e2ccc7718fb91e923c2458f8e8b1a6a35dc75b8d6516663c8c78490af1cae29041e48d0f159e2c7c69a8b211b9e3a2c7dc8f491dc631dc8518d4317a640da6bbcef319163d6c4cf8f551ad62c3c6688d4319be34bc16e90f51bea377a6e7ca7b1b9e33ba784cd65215e3adc5998fb91e923b8c7918acf18ee395c52083c91a1e345c2da8d711e122c846198f551a7a330c4cf8d611ad63a2c69a90a31a853c266b290af1d6e2ccc7dc8f491dc63c8c5678c771cae3f2c52083c91a1e3bcc6458f5b1bae267c7aa8e8b1a6a35ac6a18df51bbe11042678b0f16a62d6c75b8c0d19ae0db466f8f0905e243d46df82dd022e3d92606cab51a6d3ee67918acf18ee42bc72b8fcb14820f246878fb91836303452083c91a1e345c2da8d71162630cc7aa8d3d1a46330c4cf8f511ac2326469a89711e96312c3de82f11bbe32a46bb4c0d9de6322c7ad8dd7181a34d27dcccff1c9a3c8c5678c77215e395c5a98a410792343c58f8d3512e23ee47a582f119be35ec7754d77832e3732791cf2315023d5a791d0af1cae29041e48d0f1e462c846bb90f11d1634d46dd8fa51a86428e6238b53029618748514fa59f4a3adc6b28b3318122ca467789d51f2935de7d290791ead428e7a58cd91f013c8e7d28fcb1de6267c83c8f56981b267c6788b53187625c44a887bd1eaa377c5878e511e5d3e966b290af1d6e2ccc3798fa5181a3d226facfcb1de61ef44cf4a3994820f2422080691bbe35cc4fa90ea981b2ffc6068f56963f35945a98c3b1f963adc6b08eff1bae2c4c5908b1e9f4b35945a98c3b1f9633fc75b8e4d1f4a358477f8dd7162628e458f8f891be92c7e82f8d2f0ff6099458f4a399ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x27d46ef8ac71e5e30346298cd71a6229347bf503ba15e427a4fac9f514d234c2764c4f120d2394c6d88b2119023adc6b28b331c9a3d2452083c91a1e052c3328ec90cca052c27890691ca636c45908c811d6e35945998e4d1e9229041e48d0f1a2e16d46b88cfb1ea63a146b08db51a6a40ec7ac86290a3a2e744cf8ef71f553b266508cc31bbe33c44fa8ec917ba30048348e531d6e35945998e4d1e92147481d4c019a6a375c6008bf914d23fbc7b950699d6e35945998e4d1e9229041e48d0f1a2e16d46b890af150a3af481582f116aa33ec7a98e851f1243648348bb91d6e35945998e4d1e922a1452083c91a1e40bc7db90b897732bb473885c107e22e2c6738d9d13c62f3466190d51ac234d428e903b1fce2ee43678e9921a6256c5e14e4d94820f246878d170b6a35c48578a851d7a40ac1788b551c9a1f54576902f1b393ede7db8eb71aca2ccc81d81a5165233ba834d02b05e22d546dd814b15d92a1652083c91a1e345c2da8d7119f63d4c74290af1f1243645c589e312a243527f7c4af1fde34c45424fef895e050485790d91fdd40ae8158a410792343c68b85b51ae242bc5c58bcca05740ac4cf8a410792343c85780b91a6a358484f502ba15e29041e48d0f1a2e16d46b8902b19322e2c7a8502b933e32a481590af02962d5452083c91a1e345c2da8d711bbe2b1c58a85bb1baa362c61c895120d140ae3de899ea0d329041e48d0f1a2e16d46b890af1b3a305478c4d3194263e2486c8d3120d240ac48f854715062f546fc8eab01363c747d34a8395063bec30b846f1c322ec47b8502ba0d230045098bdd215e43648158f711ee611bc5f18eb512a63aa47568f9714b12a0e0a081011f4f38645508f709d6b284c5ee90af1f1243646988efb1d463e9c75a4b81986a1714700503b89e240ec6d84dd997fe022c07982da9b1711c45c58fe493fb35ec80b8e0118a627f27f0cfe11bbd3eae4cf8ddf1c922a747a28fab15ae362a77bcbf914d2425c51e8ef69ac732545278f451ac6425a644cb5d16c232346444dab864a36aa572d0af12ee36445c38cbf191939b62488e6ca0df3eb47df906f166134f65ad8c9099ff2d543328aec977b2ef467f507da0fa33fa553caa719fd430e8618cfea0ab415467f5083a10633fa726ce4d19fd41a68348cfea0e341c467f4d6f9ade33fa644cc8919fd359e6b38cfe9f7b3ef467f4db19b6233fa85fc081217d3e7661f8b5908b23e0284bcbf914d23dca7f8c6171fe21f8c7144c058be2301484b4b7b95923b526c0d00b19f63eba7dfccff1f7e36046498ae09b1b267c7a88c991b193a5e60a8b0b1d2d36e625b8db8a19b3f545978eda999f2c346ce49f393e6333c84490cc9f37337c2188e3a947b3dcc51e8f6e972b1c4c3c48eda9be737cc5ca4eff9ed62bcc7004d8d8f7a377a574c3eb1b5534b605b8d2c987b162c7174bcd9ea232647d88bcc9fc33f8410382f51b1132ce2b082bd1b853ece60a8b11162e3ecc6dc86cf196a22dc7c88e969d9b30e45638b5521d232f2701d0af12ee380a878cb491a5d4236857897714c22fdc48e8ea7152a3dca618cc31021a38c255ecadd15b63042560cac1157a3b527efca41045242147a282bb17fe2f4c3de89fd1fbd3a4e5518aa51d253d2e68783c91712343c1e487e9163a3d2c68783c918de1fa412584dd1a72423467f8bbd15c243c480e4f4b9a1e0f2463787e9049634e467f8bbd15c2324c5978d9f1b2213742328d5713aa3d2c68783c918de1fa412590f11a713d2e80e8c8d19222d4c86d85b51ae236046078a7914820dbc14a897717fe2f4c54c8e0918ee0b7c6388c630faa3d2c178857f19b2337c7668cb31f26167c61e8c1f1cda1edc57f8ae9209e312c7af8d229e973d2c6c68aeca1e333fc5de8ae119262cbc6cf842513aa2f4c704508d99fe2ef45708c93165e367c6c88d8114f229044bb8aa7191a436c7ee8b1d18ee0b7c6ab85b51ae20ad48708b131b1b2c3c7aa8d9d198632fc6da50e18faa2d4c61d8aed1c420bc46138f189de743bc6974bbd97a62ef258eca4117123e8c6c08c9319fe3efc57049e393c63d4464c8ec89c93267c56e8adb1c913f067a88e511f8135565708d55203a32327e5c5e321de33fc6978b5d16c22a9a665d0af12ee332a7b2cc3f16b6170419990d31eca149c59e8e30a15f35948578e531f6e3f2c52083c91a1e345c75b8b1d1de636d48708d8d211a3f2c58e8ef312a2267a846d08d20be33447d48d2ea1c33f2c58e8ef3133e29041e48d0f1eb62c543de8dde9b1b359467f8d8d1f962c747798a410792343c68b8db5215e394c7db8eb721c243c477f8f9b1f962c747798951133d3e6e82f8cd10d9e0db46ad86cd1c62308c6978b551f353bfe7e58b1d1de6267c8578951211943867e58b1d1de6267c85790e112a24232870c2f119be3f2c58e8ef3133e29041e48d0f1a2e36d48578fb719a2254482f4b1d963a3a2c6b290af1ca63edc52083c91d6e2ccc67f84f1162e2c4c61a90e1215e30d46b28b131ca63edc75b800d13a233646898eff16a630fc7388e31167a34ba77fd0af001a33646b28b131ca63edc75b8cff1b1a34bc4ad8b551ce143867b590e115e63bfc6c68c8916f62dfc5aa8e7105e215fc4418cd91f3a344c69e8e3118de2fb46138c4318823b546a18cef157a2b242128bd313aa) (ReplayFast.packedGroup 6 0x3ff469c4ff988422e246dd86410932320c6088d9f1b763bcc82e8b1d179642248298bed1a7a3fe24f9c9f315ba2b6c6f949f39e8a2b5c56a8df2a113302c5e55041979a02e44cf4c559b7633846cf50af9ea232646ef8ac7215d3db62da8d7119f53c063ea8b550fce414c7808dc3154e149c22c90d2a0a736ec2088ef29d3f356c3668cdf1b76359c74f8cb31de53f463898789154d291e6dd8a2b1b3e3eec523509f9eca325a6ebc41116aa2bb473885c112b6434c76d4aad986a10444418cd91a263fe42b08e30970317145568b8099cb1ef44cf50699b7641a25a7cdbb0e5e3bca82ecdbb19c205ac046907d1b3d2c6e1bd903496a32c4c1a28b5116e61b3c6ad8cdf1c0a00341788f6b1ce22dfc58d8edaa0d309947794e0582d6023476d4b038efe2c0a54ccdbb03063bca7d7cddf1c063eba6c4cfb71bb236d2608c99f00c2362460850bf9f7e2b940118d3c9b6336ec7798f9d0ac22a9a6eccdd90f7a377a6ecce03207e24747d74d6199ee1ef46ef4d039a063582815d02b1bb127f681589fc9def3af477b4d639d7a358a7f8cdb11fe128fe6d88a3e947b3af451e4a41a17e2902764cec91531403675e900c9d1738147454c63a0d2318a561cebd158532fe75e8cbe948f3af452350b5a16a2902850d0a114813ff68348ffc9ad741a46b55035a06a29025cbcb9714813f767ee8a409f473e8c5204a7d94fa2902542ca8520b9383675e8e0c98d741a46354bcb97962902831cebd20c543ae6b290eaa1e73af48794ddd9d7a377280ad01514812c0e6b28b02a1bf437c5204a199432290281fcebd207d429e8538a409497292c5a78143053233927c6cf8d14813a9e7538a409a87350c7454d2b9d7a34aa6e9cebd1ba534d669a8d609d733ae45204ec19d8229026f3ca851bcd35666d88d589cfb41a473e49ff950a27fa7b9cebd1ee53dc675e8f709cab3b2472a4f6f9d7a3dba726ce4d09a938ce7648e329afb41a46be4e299b6238a26c0d02b05b538966d88e249c4736c47114bbfa0d22efa70fcec91c3d38767648e1ca17733dc85d4c05948231fc5728d3d00463012813cb4916a23b625d6cd0f171a0f242af8fac9a533e446944b5396922d4c5d649f5899e27d2650d06917ca2f8c6be4fd78d363f5a745ce8b1ac3358465090271b02377a813d0271bae3584813909f083a125c7e84dd79bae02dc0958fd0a13f2fdc75e8a41213e298465090531426409c6298f6d1ba631545ea90411d4e3d242f88b20a04f409c8448d811bbe35844f98fb3204e35848748ebd213e298481389f3211236046ef8d6116ea3f442388a3517a22b1c5098c15161a090472f89d9152e42646488cc3211a27c284cd0991afe330c60c8cf11b8a400c0bd90caa133290475e8ac7161a11c41208e5f1b8e167c60a8a970d8e2fdc51a8bad1666330c678904f2006410484c8f731e9231c4640830f1cd943a64a8905e9f67375c58b8fb312a2417a67ac015196a30545aa8ef919ea43a25bacd61213e2b4c5ba8c39204e42246c08ddf1ac227cc7d9895120bd2dd66eb8e031b32330c6784fb396222b1c60a824118663ecc3fd8ab51cbe1b1c4ec8fb51afe368a6c0cc4f204e35847db509f9ac2427a866d0cd13b12c866448b211665431e75e90c698ab219c62a4b9599c22bb2813c99f204d40ee06985bb1c6d364e5c38d93170e2a3481d90829b2735bc5ae8b3299ef28945158fae9fff36ec6cf8b0f04ca3ffc6dd8d9f18fe33dc6c990f51bbe09946dd8d9f161e2e5463f8faf04ca1fec6dd8d9f161e2a1c6258b311a7a335c7d48ce11b022b946924b959f7e42047f386cf1ab6337c5ca4cf79f5a436c13287fb161e312c66b8cdf05e23fd27ffcfbf21023f9c3678d5b19be2e561788fa91d3a256c5ca50f5a0d23efc68b82650ff62c3c4cf8dbb0482335c66f8d6b163a34e46ab82dd21e9364e75e82650ff636ec6cf8b0f1a7633c466185b51ae233ec7d78ddf0482335c1b68cdf1b263ffc640908119c233dc6da8b7116ea2dbc5e1900d1d36335455c8c2f18b13ffe3fd8265161e16d46b88cfb1f5e377c1208cd71ab600346dd8d9f1a7633c46618fff133e279c4f28aa5154630cc7008d2d02562b8a7ffcdb51786370475e8d7119f6314c7ff8fad1f7640fa4faccd71576382a67bcd3b19e2330c2da8db51ae22b945e1cb8b1a7536ee5ae8b61154d425e75e84d3212d40ee5b08b3296f730e47c88b5516f52c866c889e39a7a32325cacb55172a39c286ccae11ae233ec8074ed195ae2b547684a759c9a29d26b3cc3f049238ba57bcc57190622146804f899a722f647c44fb799421ef46ef4f89a0d2343c69c83c9181e2b845378d7c9d930dbc5204db1920e2902729c607148141a614a8a409c9b111c5204ebd92ee2902542c14d148140ae1148a409acb1bd45204eb79b522bcc7b550af9ea22f347e08c99155e377a520ca410792343c68b85b51ae242bc75b8d65166613c45aa902b05e22a1475e8e4d1e9241a47298db11d923e247db8af71b7e2dc46b34f8994820f246878d170b6a35c467d8f531d0a3e2486c89e314820f246878d170b6a35c48578b8a93c7278c86a8ec920d22c847298eb71aca2ccc7268f4914820f246878d170b6a35c48578a851d7a40ac4aa82f116aa3d445e68c99207635846da8d351b7636fc6ce8b71182a133c6b38bc319ee)) (q (ReplayFast.packedGroup 6 0x16d46b88cfb1ea52f967b98f7117ca2f8c0828b21017a3a9c52b8ec0a1473a148518d710b6a345c68783c914823eb2851ccfb1ea5315668783c91b7631545438d6b1eca2cc469c8c7721453d4667e8dde9fcb23645904f9b9f363d7a7bacd7f1e7933c66788bcd979a267c7ba8fe51ea229048274fe598963f925eacac70cca2aba7f2cbcd1ea23f942388bd502562c446e686c7038632b47028bbb1c021fbc5664dcd933e37346ff84411f5a34446814e0593b22f544c78e05165e3f52566cc1b16a62b327a8cf5117aa32645198d3b1b8e2f343de899e9b8f377c6e38ac519023f245ea8ce116662cbc6494fc99f9234b45e6899f17a203cc8158a431c521f8c7114d2d931e3d22562c665158a2f5405b8b11179a2abc4ec81c3195a34b460d8b7a9cc303cc7304fc99f922b841e48d0f179a267c05c8d3517aa0aec0458d431e9203b46094dc7958a2f5405b8af51b8e2f5456280b716222f344cf8c1b186a3efc1e48d0f210e2f545888b7b13b1421e55784411a05371e696800d1b8e2f545888bcd0cca2aba5eacbd5210e2f344cf80b91aae16d46b889511b3a2f547a88c99179a267c3de8ddf0cca421c05c8d570b6a35c44a88ccf158e312c55b8d0f079236ec60a90691de61fec66b86cf196a2dec00a8d8b1ba92f567e48ab71a1e0f245708bd5210e40ec6ab8db515ce3eb46dd8d9f179a267c62587bd12a23edc7e0905f1b763bcc86d82651b8140ee5e680b9133d2b9e7e48ab71a1e0f245708bd5210e2f344cf80b91aae36d45738fc9156e343c1e48ae11ea2290469d80f31cc2364c64c8bcd19ca377c8278dbb1b3e312c5868c151a1e0f2487787fb11ba335c5bd86ce95cf254482f4e65950a2e22843cf511932421c6ef8bcd0f7a267a843cbcd156e343c1e48dbb1de62e247e48ae11b3e267c2dd90871fca413c2388a411f5a125c0698e65002a352457382dd133e178c7fe903a95cf364c6038b1b18ee436c6e05087956e343c1e48b891b763bcc5628a331a76421c6298aeb15ce39447d68bcd0b760b747e48d0f07922b846dd899f1cc2364c2f18ffd1fe2320425b8e37018a34cc79f8dc30ac22d9c5ac90469fe32f344cf8fc91a1e0f245708e611b263ff42f182dd1f9e2c845988ff116b203e469c85bb096e38f41528d8f18863f2c15284eb022e36f47254d8f9d9e0bf27e7ca81181619547604e619b762a1c0458b2111b23fc2843cab71a1e0f246dd8ef3179a16ec8434ffd9a1e0f24637849f0b163ff2732ce6515fe3982569cce51bbd3d966038b1a956f3f2455b8ae107923d947a88c99179a267c5528aa3017234d42678ad31e92227c7e78bcd133e3d4405c8d35156e2b4c7a4889f1eca32645648d8f18722f342678e51161a2acc6c389d89b1f1ef46ef4fcf9fca1ef46ef8fc1161a2b1c2388fcf1b1e1b1c4ec80151e0a328c6c38cb51ff630646688d4318ee009c7ee8cee95a73d945e6899f1ea202e469a84cf17a23f2455b8ae11a2e16d464c8ad31b323f940798c39159230745e687bd133d30766ef84b7193a307460f8beb185e36041e48c6f135603e47458d430f520a9448c8e391a66392a6c0cd810a3233a466a8db51c06339a55bcbcd133e2adc5e6899f1ea232647508f65179a133c7c4889f189e394458690af1b721fec6494db9958e2c346dc8c191f893a863de8dde956f02e469a4d87961a133c60a8d7f1b0d3e267c48bcd133e3d4464c8ab71eca2b4c7f28ac91872366468b85b5179a267c5e880b91a6a32746178c371b2640ac28c8cd519d2339c5ea8db4956f1ef46ef4c9d896e2c341208c15193a2adc55a8f630d9e0db466f8f911afe10c476a8b570ce63a846d14c9d896e2c341208c151baa32744ec81c31f6a1fec6bf8b3495a72b4c520904e9f133d947c48a971b1a2f3254bcfe5161a2f34120899f017234d454b8ab5219a30545bd50cd8d9e335c0c18fd4952f2c3460a8ecc9f8b30544ec8d7f1f893e267c48bcd161a090460a899f158e02e469a8fcf152e43345b08fc50ff63f527c4cbcd1eea267a5eacbd51c0636627b2cbcd1eca3e244cf8d170b6a35c458489511b393e265e6899f1a2e3e246da895120bd3e267b28f89179a267c7a88c9918d6377c7e08e8d017234d2746cac7179a11c4569904f146a2a945518fc90b763a346c786c713b23c146518ffb200628648538d4307922cc445e8b4f1bf931ae5e687bd133d3e267a88c99179a267c44f830f1a6a194c6ef4b0995a6413c5208bcd133e3d245ea8db512a2417a5eacbcd133e2b4c8278bd5142228d45fb900314c242346e98b20982f305c5ab8b089eab36ec6cf4f659b32345c2da8d711eca3d546458e031b393d965e68951133d41067fc906920ba36ec7798c3316262d548208c3316260bc466f8c4b1ebd41066eb8e710d9e2d047ae4ff99b763fe4680904118ae367c4cf8f1b1ea63a1482e8b1321de2c745aa8c3520a63d944cf8b13162e0bc45569017184e160c78c8ac713e541068208c351f7e3e8c5c45041a0ba2c4c6dd8b891de62c748298b55208231bc7c48e711bae2cf42938dc29f13220c66c8aad1a2630fc6e185611d39410658e90531b763bcc8208ff91a4635c42da8d1720ba2c4c5aa8f65163a36ec77986c320ba33645568c43187e34e47c48e9d17b231ac80e4f659ce22bb46eb895b0a923d945534ffd9f5a) (ReplayFast.packedGroup 6 0x39ac1788c19187233447af8a4f0cde355c2da8db51ae2436467d8b8b16663a247dd903e96b72c347e88cdf05e241a467f4ad3a17633dc5694acb962e2b1c66e8f3b001939ae56386651e3239aa77fd0210d7e3bfa560ced115822b2c7694c3f987e2d645ad8dbb1de630cc5858fd120d23ea47ae8cd109de2d0473882f11af63c545278f671ed530fe5538dbb1de630cc5858fd116aa41a44ad8e7105e2337c6258b3a9d3f127c74f4dc39b763bcc6e18e2f0ac230fc5534a6f94de29cc5ec80111cf9405e80b82f09b5724745d44b43933e2bdc7308ae09bcf320c62b8d0114bf297c5fe81931bcd3f8e6078fe2995736ec7798fcb1fa22d540a58cab154e30fc5a1814b0d9a149c66c8d331b5639cc59f8e349687370c5a18b3d1ce615fc4418dab2091367e6cf900a9aa7330c6784a2193ce345c2da49e7944e35c467d4a27944e279c5108d5293d727ac4f3901699d73a9c6754d7993ca35c467d4b859af22e124f2c9e514453f467e88fbf20aa3eb482e8c81191e402c70690969bcf0b7c6f350979a4a2f346478d710b6a41547d68c8120ba402c84b8c7f210236ec62b90bb19ee377c5c48ef3172e43d47414c8f979a2e2c5e6908119f633dc85d8c57191e2a2451690551f5a32046728ddf17ba348c625907d20d2305458a9081217630ec5ac8665158e34dc79d8ab508e2335c7498b7b0d9d41f683e8b7120d22c546dd8b550cca2b1c6df8cf505e232f466f8ab519ad2f765ee8bfd1712301c4fc82df150a39547198f8d0d2a27dc52a8f791d723e842ae4e619cc229045d44a87979a32fc851900b1a4542065e68ae11b763d548408fbf20aa3eb45438b2120ba28ac7a78f551b7642047df90551f5a2a1c5158c81212e41745708b2121b63bcc7308a411ffe2ea27a7cac302ca43ca515cbcd20ba3d548408fbf15c236ec82a8fad150e2c8486d900b1716428c6918ef315c23eb47308a41175233947ff4f1b9482354a851cf531d0a2ff452f8b89172e0b7c4cf8a2313fe428a86dccfb1a4a32fc8055055a0aa436c7aa5013a026101c7d68f1b20aa28aa78dcf1b20a63d3a78dcf1b1ae216d468b901303d62e346338dbb144a2d5466c859f0afe3fe478d8d710b6a345c80981eb171a101c7d68dbb16ee3a7444090230dc22c72512ce73018e3bca7fcd0131e3635c42da8d171a722e241618fdca0273c6c8098ff9201635c42da8d17144a2b845488d7d16423e1c6508a251e9e35f45988c3f1f0e2b845908a911b76414c5158b551e36404c7fc900b1ae216d468b8f850a4e18747c94f858c3a434c7c2857f1e4e35747798b8321822e34637877902ca38a2650cd3911fa153424e8ca1177e35647128a3f143a091455080e91ede31a45298a510a4a39345048a309afb2a446be8f1b1ae216d468b8a91214234e45128a8d192e36ec7a7905314562d543708ef312b632cc66d8a169afb3eb47e78b88952328947aa8f1b20263fe48058fbb1f0e2a3454a8a91192e3d5478d90131ff2402c7dd8fad1e9e414c5158b5515c235c42da8c611712324c4ad8a171106344c6598c6f1af93e1e7d68a2515c22cc45c48c9314f23d3c61f905314562d5463087d51f0e11647108f9d1e062bfc7998cd91e6e2e0c50b8b4d167a1edc5338f009e9f3efc7d18b8894573d548408fbf1f462e22512ca251426147453a8a81171128965128a2b1e9e28bc516901321aa315c24c8d00a0272c746dd8ef3161e3f448098b1d161e30dc6dd8ef319be312c59d501385e2404c6eb86cea0272c3c46e9013168241da78dc0b919f63d4c742899f1e36288c09790d494533d4c742899f1e36288c09790d49447288c5148d529b3f418c5e04d7d8dc2345c6ab8d39105a2f4c6be4fe397a635f2695c8051a55428e78d90d497c72f640df8c0f1af92cee7af8b3b1ec53a565518aa51d293a9e7428ea70792343c5f14ea79d4e428c5198fe31d0a28946dd8d9f1ea633ec8058a452082003466c8abd133e2c4c67d8d710b6a413c7fa5041944a410464b8dbb1b3e28cc7f190a31d4e3a147a98cfb201629145898a9ea08328945198fe321463a9c7428f5319f6402c6b885b520823efc3dd8dbb1b3e29145898f691b52345c7a58e851ea62c4c5ac87bb148a40845bb899f2052380400689d119b23ca473d8891169e2e526d4c6bf1b5238046808c2d1a4a39945e04f699d0a3d4c7538cfb201628945198fe3214635c42da8dbb1b3e2c4c3dd8a451ed240844cf90291c022bec7428f531d4e33ec8058a331fc6428c58987bb17312bee0068d571ab63fe48348cd0a05330cc4a88d009ed31eec35f86ed1ed22bec81450418f7636ec6cf8a45186a41046ab8fcb093e368464b8c3f1ace2e047bb85269b4330d46d089d11af6344c7178cb318823a62753cea71a1e0f246dd8a251b3e2854648891d214d285650a8ea71a1e0f246dd8a251b3e36445ad8c8d149a373250ad0a308b23a9c68783c916b22a347428f5319f635c42da8dbb144a367c63a8a331fc6436c50a82f10afe293c8378d09133e2e248778b1d172e355c4fd8d00942b428c7538d0f079236ec5128d9f21b63a147a98cfb1ae216d450a8a331fc629b452b899f209e3fd452d90b5171137365fb891d1ba5413e8348b4f1a0210846ab4a57a1b62d6c55e8f9d15ca3492753ce851d4e33ec7a94ea79ae2345c2da4be39a2e))) (q (q (ReplayFast.packedGroup 6 0x29be53c8b889813330c7df8c0914de3d545708ae5217e428480e4bbd977a29e45c44bbd979a2c3c5de8e8319863efc5c48c0718de2ff416f8b971caa3f747f28bcd177a330c7df8b8905be3f741de8d391a2e16d46b88b8a9fcb3eb47f28ae114e229cc86e8c831a1e34e450085c91a3e1af47298c6c977b2f346378b4f0296330c7df8b0f177a2e246618fbf180e31bc58790df150234045fe82df172e3b246f38d5495032f345408c75169e330c7e88fbf161e428c6918d710b6a345c5a18a1306f6315485d8ad314ea16ec6fe82c917592ef67d684dd077a2ffc5708bbd1a72345c2da8d7119f6428c6914bff979a36ec7798b5519863f445878b3317fe406c6dd8b331b22330c7df8b89180e3bcc5aa8fd105be297c7648e5516423234549895b1f1a285c4fc9016a037348c80d800d19b22bb473a8b1312b62b94805501b979a36ec5998cc3161e348c6808d710b6a345c6878d391a3e406c8058ae5217e428469e501b9b762ccc5ff901b19863efc5c48c0716aa3f445898b9505e22f045898cc31fa23efc6168d9b19ba38042e88c530e863f7a5e0cbc10e7a387c70e8a7b1fc62a545988e21183e337470087bb0e863d143de8bd313f92ffe6618bff1f7d2a1e3a18e009fcb330c7df89af1fc931565e68b0f19863efc8518d231ae216d468b90df15c231545438b20998733c45e68b0f1986404c5238baf1f5a414c6da900b178e322c6ab8cfb1a4635e44f38b891956162c69c849d1ea63a146378be3110a4352829d053179a36ec7799013208a355c2da8d71161e348c61a8fd1162e2d545898e711bae0bc45568d7b184e38047b58e6b16f62bcc6f74e7196262d5480990451aae16d46b88cfb186a3f4435f85490afe3dac5768cff1ce22b4c5bf909ea08b32ac7e88dbb16aa052c8228ef3155a30d45898fd119562d540a5904505e235ec7008f6b15e63c4c2bf8fcb162e2ebc6138e6b16f638b2513c89f144e38f471d82dd10f20c944f98b8d1c86314c8754baf99e2404c5d78d57148e330c6da8c351fa242125d7cc4b1f963f446dd8ef3175e2d547808f8f1b612ebe6788a471986404c476849f1aae36d461a9085979a404c6ab85b51ae233ec7a98e85161e348c6259085175e25443a28faa975f2b1c588830f19362eba842c7bb032e1d0c8428fe09b372d5458987d51b35291e5e68b0f2026291c59e849f1aae16d46b88cfb13ca348a59eca471b76414c5aa8fd11de63c046d88b3d19b2285a4f2cf531d0a289c4f28951110a4352523cb892026291c67d8d710b6a355c68b8fad161e34045fa8a65218e349465581051ffa162c57b8d3915c2303c80a8b20948f3eb48298fd1148e347467b8a0b1b762c547e8905319fe0bc46548bd51106344c2bf8fbb1eaa2bc48078b7b15d6306c61390d31de638c42b090709417312c6fe4cf79f5a34747dd8f5519ee291c4cf8ddf141623444fc8a7515022e2268ecfad17ee05945e68b0f1ee629945308e82948f3eb485d8f5515c23eec5238a41175234748798b211f9e2e22879cbcd161e43cc7414a47a1763d547dd8ae114c2291c5d4824517c9352e7018dab207d3a566a58e94961f2c3c8348fd116b63fd41788cdf1b76330461f8b0f20d23f445ad8ff505e2337c61b8c4b1ebd30fe61f8c4b1e123bca61fccf1187e330c8098a991aae36d47df8bf914c216d46b88cfb21763d5485f8c05147a2ea2660cbcd20262a646ab85b51ae22e2a54ccb5b15323f445878ff51982312c54c8f5f13ea306460f8c571a4a42ec6998dc31d3e3efc7e88a9916b630545aa8ff51c4239ac1788b310046358a699ca791711370e5e68c57187e402c5c54e9f9fa22d6c44f8a991b7630dc24f8e9f1b863bcc3668d3318962d1a62bcb5b113e2a646dd8fd118ae30dc24f8e9f1b863bcc3668d3318962d1a62bca9914d2315a5a3cf61168e38da62bcb89187e315c7aa8d9f21b22c3c54c8fd116b63fd444190ef1d823a2453d8fbf180e27ac850842504b23f8a4f5cb0f1fa22d6c7fa82f1192a33ac52789eb16aa2b8461f8c1516422cc486d8c3b1cd60aec4f98fdf18c6418a744cd39054a2b42760ccf11eaa43bc7df8c0715022c3c54c8fd116b63fd44418c3f1fba3e3462f878115a234e464590bf15ca3b0469e50d999e23efc68b8c8b0b6a298485f8bf9147a30146b88cfb1751418e2a28ba895a3227c1de854315a1367e58789f5899e2a646dd89f498af2a646dd8c57099e2c3c4faccd70ff63bca62bd0bb19f635c42da8d171f7e315c5ad889f153236ec15283bd0a8627d45688ef293eb220c4fa4c579a720aec5de4e9f95322d6c61b8e9e93eb3f445024b5b99e22f347d68c3f182a330c8098fd120d22d6c5aa8b0f13ea2c3c8348b5b1fa230fc60a90131ae2402c2da8d57140a0bc42bf8cdf16f633ac62b8d251b3e30bc6258f5e93eb33ec5c58a6913ea33c4587901320c643647a98e8518ad43666ab85b519aa30bc6258f5e93eb36d46ab8a05029615fc4418d491e3633444fa8c191a513c6e7a98e85144e27cc50788d116061ef478d4a69961e2d547e88c151b761b3c66f8f9105e239c457681671daa3bcc61d895b1db5315e62b8b891b762ccc7dd8fd1140a0bc44f58fcf21de2c844fd89f314d2134c5fb8dd298af2b846b08c5696b733c45e68b5b161a3f4461f8c151986404c6dd8b5519fe) (ReplayFast.packedGroup 6 0x33ec6a54aa39f76320457a8d170b6a2a8c5528cfd1ae2322c65c8b0d04822e2c8068cd5185e05ec7b186cf196a3b4c00a8471197932e657a8cb91a2e16d46b8899f17a22e2a65cccb9133e320468b85b51ae233ec5c58d899a2e362267ecd170b6a35c46914fbb95ea345c7dd8d5317fa36d467e8a6b1e1e345c2da8f711ae233ec57a8d531b6a42ec68b85b51ae233ec6c88bf713de40fc6958c3694d7345c2da8d7119f629ac85d8f0e94d7345c2da8d7119f629ac5fb8dab1ba63ef47b94dab90ae36aa85dc9ef217530de0ee89e29ee3077c7878f7119f6345c2da8d709ee3345c57a8d531b6a27bc85d8a611ee230dc5ae8b611c1632248618fd91bba2ea2861cebd218530de68b85b51996335461b8b0d182a429c3678d5b20421b346208ed90f3e38c46118c431e7a350c69a8a7d14fd429e61b8b0d18963d7a85dd0bb14c22fdc701903f1ba62ea48538a4117363bbc2e549ef9c0636aa67ecd170b6a35c47dd89f29ee304144028f709bbf33ac68b85b51bbe33f454e89ee942733ac68b85b51426283c7248f5093e733ac67d8eb713e531068108c4116ae30c45608c3b1db53eee7dd8d170b6a335c65c8d170b6a35c46914cd7970e35c48418d231a5e1fec1328241161a335c66f82f119fd32e64cf8cb9017234d265ccb0d186e32e443084711d2a33427ddc99f1a2e16d47dd8d170b6a3f547b08d170b6a3f5c4cf8af5191635c467d8a79145235846c18dd89ac33f5c57a8c8b1452345c70188610b6a267c5308d7119f630dc6c48d61140a3f7463089fb1a5d3d8669a80b9133d3f566b88b8a9f7735c45c58bd195ea322c5e887bd1bbd360e6c18fbb13f621842678c371db23f5436782fd093e3d8455d8e3c98c331845ae8b6120e22cbc24f8e2f1886350c7058d1b0d3226cc77d8ee11b9a3bba705c8051c153f767ee8b1b1a862fb461e4a058d9a33645024fd794523f5c7f68d349faf02e44cf4fed9fda3f5c53f8d8313f63b627f6c57f14093ef60ee8fbc987b30dc4308c3c97a3298468b85b51ae233ec5e88fed1b9a28448468fbc9453345c2da8d711a45382e0ee8c8895eb2bd46758d0e9e1f345c2da8d711715343e442895121a92bd657a8ceb1a2e16d46878d7119f6420c5c38f0f17fa30cc5858b171dfe382c63b8eb713e634bc77e8a291a69382e6758d170b6a343c6b88cfb1e1e2ff45858c15162e3adc4f98ac71c1634d46058fdd179642246a18bed1ade2d6430e8f3b1f013bf65638c150cde12dc59d86cf06da337c65a8d291df9382e5638c3316163bfc8418b870cde12dc6058fdd1a5e350c0c18b3b054a0db466f8cb51dfb3bf421880151c162afc6ea4d0f9e1e2ff457a8ceb1a1e2c5c5858c351dfe3cf469a80b9025e4352687cd170b6a30d45858eff19fa3adc6ef4a219a2e16d46b88cfb14513cf64308f3c945302e451449f3944227ca7adcd0f1eb5322e6878c8b19e1350e5878d42970b2e145108d149a2f343c68b4efb970a288477d4d239a462f3269acd0f1a6943565c28a2121a9335666a8cf097172e2c5e64ea3970a28847514eb799d6323279ecc150cde2b1c25b8cb91ebe1b3c1b68cdf1a523f5c6bf8efd0862382c76c8abf90f22afa646ca21170a1ef46464bfd9a1e2f3468b85b51ae2348a646c6dd21a92cbe7ea8f49165e2cca841cb5d16c2420a7bac00d1eea1afa787cf0f12a2267a6c1cd9116c2360c6464f0f9e1e31dc5fe8b0b186633446ad8af51d2534a63398d289e1f3c3c4a8899e98172e1c53f4f0f97fa2bd4749899f1e1e29e458d8c0b189630cc5858d5b16e62cec79e8b5d03be35ba749c00d1d2630cc5858eb69e1f30cc5858b171e1e364c6778b2b16a13c3e60a8b5503be33443678cdf1f223b541788f0e97fb343c5e68d170b6a35c4691501398662d42510cd0f14412e165c28d0f9a1e2c3e1e48bcd161e404c5fe8d570b6a35c48518d2297fb2c3c5fe8d011a923d545e68d49161e2ff46918d710b6a345c6dd8ef3177a2d3c0a58b551fa2267c16e8ac305fa03146838aed1cea3a0c589895b20162a9c6048ae9188e34e2561cc4b1c793d5685d8c951eaa0bc45618d909a932f346a48b15158e2ff45878e83146a34048078f551b222b0c66c8e930b3e2b846918d710b6a345c5378bbd169e052c6618fd11f7e39847d690e117122a9c152901903fe2ffa6a4cbcd17fa2c3c7418a351a02403c7aa8d9115863364749859f110635246918d710b6a345c7a98e851b763bcc5de8b4f1fa2312c78d8a271f592e265e68d911586220c6a4857f161e2ff46918d710b6a345c5c48dbb1de62ef45a7814b16aa330c7df8e3515a221e469c8ecf13aa0aec5e98c711c112b0e5e68bfd1b763bcc5a7814b16aa330c7e88fbf161e2bb473a8b1312b62b0c6464a35979a2c3c5fe8d011a462d3c0a58b5519863f447df8a351d06293c5e68bfd161e3a0c6918d011b763bcc5de8b4f02962d546618fd1133e0b746258e3d018a341c5768e7516262c544ad900b15ca35847aa4a4fa176293c5d48f5505e230145768b1320152ffe5ff82bb1a712ff65c48dbb1de62d3c0a58b5519863f447df8bfd05be428c6b885b51a2e3f745cb8c071a722bb473a8a5b12b627fc5538c11188e18747c04c07910635246618fbf17120b7c6038bbd169e052c81a8c5f189638ea851cbcd19f6330c7df90a31715)) (q (ReplayFast.packedGroup 5 0x2b544a8899e95ab2bd456a8ad7192a3a446458c391a6a02e44cf4e919a2e16d46b88d22992b3b4464a8e911e5a1b3c5fe8f5b18662c2c5258c1718962cea7adcaf51eb63ec261ccaf5187230cc5858c1515922d5c6d786cf1f2234a476a88b721a12d5e61c8af516ae30cc5858c151592324c7ba8cef1afe3d944f18a871e9135fe5858d7f21063b6443086cf16e5420e8418b871a5d305e57a8c3915922c2c60b8e9716923a625abcaf518722b2460a8b0b16ae009c5b986cf1f223b526bfcc39182a420c6bf88610d9e3f9a519ca3315e92b5656a8af4987330e457a4ad795ae2bd657a8ceb1a1d2bd657a8d53203e403460a8ddf161a2b1c6408467004606046c88b2f19123be46978b5519be3e8c7358d35183219bc59d4ac7958e354c6a58f0e958f403480f8af51aa62b1c64080230302364464489fb1a5d2b1e8068ddf1aa6345c2da8ac714c235c45c54ddfa01a407c57a8d531a2e16d46ef8c81004606046c88c891a5e27ec6b889f293f727ec7d18d349bbf354c6ef8bf9133e354c62e8d170b6a35c467d8d889bbf3bdc6ef500d9a2e16d46b88d22a03f407c6a94d91804606046c8501fa03e3c3a5fccd170b6a35c45c54a6184822c345308af517f2345c2da900d1ee633546298c2f02f637147b184711d29407e57a8a6117f2407c57a8cbf0046364453f501f947a407a66fc7d516aa1b3c66f82f11cc63fd473b8b391db13bde57a8d170b6a3bdc6b88cfaa03f2bd480f8a7714fe30147514d539e1e354c5fe8c8b15ea2c5c5858c331f4634d47498a130cde2b1c64e8ce116763bf481086ce99c319bc6198b0b19c2154c22090f11a5e3d7c5a58fc294273a4c57a8ceb1a2e16d450989e31eca377c53188d1160635c467d8ba90f7a35942ba90d49acb35945be4f659f4634d45858b17182a267c7b28d6b18ee350c5b982a50d9e337c7c882f114f22f848684a7994f23b64813814b169636fa749caf51f4634d45858b17182a3a4c5aa85531cd53a4e7498eb71bbd3a4e5858af5133e3a4c7b28d5b18ee2dca4f1c98f19c22cba6c8c9e31b21354e68b8d531916345c2da8d711a4636d481e90129b6b267c6da8b0b207a41326dac0b91a69354e6a98bfd1b6a3bfc6708a7e9dff3bfc5108d349dff2c2c6198eff162e31fc6468efd192633ba77ec1831df931fe58b8c331616305457a8c7f004e2d5c3088c8d159612dc563866f213a3e6c79d8f1910120d5c6908e78991b33ac6468ddea13b184401384b70cde4272809d01319de3384599504d986641347494af599d62bd47dd895115e93eee44290d495eb2bd47dd8aa31a2e354c6da8c811e1e352e68b85b51ae2) (q (ReplayFast.packedGroup 2 0x2e2c67d8241161a30545648ecd16f6199455a89d90d9e2abc7b18c53185e332c66a4cfb933e345c2da8d7119f63ebc5c54a339466345c7b68ba89f5f2b5c51987bd1f5d2b5e57a8ad71da227647ad8ad5170a02dc5888c4a970b2b5464a8b849897312c47490071a692e163a28885170932564a88ad495af) (ReplayFast.packedGroup 1 0x1e1e2b5c68b8a3295af380c56b4d179a2e25444cf4d1795ae345c7878e031465345e68b85b515ea35c46914af595ea2b5c68b85b51ae2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040040040100000000040440000020040400000402000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040040040100000000040440000020040400000402000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,25,34,58,66,77,102,106,114,152,162,174,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b17,b29,b33,b38,b51,b53,b57,b76,b81,b87,b93,b102,b120,b121]) rfl
