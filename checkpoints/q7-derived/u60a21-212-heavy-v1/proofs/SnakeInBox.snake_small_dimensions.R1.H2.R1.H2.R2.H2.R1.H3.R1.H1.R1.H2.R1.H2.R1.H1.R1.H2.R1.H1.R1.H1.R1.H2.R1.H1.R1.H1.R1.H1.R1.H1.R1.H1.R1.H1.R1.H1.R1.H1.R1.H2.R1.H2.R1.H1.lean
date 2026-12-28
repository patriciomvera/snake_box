import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4211019)) (leaf 1143928535060736335292688089166)) (.fork (leaf 767577834835412069279418597398) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 53598585) (leaf 4489631)) (leaf 72018749874179)) (.fork (leaf 16079734143533146123) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 125908377215173)) (leaf 111610833232003)) (.fork (leaf 4407767) (leaf 141304224751857))) (.fork (.fork (leaf 58384741) (leaf 4456919)) (.fork (leaf 35736342732817) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4538831)) (leaf 4391289)) (.fork (leaf 68725718556701) (leaf 470624609051))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 56924943)) (leaf 123705863905425)) (.fork (leaf 665) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 69827109511223)) (leaf 53331750412365)) (.fork (leaf 114908697059465) (leaf 59930430972003))) (.fork (.fork (leaf 31339772813353) (leaf 133606032564323)) (.fork (leaf 99509627953173) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 625)) (leaf 123705863954577)) (.fork (leaf 42686259806) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 4260137) (leaf 7129)) (leaf 56351433)) (.fork (leaf 140204713140347) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4366867)) (leaf 4596271)) (.fork (leaf 641) (leaf 132506789404873))) (.fork (.fork (leaf 4456959) (leaf 4506087)) (.fork (leaf 4407759) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 40134926082057)) (leaf 122608365592731)) (.fork (leaf 4276565) (leaf 58384657))) (.fork (.fork (leaf 96214717030447) (leaf 172)) (.fork (leaf 106114751783085) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 132506252353737)) (leaf 40133315338247)) (.fork (leaf 4506031) (leaf 69825498701903))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 757673105447744466510940487698)) (.fork (leaf 4440531) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 70926084087889)) (leaf 62129454227497)) (.fork (leaf 141304224751841) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4292893) (leaf 4260113)) (leaf 4391281)) (.fork (leaf 56908557) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 12644987756547)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4235779) (leaf 62127843418185))) (.fork (.fork (leaf 4391269) (leaf 681)) (.fork (leaf 35737416605737) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 457335431929)) (leaf 454248047345)) (.fork (leaf 48051224604) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 4456857) (leaf 4555257)) (leaf 1109271653573446052925511303232)) (.fork (leaf 52883652708) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 120406926254107)) (leaf 25839664226311)) (.fork (leaf 52212482138) (leaf 226))) (.fork (.fork (leaf 123709622493337) (leaf 42414448713)) (.fork (leaf 137997233119347) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 62126769446957)) (leaf 120407194820635)) (.fork (leaf 457201197817) (leaf 4522489))) (.fork (.fork (.fork (leaf 51809779796) (leaf 871577492225609516479219892256)) (leaf 15976151900248694787)) (.fork (leaf 138003407855771) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4268551)) (leaf 56138415)) (.fork (leaf 136904298930329) (leaf 472235418401))) (.fork (.fork (leaf 96210421899303) (leaf 4440451)) (.fork (leaf 645) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 990414902064898750246649167888)) (leaf 931005867666333555936184696888)) (.fork (leaf 53008689) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 139104664330421) (leaf 18143888220177)) (.fork (leaf 792339658304644129070137081888) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 70927023824991)) (leaf 125909315919971)) (.fork (leaf 931005867408065628105368862776) (leaf 141304358969585))) (.fork (.fork (leaf 4292909) (leaf 140200551833775)) (.fork (leaf 105015105675311) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 46574649350)) (leaf 4440573)) (.fork (leaf 4358513) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 51129505521691)) (leaf 41877512257)) (.fork (leaf 53959077) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53025075)) (leaf 99513654485013)) (.fork (leaf 45636067449) (leaf 56335047))) (.fork (.fork (leaf 95111044505613) (leaf 1208304440598833875863278518376)) (.fork (leaf 122606352326811) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 140204578889967)) (leaf 1158785629363639204299945443412)) (.fork (leaf 140203907735727) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4407779)) (leaf 38655893521)) (.fork (leaf 1059748007188411278803332268172) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 99509896421429)) (leaf 139105067180253)) (.fork (leaf 130303739076653) (leaf 132506252353681))) (.fork (.fork (leaf 22541129293831) (leaf 1158778375661147563935220793428)) (.fork (leaf 464718308107) (leaf 123710025179345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 67627817787491)) (leaf 136904298930377)) (.fork (leaf 1242966761957119472988094644342) (leaf 4424081))) (.fork (.fork (.fork (leaf 4489723) (leaf 85218258296859)) (leaf 4506063)) (.fork (leaf 101716973494325) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 443777786579)) (leaf 911196409186092209084383756336)) (.fork (leaf 4588017) (leaf 440556167885))) (.fork (.fork (leaf 44964896879) (leaf 53746059)) (.fork (leaf 62129453998121) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 56875785)) (leaf 4473241)) (.fork (leaf 70926889607261) (leaf 4440549))) (.fork (.fork (leaf 43756789853) (leaf 452771472107)) (.fork (leaf 1129071441495703231432567619656) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 130304812884013)) (leaf 1129071441495734758279361364040)) (.fork (leaf 128107132035209) (leaf 53328528793617))) (.fork (.fork (leaf 123709085573265) (leaf 128107668906121)) (.fork (leaf 134702322458677) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4292989)) (leaf 140202833862815)) (.fork (leaf 1010214688548219814063071363096) (leaf 39192829977))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 54499815)) (leaf 141304224751809)) (.fork (leaf 935920755438411884356153589818) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4473303)) (leaf 250)) (.fork (leaf 693292364427837485998026178580) (leaf 96210421866511))) (.fork (.fork (leaf 134702591025205) (leaf 66528440164439)) (.fork (leaf 139100905971885) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 85221748859011)) (leaf 436126442177)) (.fork (leaf 137997233119323) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4587983) (leaf 4309291)) (.fork (leaf 437603017411) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 4374849)) (leaf 53582199)) (.fork (leaf 437334549187) (leaf 128108474425541))) (.fork (.fork (leaf 56548065) (leaf 4243789)) (.fork (leaf 98) (leaf 846815668756377456688769843222))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 4424089)) (leaf 4260161)) (.fork (leaf 136905641205941) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 53975463)) (leaf 85221614641283)) (.fork (leaf 70926889525345) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 643)) (leaf 69823350956087)) (.fork (leaf 4506093) (leaf 38521659407))) (.fork (.fork (leaf 53017886822) (leaf 56711925)) (.fork (leaf 138005018599603) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 58384737)) (leaf 70927023743073)) (.fork (leaf 131403384741935) (leaf 53328528777233))) (.fork (.fork (leaf 48453926946) (leaf 8246941245443)) (.fork (leaf 940910596906454227163330347068) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 437468783299)) (leaf 54680061)) (.fork (leaf 53332287348809) (leaf 62129722662957))) (.fork (.fork (leaf 4473317) (leaf 62128917192721)) (.fork (leaf 56171187) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 87421577420827)) (leaf 136905775440087)) (.fork (leaf 53205321) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 99517815234611)) (leaf 4268551)) (.fork (leaf 136901614297269) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4440501)) (leaf 926053502972486242928262037558)) (.fork (leaf 56187573) (leaf 4587991))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 698225385127853240133640929290)) (.fork (leaf 822053845287203943693542785036) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 58219437)) (leaf 130304007577645)) (.fork (leaf 4530727) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 57285435) (leaf 4276581)) (leaf 40134926016521)) (.fork (leaf 123710025212113) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 57629541)) (leaf 473980461859)) (.fork (leaf 137997098901619) (leaf 133606166782051))) (.fork (.fork (leaf 4424177) (leaf 141303956185305)) (.fork (leaf 4587977) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53221707)) (leaf 106114751766673)) (.fork (leaf 4489679) (leaf 4243813))) (.fork (.fork (.fork (leaf 58384681) (leaf 1262776220732490710621275799678)) (leaf 113811198828687)) (.fork (leaf 4555201) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 69823216607263)) (leaf 452368769771)) (.fork (leaf 122609976598687) (leaf 4473271))) (.fork (.fork (leaf 70926889525313) (leaf 43085619283)) (.fork (leaf 58186665) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 99509359386645)) (leaf 141304224555201)) (.fork (leaf 95115071037453) (leaf 4227453))) (.fork (.fork (leaf 106115288719541) (leaf 742796666782183246296282071052)) (.fork (leaf 80823433846787) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 836910939368709853920291733522)) (leaf 136903762026697)) (.fork (leaf 141303956250817) (leaf 4407687))) (.fork (.fork (leaf 54663675) (leaf 80823165411331)) (.fork (leaf 124808194449539) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4440571)) (leaf 639)) (.fork (leaf 4210971) (leaf 57826173))) (.fork (.fork (.fork (leaf 4243787) (leaf 1105924)) (leaf 57269049)) (.fork (leaf 4227429) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 141304358904033)) (leaf 55056939)) (.fork (leaf 4489725) (leaf 125906229502117))) (.fork (.fork (leaf 4506083) (leaf 62128917192783)) (.fork (leaf 68726792233005) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 70925010313249)) (leaf 629)) (.fork (leaf 990414902064898750246514917392) (leaf 463107498759))) (.fork (.fork (leaf 106115691307167) (leaf 990414902064898750246649135120)) (.fork (leaf 635) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4309347)) (leaf 5218380)) (.fork (leaf 95117218521101) (leaf 124808731320451))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53401953)) (.fork (leaf 1247920940039705215139034103928) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 16084304263614980227)) (leaf 133605897429091)) (.fork (leaf 53795217) (leaf 437737251523))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 33538661785629)) (leaf 55827081)) (.fork (leaf 48934106505241) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 61027123585063)) (leaf 871577492225609516479488393296)) (.fork (leaf 4374813) (leaf 4440499))) (.fork (.fork (leaf 69827243728991) (leaf 70927023743087)) (.fork (leaf 29140078370853) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 137996964618331)) (leaf 58383297)) (.fork (leaf 911196409186092210184164016208) (leaf 84122371432583))) (.fork (.fork (leaf 4571523) (leaf 88521357615255)) (.fork (leaf 54532587) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 4292877)) (leaf 792339655980340863884071403552)) (.fork (leaf 100617059360903) (leaf 70926084087873))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 1188499817268455153417690808416)) (.fork (leaf 4588031) (leaf 22541666164743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4227369)) (leaf 69827243532351)) (.fork (leaf 469013799703) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 132507057823917)) (leaf 435857973953)) (.fork (leaf 101716972740661) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4260209)) (leaf 131407143362735)) (.fork (leaf 1143928535577249675705230868558) (leaf 54319569))) (.fork (.fork (leaf 4292987) (leaf 460288582399)) (.fork (leaf 66526426767385) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70927023808609)) (leaf 51944013910)) (.fork (leaf 99515801968661) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 140204577906811)) (leaf 51132458688525)) (.fork (leaf 4424149) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4506057)) (leaf 69827243728959)) (.fork (leaf 1158785629363652716749034520660) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 67626206978075) (leaf 100615582834823)) (.fork (leaf 54876693) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 469148033815)) (leaf 136904835801289)) (.fork (leaf 96214716899367) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 458677773053)) (leaf 476799378221)) (.fork (leaf 593) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 140204310323383)) (leaf 4210991)) (.fork (leaf 53332555767837) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 68725987057741)) (.fork (leaf 136905372803303) (leaf 802244385921482852506127581188))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1109271653573455062323789299776)) (leaf 140200686117039)) (.fork (leaf 14844279480323) (leaf 24740957921293))) (.fork (.fork (leaf 53926305) (leaf 69825498701855)) (.fork (leaf 56531679) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 34637770743847)) (leaf 463241732871)) (.fork (leaf 105015642808479) (leaf 467671458581))) (.fork (.fork (leaf 58384665) (leaf 56498907)) (.fork (leaf 911196408632676376074215096368) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4555237)) (leaf 439079592649)) (.fork (leaf 106115691372719) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 4563499) (leaf 931005867666333557036501762104)) (leaf 4243739)) (.fork (leaf 58384761) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1010224360840251973481320742936)) (leaf 95115071070253)) (.fork (leaf 66527500738601) (leaf 66527500509225))) (.fork (.fork (leaf 138003407790235) (leaf 4235779)) (.fork (leaf 96217938911367) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 139104664461493)) (leaf 67627683438675)) (.fork (leaf 58384725) (leaf 132506252353743))) (.fork (.fork (leaf 476933612333) (leaf 1247920940039705221737177612408)) (.fork (leaf 4342093) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 54843921)) (leaf 106113677910169)) (.fork (leaf 1228113899115946189564484649072) (leaf 452637237995))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4456863)) (.fork (leaf 140204578857083) (leaf 61027123585067))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 673482905652448238364382052364)) (leaf 114908697059469)) (.fork (leaf 57662313) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 435992208065) (leaf 585)) (leaf 827006209390692394298373619726)) (.fork (leaf 458812007165) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 140202699514015)) (leaf 727958917284696619459446849542)) (.fork (leaf 464449839883) (leaf 4505987))) (.fork (.fork (leaf 55614063) (leaf 47245819920)) (.fork (leaf 68725718556749) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 138005018534011)) (leaf 55958169)) (.fork (leaf 141304358969569) (leaf 87421577519247))) (.fork (.fork (leaf 450892194535) (leaf 141304358969537)) (.fork (leaf 767577834835439090877182820374) (leaf 70925010280481)))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 4292941)) (leaf 4301323)) (.fork (leaf 85214097530891) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 42334217707533) (leaf 127005875364007)) (.fork (leaf 87420906365063) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1218209169838954549289179250796)) (leaf 53331750412361)) (.fork (leaf 1178595087991454503741959667804) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4506097) (leaf 141303419248833)) (leaf 4407803)) (.fork (leaf 458543538941) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 23641312026627)) (leaf 53942691)) (.fork (leaf 68727060930605) (leaf 26941055115281))) (.fork (.fork (leaf 122) (leaf 950815326183454877938036244544)) (.fork (leaf 4309361) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 53331750395921)) (leaf 58384685)) (.fork (leaf 575) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4489665)) (leaf 472369652513)) (.fork (leaf 35738356211759) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 138005287166179)) (leaf 140204444672231)) (.fork (leaf 4358441) (leaf 47782756376))) (.fork (.fork (leaf 53565813) (leaf 4374825)) (.fork (leaf 4497955) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1178586625400023222798062420060)) (leaf 40134925950983)) (.fork (leaf 70927023349823) (leaf 4456897))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 53332287348761)) (leaf 106115691372703)) (.fork (leaf 4243835) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 46173003905)) (leaf 4571537)) (.fork (leaf 31339638497305) (leaf 55810695))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 55777923)) (.fork (leaf 53331750395977) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 577)) (leaf 469282267927)) (.fork (leaf 140204578660475) (leaf 4243757))) (.fork (.fork (leaf 70927023808577) (leaf 4325717)) (.fork (leaf 123709622493385) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 137997098901595)) (leaf 67626341195803)) (.fork (leaf 4227417) (leaf 4972590))) (.fork (.fork (leaf 4489697) (leaf 136903762043081)) (.fork (leaf 70926889607285) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 72019286745091)) (leaf 1084509830362490931464203714614)) (.fork (leaf 62125695672361) (leaf 926053502972490749277473914934))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 140200551833759)) (leaf 122606218076311)) (.fork (leaf 4424129) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 53332287234073)) (leaf 990414901474535384244131266576)) (.fork (leaf 53332690018391) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 49796268086) (leaf 96217938927759)) (.fork (leaf 4538839) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4571575)) (leaf 663578176264681548157429039108)) (.fork (leaf 127008828317795) (leaf 139104127590573))) (.fork (.fork (leaf 56367819) (leaf 57731139264581)) (.fork (leaf 100615985488007) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 464584073995)) (leaf 1084509830362490931463398277174)) (.fork (leaf 118208171548823) (leaf 70926889607277))) (.fork (.fork (leaf 107211712913411) (leaf 4522461)) (.fork (leaf 48934106603603) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4292891)) (leaf 45631544647683)) (.fork (leaf 647) (leaf 58384765))) (.fork (.fork (.fork (leaf 55450203) (leaf 657)) (leaf 136904835915977)) (.fork (leaf 51132727140365) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4555261)) (leaf 136901614280857)) (.fork (leaf 4432411) (leaf 22541666230281))) (.fork (.fork (leaf 4440533) (leaf 4473289)) (.fork (leaf 53778831) (leaf 4374837))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 55040553)) (leaf 62128917192777)) (.fork (leaf 53330676293663) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 123708011454609) (leaf 4227441)) (.fork (leaf 4424161) (leaf 891386950410734484999266664520)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 135805726941411)) (leaf 46440415236)) (.fork (leaf 62127843385361) (leaf 26941189365801))) (.fork (.fork (leaf 4243837) (leaf 133)) (.fork (leaf 66526426865737) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4538849)) (leaf 4587989)) (.fork (leaf 822053845287203943693542834188) (leaf 55990941))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1129071441495734758279226654792)) (leaf 110510650499207)) (.fork (leaf 583) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 35736342732825)) (leaf 4596271)) (.fork (leaf 443643552467) (leaf 5014111))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1010224360840251973481186525208)) (.fork (leaf 39033266823171) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 96211495673871)) (leaf 4358525)) (.fork (leaf 464852542219) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 4325659) (leaf 4456849)) (leaf 99513654550581)) (.fork (leaf 139105067245805) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 18144022454287)) (leaf 4473301)) (.fork (leaf 4588027) (leaf 4211027))) (.fork (.fork (leaf 132503030849709) (leaf 70927023825007)) (.fork (leaf 4391267) (leaf 4538765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 822053844696854088489839919116)) (leaf 955748349207967563039883952259)) (.fork (leaf 58203051) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4374829) (leaf 48933166964745)) (leaf 62128917192781)) (.fork (leaf 4325725) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 53331750412305)) (leaf 53332287332425)) (.fork (leaf 132503030833297) (leaf 66528440148023))) (.fork (.fork (leaf 44535523156041) (leaf 138005152948451)) (.fork (leaf 54494462076) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4325653)) (leaf 461765157637)) (.fork (leaf 50601672770) (leaf 55417431))) (.fork (.fork (leaf 94018647187587) (leaf 14844413698051)) (.fork (leaf 69826572574767) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 141304224768237)) (leaf 87421577486363)) (.fork (leaf 4538777) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4276601) (leaf 4571545)) (.fork (leaf 965653078595662189055595044870) (leaf 5218508))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 43435608825863)) (leaf 114912455172233)) (.fork (leaf 461496689413) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4227393) (leaf 123709085573321)) (leaf 35737416605713)) (.fork (leaf 4497955) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 68726792429613)) (leaf 841863303177095435342177665044)) (.fork (leaf 127007083520135) (leaf 4260121))) (.fork (.fork (leaf 40132468775) (leaf 4522493)) (.fork (leaf 5014110) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 30239724216359)) (leaf 53330676293649)) (.fork (leaf 1247920940039705221736103870584) (leaf 4456929))) (.fork (.fork (leaf 62127843418129) (leaf 4276563)) (.fork (leaf 68727329169461) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 125909316690019)) (leaf 4456945)) (.fork (leaf 68727597867061) (leaf 116008879808643))) (.fork (.fork (leaf 4374801) (leaf 1228113899115955196763739390064)) (.fork (leaf 4227413) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 461630923525)) (leaf 4588001)) (.fork (leaf 106113677861009) (leaf 4391245))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 473711993635)) (leaf 440690401997)) (.fork (leaf 136905372803273) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 66524279119897)) (leaf 4505997)) (.fork (leaf 120406926319643) (leaf 99513654517813))) (.fork (.fork (leaf 135805190037703) (leaf 46732801155093)) (.fork (leaf 57645927) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4342101)) (leaf 136905372803301)) (.fork (leaf 66526426865689) (leaf 4334095))) (.fork (.fork (leaf 55530505183301) (leaf 66526963769417)) (.fork (leaf 615) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 66528305913909)) (leaf 132505178595473)) (.fork (leaf 70927023611969) (leaf 48933703852041))) (.fork (.fork (leaf 453979579121) (leaf 4522487)) (.fork (leaf 45501833335) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 14844950634499)) (leaf 58006419)) (.fork (leaf 53330676293661) (leaf 4227433))) (.fork (.fork (.fork (leaf 470893077275) (leaf 119311441666201)) (leaf 55433817)) (.fork (leaf 655) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 5021876)) (leaf 53332689952847)) (.fork (leaf 4325729) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 139105067229307) (leaf 62129722466349)) (.fork (leaf 132507192074449) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53332287348821)) (leaf 4522491)) (.fork (leaf 1134023806189555049689116655690) (leaf 4276531))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 55531042086981)) (leaf 68725718491165)) (.fork (leaf 473846227747) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 53332555702301)) (leaf 74225826193411)) (.fork (leaf 58384693) (leaf 54893079))) (.fork (.fork (leaf 88521357598865) (leaf 58384695)) (.fork (leaf 132507192058031) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 53328528744465)) (leaf 53332555767885)) (.fork (leaf 44535388905489) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 70926889590881)) (leaf 54335955)) (.fork (leaf 4506001) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 113810124972175)) (leaf 599)) (.fork (leaf 439213826761) (leaf 43354087511))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 66524279119913)) (.fork (leaf 141304358985975) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4563499)) (leaf 4358529)) (.fork (leaf 4522451) (leaf 51272843340))) (.fork (.fork (leaf 70925010280529) (leaf 117110136316053)) (.fork (leaf 51129237069845) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 58384705)) (leaf 4227357)) (.fork (leaf 18143888236565) (leaf 432904823479))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 18143888236557)) (.fork (leaf 98416693764227) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4358445)) (leaf 35737953542169)) (.fork (leaf 4473321) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 1188490447982663666200514658400)) (leaf 1064700371882249584611865968782)) (.fork (leaf 55073325) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 62125695688749)) (leaf 4456953)) (.fork (leaf 96214716899371) (leaf 476665144109))) (.fork (.fork (leaf 4538769) (leaf 475322802985)) (.fork (leaf 1010224360840251973481320841240) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 649)) (leaf 4210999)) (.fork (leaf 4292907) (leaf 4342033))) (.fork (.fork (leaf 54352341) (leaf 55024167)) (.fork (leaf 35737953558581) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 47380054034)) (leaf 123710025162911)) (.fork (leaf 110511187435657) (leaf 50467438656))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 66528306044981)) (.fork (leaf 58384717) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53332287299657)) (leaf 46843117578)) (.fork (leaf 55528894341157) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 42145980485) (leaf 980510172086854270676569718796)) (leaf 43488321625)) (.fork (leaf 4432411) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 43433863536647)) (leaf 671)) (.fork (leaf 4456905) (leaf 51132995575837))) (.fork (.fork (leaf 4587973) (leaf 4588013)) (.fork (leaf 827006209981051255601953816590) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1247920940039705221737177874552)) (leaf 96214716899343)) (.fork (leaf 57105189) (leaf 53188935))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 467805692693)) (.fork (leaf 114912858284177) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 633)) (leaf 4522465)) (.fork (leaf 58399683) (leaf 85218258280459))) (.fork (.fork (leaf 51407077454) (leaf 54483429)) (.fork (leaf 70926620958785) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4325753)) (leaf 127008023060679)) (.fork (leaf 851768033450251791294590943256) (leaf 44025258081))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 56515293)) (leaf 35736342700049)) (.fork (leaf 83022322917507) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 88521357615247)) (leaf 56892171)) (.fork (leaf 58022805) (leaf 4456911))) (.fork (.fork (leaf 4571585) (leaf 4342113)) (.fork (leaf 141304358772929) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 15971647750865510403)) (leaf 87421443301511)) (.fork (leaf 64328477483107) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 4588009) (leaf 841863304062557166928214392852)) (leaf 132507191861423)) (.fork (leaf 4538821) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 140203907735783)) (leaf 455590388467)) (.fork (leaf 70927023825015) (leaf 58384719))) (.fork (.fork (leaf 4325683) (leaf 4227341)) (.fork (leaf 132505178546321) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 141304224686305)) (leaf 4292939)) (.fork (leaf 4391295) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4325757) (leaf 106115288703129)) (leaf 70927023808625)) (.fork (leaf 4276533) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 58039191)) (leaf 70926889394241)) (.fork (leaf 99509359501333) (leaf 139104933028021))) (.fork (.fork (leaf 139105067245789) (leaf 136903761928345)) (.fork (leaf 457066963705) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 46734412161093)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1079557465668652625655670014100) (leaf 41743278143))) (.fork (.fork (leaf 25841275035655) (leaf 5021748)) (.fork (leaf 80814775779332) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 1158785629363652716749034913876)) (leaf 14844816416771)) (.fork (leaf 1188499817268455153417153937504) (leaf 131404458745903))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4227345)) (.fork (leaf 57088803) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 454113813233)) (leaf 4530727)) (.fork (leaf 124802288099427) (leaf 466194883345))) (.fork (.fork (.fork (leaf 54696447) (leaf 127005338427527)) (leaf 812149115899509319876720771140)) (.fork (leaf 130) (leaf 70925010329689)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 106115557138605)) (leaf 4325755)) (.fork (leaf 53823291506) (leaf 54628696190))) (.fork (.fork (leaf 57056031) (leaf 57731139051561)) (.fork (leaf 54303183) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 123708011454617)) (leaf 822024830477183337389646970892)) (.fork (leaf 44) (leaf 4260217))) (.fork (.fork (leaf 140204578889951) (leaf 58384727)) (.fork (leaf 1228113899115955198964373258352) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 737863646672391243276268879882)) (leaf 470758843163)) (.fork (leaf 4407711) (leaf 134702322327605))) (.fork (.fork (leaf 7194383321030331514884) (leaf 141303956119745)) (.fork (leaf 95111849811981) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4276521)) (.fork (leaf 4473267) (leaf 4571551))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 138003542139035)) (leaf 136905641074869)) (.fork (leaf 871577492225609516479488393248) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 53762445)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4325697) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4358465)) (.fork (leaf 569) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 97318389293101)) (leaf 653)) (.fork (leaf 35737416622125) (leaf 57252663))) (.fork (.fork (leaf 4424185) (leaf 26941189365777)) (.fork (leaf 434515632827) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1228113899115955198962762645616)) (leaf 58384669)) (.fork (leaf 70926621089897) (leaf 460154348287))) (.fork (.fork (leaf 623) (leaf 478410187567)) (.fork (leaf 443509318355) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b32599c0fd15992cc60e08acc965f0d5c5664b2d959e186c5664b2b959e0c345664b298f0e2b32593cacd09122b3a592cacd10ca2b3a591cacd0a962b3a590cacd0d762b3a58fcacf07822b3258ecacd01562b3a58dcacd11922b3a58ccacd055e2b3a58bcacd120a2b3a58acacd046e097a4ccc99915992c4e566824d159d2c4605a8acc961f16ec5664b0d8e722b32585c5a308fa12c4344821b0f8604c43bc87fb075e0182584c71904d52c1618d8468957f2afc55d892100521314147829f045605742ff8ac295ef1bd456689c3137e2b42579c309143a286c50b8af30d52235c26c895715c6175457b8436960f1f942dc848f15fe2a0453f8a7b09be0eec5838abb12422afc5408a7f0456057457e85ff05a22b0c1e4829f062213141f7823d020e2c12583c28f00520d1c11e829f020e273456dc35115b606e2582c46303712bfe3dd8a7f15fd2c0e11986a714d629bc3df4b018f762bfe41681b895fb2aec49089f713e608ac0ae85ff15812bee4c18afb13022bcc1284afb9462235a57ccab90f6e24544c2898300a20dbc404843711ae1b9c1ac8af7904a0dfa57ac96103cd2bce18486a909b223e4519820515d52bc6375871695df145426f83bb139a00a41a3823d053e041c53e846303712bb6431854904a92bae4448ab90f6e033c373806b1012254c21b4ad395762484115815d0bfe2b1a574cae115d2120c45f84d901422b4a574cae1090602844bf825095cf16a4570c1c315cb1d5c102888915c62b944a98ae095cb2b9413886770eae0b6410288d700d6286421b4ae5819e1edc55c4ae392aa2b8648a8ab910122b7e37387b695bb0a3c1a383ba95b7118c3764ad58f76145441686ed15a92b661bf843695af05141f7857708c62b561a88a7703712b4e5648a3311f210dc102806a95a3081c0294acf910e2b2a566c56f15971a2c1cd4ac9946209444be88d6958f2a745508ac5875627bc34f4ac393e227d4560c3ab15361a7a55fc8af157b211455dc92105ed2ae62f984f2956f057c24c4ab590921262559c3a709312ac62648498955f06bc24c4aad86961262555c02d09312aa64758498954f07bc24c4aa5893221f40c14aa38932098c0c14aa189320f740c14a9f89321e940c14a9d8932061c0c14a9b89320c840c14a9989320ee43684a978932028c3684a958932230c3684a93893216ac3684a918ca61582547c04b0ac12a364868560951706ec3684a8991e61b42543c7510da12a1636c86d09507189c3684a818da21e5c1ec4a7f8da2094c1ec4a7d8da21b141ec4a7b8da2236c1ec4a798da217041ec4a778da21cfc1ec4a75893206740624a7389320cc40624a71893224fc0624a6f8da21b5418f4a6d8da20f9418f4a6b8da2031c18f4a698da21ea418f4a67913e1582532c2ab0ac1298e395856094c310942b04a5f8396158252ec6450ac1296e1b0856094b30d242b04a578ac200ac12f4a558ac223a412f4a538ac20b2412f4a518ac21d2412f4a4f8ac2111412f4a4d8ac2049c12f4a4b8ac2017412f4a4988c20312523c1430189291628980c4948719f40624a418712031251fc071018928f644780c4947715d40624a39818a23443d04a37818a0aec3d04a35818a10c43d04a33818a20143d04a31818a13ac3d04a2f818a1b6c18f4a2d818a0f9c18f4a2b818a032418f4a29818a1ebc18f4a27863e12040624a25863e05ac0624a23863e21640624a21863e14e40624a1f861e0c7a50ec31f0ffa000250dc31f03a6000250cc31f06ca000250bc31f008e000250ac31f0bca0002509c40d030528460788182941f13340c14a0d836a060a505c8f1030528262e58182940f0b3c0c14a0584d2060a501c6d3030528061f1818293ff060c4a6849893fb060c317849893f70c640c149f9830621d424c49f78306096424c49f583060f4424c49f38306238c24c49f183060b1424c49ef83061d1424c49ed83061d641ec49eb830611741ec49e9830604fc1ec49e7830620a41ec49e5872a097a4f1c07d04bd278644d825e93bf161c12f49dd8506097a4edc6f904bd27662a983d893af093c1ec49d58d820f624e9c3d9086a1b424e8c3d909e21b424e7c1dd07b127361ec821f0da1272e0c1810b0f4127260c187f70f41271e0c184e30f4127160c181cd0f41270e49a825e9383052412f49bf9062097a4dec51b04bd26ee109825e93731a0c12f49b78722097a4dac89704bd26ce2bf825e936309fc12f49af8de6097a4d6c25f00be15824d5c25f10fe15824d4c56504bd269e12f82650ac1269612f83df0ac1268e12f849d0ac1268612f81890ac1267e12f80070ac1267612f862d0ac1266e12f80bd0ac126661da825e932f02bc3d0499591961e824c9c64b0f4126461b387a0931f24243d0498d8bce1e824c5c2e70f4126263d0807b0189261e2c287a0930b1e8437b80c493071e8406d80c493031e8449480c492ff1e8417e80c492fb1e843b880c492f71e84219800092f31e8408b800092ef1e84403800092eb1e84277800092e7097c16a856092e304d412f496f83fa097a4b6c66d04bd25ae00080670f4125a600088830f41259e000856b0f412596000826d0f41258e1c5800092c301cc000495f912200024aec5790001256e00087d5063d256600084c7063d255e0008747063d25560008813063d254e0008501063d) (q (ReplayFast.packedGroup 6 0xacc4a48a82995729243b44ca994ce0e3c3b28176994f055c4544c2986361e72584c2d1186207640a98285003a14d43f38b090d462c1c6144add95362a841d58add053d329633d82be97fb2ff43ce4be795022b6c14f4c8794b605546434c7790be2e44533890317ce31da651cb9114ce11b403b8249092223fc650cbfb00153186582894295af273456b4aef95de3182539c4fd04c12a963f28aa509be29cc1dd4c9f8d4603e264ec337013529ce5518a7299372d4c3fd858a94e729cc4f789f119331a7c14f8bb918830d1c115828e94e731045394c979696253a64ac407074a14b43b58ac497931f945408a7f033e18541dd84df1791324e3f9872f1139314e23a8c53177d2f265e4829f127606e44628c918c820832647c68901b932360de881f17e1322e148800913f532263dd848e97af13545eb4c8794ce2e4426e8790990b29a4535864c95ab273456b83110b720f2424782d118822b52641cb9f129d3206245818e98ff114436b4c7d95fe123a616cc2d04d531ee5d8869298f3148437f81f6987730ec3f24c779206217c2374be797ce154263ac7ab0dba1252639c09707562aec2cb4c0d880e1a7c3b583a4958f11d4115828f0c2a0d1c203829f074a14b43b58ac698c30fbc569851506a229e46304c5d987e14541f783110b720f2424782d10f76317433f4c57973e315a601c4a518052b9e0be8ae6985f30bc00b4abf957e150a56bcc0d15ad30c6618824a95a72b4c2bb4c71981a118a637c5b30636078a560c4751581316662c87d2979327345e44adb981a273456d4c6d918a24ec14f4c6b84d631a6267866a98cf2a4c54b82cc98cb0c6c2654c218c1610a46104a0b9752183450581a698c70e8419b837298c30a7c3f28c5f868e30ea62eca9f154a0eac14f87e50a5a1904203893b118930b61b68c2c98b71de41d74bbf95022bfc5df829e98b31a7c3b5869698af279c4f58002945f2e745174c55863616ca620c9f5153e2a8c1d5869f18821f92629cac3080e18541dd89cd15aa137c3f24ac388ea0e94296876b158531462038ac1874a14b43b58ac0989f2e5c3284c4d863622625a8ca2116a130fe5df829f153a1f9426f8c3f0755312e358871694e72a94539829e989311ac1fc4c478e1e196a622c60b1841310e12288cc98832ee426f8c3f8a5a0eec2038614987b190433f4c3b8776137a5f4cbe910e530e65b887da98132afc2a18c08986f0cdc1404acd971a2b3261acba101d52b3e469890e959b0df43388acd021a2b3a619cba1035930c64a08c2f84ee2b4e0a28c0d981a08f455fc029157e2b4c1474c2d8a4203e41fc8c2b8c161a8a60bcc170a4d30963058c249853182c1b68c278a420fe2612c23106c60182611cb010f1e00ca610c23100c1307e1a38abd012d307643387269837122c2f54c1991de2d842e44c1780ae1eac08f86dd092a0f3260ac3cd023e015a539ca9f07562b763f28abb15ba137a517ca2f14de29cc54b818a982703544344c118d1a02ec27c8918981f1bb42474c0d820e1f92605c3370625302626f87e4980f03541a84c05975e0fb2601c55715cf23740f285f7073e2b9a600c7c30ef12ffe5e9862297fb0c6c3f84bfb883e040a5fcc21d17ef1eac0c986dd0f352fd64fe837897e71ee44d1827497e32ae43db80cf15d20ffc346891909f202ec43980cb0f552fbe5e588d697db1a343d58919019613e443980ba97d71364354825097d3032c3d54be7864a04744054ad9975e20bc2a788fe95c7255c56c8ae297c32e4452e810517c12b2e3f58aca97cb285c50d8aea97c7219c0cb4be182aa1e425efc33707412f7626a8aca97b7219c1924bd98916128a5ebc6e315952f5615b8bd38e1e06ca5e8c5b3063600425e7c327083e002a579c31b12852b265798ac8979b22fc26c4bcb91f20812573c1790f9a05b45734bc994f629fc5e3c351037220b406a4bc587560a7c55d8bc3851e0d1a5e0cbb90d3d2b6e53d8a7f15b52efe115828f068e0eec26f87e4977b101c29683aa977706f404c87790f861a2448788d3091e145457f83ef06220f241b6852107f2182c35180f904d52ee649085fe95772aec0ae4abd957a023a570c0a115c12b963f78ae4976f17cc41f4acb84422b2a5dac08711452ece2c8828897631c0c1fd4baf81be1f125d6c4b703512eae1a08022975324cc3074ba7860e1dfa5d2c47f02d12e8e42b8536974308cc3534b9f8762027a5cec8b90b492e6e15087209733105407d4b9786aa00ea5cac8f70ba12e4e22a8136972320842844b8f83fe19ba5c6c37b00d12e2e253819a97130cb40094b87927a18625c2c30b0f092e0e43185489703090c35c4b7f877e02a25bec171159d2dee42e8ace96f314fc5674b7784722b3a5bac6af159d2dce2f981f496e32b3c1cc856094cf299c5674b6f89662b3a5b6c01f159d2dae4978ace96d30c145674b678ef62b3a5b2c165159d2d8e1378ace96c32b3c36f8acc96bf2b3c1f48acc96bb2b3c0668acc96b72b3c0cc8acc96b32b3c1948acc96af2b3c30b8acc96ab2b3c34a856096a7159c5674b518be624da5a7c5f308560c7a5a6c63915992d2e1ad8acc969301045664b4791f62b325a2c5d715992d0e16d8acc96832b34012825e9387270c5664b3f959a184412f4b3d91762b3259dc5a715992ce61518acc966f1c8c5664b35882e) (ReplayFast.packedGroup 6 0xdb429083f915e231a438b8acb0dc62b2418483b302020d6451a8a1715f60b446748bc907ae2b8c26c8c5f1706334c52e8421160e0db42908a6b14da25c435b8d4b00c20ebc3bc87c30dfe1a2448788d3091e32bc5cd87cf03ee03fc38483a1066e18a45bf8554995f1c5c4ef8385128e32ca578c667060624b43e183af0d12018448780f511a632cc2474c5398a6199c4b889df0d6e0fb45788d4b17361f3c5da876f00c20ebc6578779103e1bfc56281f7064a03fc08e88410e112b0634f8bb904560a3c5f3848f11a6243c34487c30ef20c0c1d7866700c225c435b8d4a98a72c2463487170dc628d450b8afb05a22f240c08b0706da14841fc8a7b060624b43e183af0d12018448788d3091e32cc58a8b4d0f2a276c3c94ac588422dc436b815515892b0e38b842116e229ac53683ed15e22e6c3858bb50ede07dc36b80ff02aa1c246058ac4979334a45848c69136a27f415e88691792101c53f8a7b08ea2b0c6298ac1187e123c1b588d3121e1a243e1877906060ebc333806113be1a440dc8c05105a03d46034ce99a52256c5848acb0dc61c5c4da8b8315920c241d9810106b2334c52e842113fa2dc451a8a1715f60b4415e88691792101c66680bf19d22c245718309076610742108a5d17062b24080835919a62f443618a9b146a285c57d82d1063a2f1c57184d918be1adc27f8d07063a097405f8b9516222e7c5c18ac906120ecc080835919a6297421089fd15362dc451a8a1715f60b446668a6b14d2222c5bf855500220c9c18d841f0b66002c0eb8c85174610a45d580971a922cf45a3869f1a3206145dc89eb187e2eec40f86d702aa2ed45624bc78cce0c0c3e18689121e234c2478adb177e2ee434f8b7f017e2e545c18a6b14d21554008831b0b66075c642842917563522674c4751586314c5608ce9187e123c1b5881f11a6243c34487c301ba0c0c3338bc70e2e277c5358a6d07da2bc43e78bb50ede14bc0fb809701fe10a43848d4d001613dc6558ac49a9b107c2944bd1817e2e545c18a6b14d20b5c397855517a2075a6a5c9df10de1a441c24d49812e2cf45a3827b1a32281c1784d47970e155400883270636107c23484f7113a29143b44d0792e2341a6a2c9fd16e206cc265870f0636188c14a8d17149e1f6a6a1cb9100a6088c27a4d4197561bf2577cb5315dd340e57184d918be0a2c0bc4ce993fa2a7c23a8ac319d230fc6814c7b950229fc63d4d3f971a1c7269ecb8d082534ee5328b83070e09e42aa4d3994ca250c53382e5020a345a579caf30f3932be6968caf037934de4a18d3586361a92699c33d046134c622687c30caa1a22697cb4f066e1cc2672c27119c9329e363874106ea329a696c01d17970a1455dc15315af0764618cc3101660c4456b828f15760fbc5e585149807300c3d54d2b86220f22694c5ed1a4f020c692c4b112b711f4584c5a318d12bfe0998adf95be2bfc66f8b089797337c1684adf954a2bfa634c0370cd633325f8cbf10cd6133c50e826a95d32ba40bc4bf197e205e2563c615158e101a50dca1b18d22b7a50dca1b04d52ba667283ff15d12b7e5f8817895732b7c55c4ad593e227e456a4ce79a46339c26c4d239a462f2c4ad8d209a47255c68f88d69a4324545754d1f9a3e34840628835063d348669087a10eea0312690c001109e0c7a68fcd1f1a420004298831e9a431e8418080c49a3f03140a6831e9a3b2ecc12d4bc794fe29ec2088bc695c72f941028a1d1436175447c882515c6235a68dcce515d20ffc0bc4d19968e09ec2384d179722154268aca6d14d6344e5cc84be95df2e7c5378a69021e2de43a64ad787de2b5c57787e49a2329945d78b830a9e02240218d050aa9343e2b4831699bf27e44fb89f319bd2b865708250944b288c5128516996729ec53f8cb306a134365c382189a172cfc07089b103c134261b583ec994b26c459f876f06d61bac0f08ca507052b9e0658ae69a0f270c58886b703a9341660e81969a072eec1684d018d0e2d6444e4cff93ba18143f184a899fb23e42864cfb82b6277c1054cf99162198c4d44cf780de33d627e843e99e71fcc3a9839699e31cdc4874cef8d121f0a676c99903cd307e60f829e980302643448c0099d72e645358a6d051933a64f989f71581339e4bf8c5f01c61a3448c84f9017621cc06587aa95ff14541f78311016607640a98285003a14d43f387190d4609ac3058aff07f2123c29085b906d9339606787b71571338e5d9875f080a3312670c9cd19bf30fc66ecadd1781336e4da879f024a2c5420881e7045a0fb2563cac3158d336626781fa99af0a2c24a8c15982a149a62fc3090d5209425f3cbe718be2bfa66ac9dd0672034a669ca330b260e742de813d15d52f0e5338b910f212bf64fc8afd17860a7a668c737121e1a243e187ab0ef21b7404c8ccf837a141a666cbf102f1332e5338b91020a21b2562c86d0dad2aee5518a9f04562aec5dc8ac49993107c1934cc78d223012568c9c3172226c459b83f715a133161ea8b5b10ed330e57a81de9817302c1d04cc199622f445764be3864a2f8c5764cbf970e257c14c4cbd973e29bc5348c19122e311e62381b299771b8c5654cb9903e1b5a65bc22b0b2d32d6533855102321e42659c1b918e21bb2658ca6914d6075a657c23110a2182c07c83f904d61484583836c995b))) (q (ReplayFast.packedGroup 6 0x256c41d80dc9a4b349410d813095af04c456b8c4895772aec2c681f6991f07dc647895a979709ac3338bcb067a327a696c26b00c234b442880f8980709ac36b8cd9180530ae1358c2b01f1316662c83aa996f32dc04b4c31986213b42264e498caa1132699c66700c22f2c6994e478cce0184634892d075d3916333892d01312c2658483030ccd316e0308c5b18d132463f28c9103712afe3f28717157e137a61ecc3d0fc9390e41681b898e331c40dc4e4180660fbc30f4c7f80661eec3c74adf95be31fa4e7c67b11aa273a71fc67b070538f633d8742965313f41978b289c7713f40f54e3989fa156a71bc4fd00c538d627e808a954f04743a58aa69c6704744a84e31883e168407b4a83883e06545414a59883e03a452c4b4f883e1af45a74e2f883e1e22716c41f006138ae20f82e09c530c6c0568b4e9c4f0c6c10b4e25816e1ecc59449a9816e04ac4d44be7816e0ad45f34e23816e2362710c0b70b85387e05b81da93f722843d389fa9c3b228440b89a897eb22842258bf49c3722842334e199142082270bc8a10b7d385645082c29c27128431f8d7a9c2312840ba8b4e9c1f12844294acb866e00645654e0d866e140c5534e0b866e0b7c6bd4959866e1b944ac4e098b3a1cec4e749878b3a08544c34e078b3a009a702c59d1001380e2ce86ca9c03167422b4dff8b3a12b26fec505064627ea6fdc505002a2ca26fcc5050a3a261a6fbc50503e62fd26fac5050ffe2f9a6f9c5050bb137c628281149bdf1b0c11a82a69bdb1b0c1d9841c9bd71b0c45f8ae499fb235c2de83590279339646b85bd19fa33926f4c70f102a2a9a6f3c70f001e2a0a5b1c70f110a2d8a6f2c70f0b622d3a6f1c70f0ea9378638783e097bb08bc5ee4ddf8e9e2fd26eec81917e9376e0978bf49bb319945fa4dd78c662fd26eac18d13f5374e24f89fa9ba30f2c4e74dcf858e2ca26e6c1f11351372e22189a89b9304445f34dc78e662f9a6e2c4e717cd370e27f8be69b8320cc4c34dbf8296261a6dec1a1159536ee1fa8aca9b7304a45534db785962a9a6dac447154d36ce3eb8a589b6324046bd4daf808a35ea6d6c781118936ae0cf88689b531de404c4da7876604026d1c4591b4536964128da386fe2ae26d0cb830b660f0c0088421092533065ca8cc0997b2ea465e4c93970e324a66acbaf19a933fe5d78cfe99372e1c64d4c97973e325a5d0cba10fb1367e5cf80029b3b2ebc47f4d9b975e18f26cccbaf0bb5365e5d7835e9b2b2ea402a4d9397520bba5cccb99051936465cc84009b1f2e643844d8d9706124a6c5cb8310e136265c185549b0f2e0c3cc4d85935a200a6c1cbab0b1136064b984529aff2c4c35f4d7d9746083a6bdc9890eb92e365c687e89af32e340df4d77971a134a6bacbb308e135ce5cf84489ae32ecc3664d6f973e1d326b6cb9f025935ae5cf82cc9ad32ea42fa4d6797521da26b2cb87072d358e5c380809ac32ea42374d5f972a0da26aecb951215356e5ca81d69ab32e540244d57970e162a6aacb9509d125664ac83ea9aa72ecc48e4d51971a08026a7cb8d027132ae5da858297772eac3b94d19976615726a4cbb3018132165d489309a0f2e1c14c4bc79752069a5e8cba90969301e5d4833e987f2e7c0c24caf97660bc2578cb99076d314e5d780d299a72ebc2544ac99752183262fcba900412b165ca851e957b2ebc3754cb393a21e4a561cb8310792f764ff871298132e643564c8d96aa0192663cb950c992b2e4ff89249a872cfc6a14b0194e22e944114d1794ce345a685cb911a15332e5308cca97cf270c0ea4cb1972a32c265acb911969319e5cf8c6695ef2e4457b4c19973e3062662cbb319892f265c38d0097eb2d045fa4cd7973e1e8c593849a97e72ebc5f94be194ce2f82643cb6b190d317656a8c5c9a3f347c1b74ce994ce2dac68b4adb95b633a42478cd703ed2ee65d782dc977f2e6445b881b035614f2661c9991672330a56dcbaf0f3e2a6c56d8bbf17721a7c5e48be71602277c348827506d62b2a580cb0902f229fc580879f198e02646468bc915362b6c5df8bb90d3e30245d78a35160e0db42908bdd0cce1b8c18189b506d629742c986ff1586276c6594acb8dc62b2a663ca35160e0db429083f9125a199c5f38bc9175e277c34884a9136a1b8c5654be797922a6c56d8bbf17721a7c51a8b0706da14841fc85b515961b8c4da8be7013224b433389df198d2f9e5848bb50fca2f9c55e8a9b13fa2b6c5df8bb90d3e14bc04b8b7514ba1dbc53f8b010f5630245d78b71175228d4583836d02f206f46468507158a1b7431184950e1e0f34204811f00ae149c1458c5f159226b44ef87db0cce1ed4560830295932c2454d8adb177e2ee434f8acb0b26297437189b50b6a2f2453f8b0118122ebc51a8b0706da14846028ac30d221bfc1818666958304c441d87c2979303d46594ce98c9e26d4385879f13be0ea46024cd792b628d4583836d0a4205e450b80dd0dfe1a243bc890f0132234c0de87ab05a2141c36e8afb99ae2bea62fcb0918d21c5c56586e3153628d450b8afb05a22b8c26c8c5f0fca33a45e483d7158231a45648309076604041ac8a35142e2bec1688acb0dc61c5c6748bc907ae26d45c18cd314ba2b8c26c8c5f160e0db42908ccd14d629b41b58c53161231a46748717146a285c57d82d1160e) (q (ReplayFast.packedGroup 6 0x35f46938b0300f216041c98c4317a638cc79b8bab1eca2a047868dab18da239c64c8f57095e0bec7594f6588ea32dc63a8c99182a0afc76f89b71c7a25f44bf8cc29ec7108463f4f61877a2d2c6eb4f5f936232ea7aecb0d12e2370a5afc40b1add2d764f28dd694b329bc534800b0c4629645e98b5d16be35ba7adc7f503bd3d6658f8dc299333cdc5378a6916f20cec6b78b591eae3c346d58a81176a1bd417d8d1d18961f4464c4f57936e39aa79dcc4306763cda7a8cc7d0b720db46138ba314de29a47a881bd1b5233bc51a8a3b038e29045678dad01ae248c7898f3b1c913d565518a9f1ea73d346204f5198fa141c60b8cef1b52141c63e8ae31476071c5208f3d1d553d367a68bc49e8f333460b8cef1b523aec51a81c718ea3ca47a34c17946a305c5674f4f98e632dc7a6c9ef17813d2e4d78cc29e9326ec6694f47959e33bc5718ded17d62c345848f4592e2231c6e14f4393621f1c7344f41895e0bec79fcbc117793aae7558dec9e7b333475d8a35174629bc53480d712463c4c6938f3b98322c0c61b834c9e7329fc53d8f1e9e6f29ac5348d5f0836355279ac12519ea3cbc39e8e6a9e672afc63c8f3193be193c6024f2f88ea12bc17d8c509e5b31f453f8a7b095e0bec6708c71181d3cae2838acf180330040de4f29982a3942793c95d1b493c9650e8be5142e3a7667e895512ae3a72791ce5118ea3052790c9cd18e22b4a579ca5b16da1f442be8d1d15e63bda78fc9cd1e3b31c46074f1b94fe3b1278ccc4316fe32c278bcc151e2b36a46678c749e272c1c1b68ccd1a4a2b0462ccc59159d3c463218da49d973c3453f8a7b1d9531fe7868a7f1c8631fa787c9bb0752334a786cccd19e231246778c589e1729bc5348b7d1ae5324665f81de9b5736ac53f8c909e132bfc60a8e9e9e0f28cc5188de49e0b29dc6074f039d5e24e44c18981146628c46908e4d17dd3c0656a8add0a293bfe66f85149dfb24540288d1f1c213b3e4c88ece9df716b42578dd69df330ec563879f135a2f146708a8f19762afc4da869101ea342277bc46d1cc13bd653b8c709de729f46384ef18686399a777cadf18e93bb651a8e0c9dd72c5c54c831b047e0292774cd4917fa2ee2773ce4f1bd6222c5704c698ede069466e4d7d98b633bc51a8ace9b3f320c6cf8d7d07a60b8c7018b9c9afb320c6cf83d31af92c2e5858c689dcb31b461e4ec396963b0a771cac118b53b862b68c069dbf39445f54edd92aa3b6e48a8e58989328d46244ed98fc63a1276bc8e713ca16b422d8dd7164239aa76ac54717e93b4e5a68e849da31adc767c97107093b3656583731acd325623a8c949d972734764ce4318253b1e5de89f517813b166388e409d87367c64b83d317393b065f48c1098b336a475d4dad98562b8c757893913023932750cea113f227dc4f98dad18da2a745508c589d7f27144e38bc70c6e2f4275ec9811c9e2b8275dc1bd18d6141c60bcc171d4d3ae66258c4119cb33945e24eb78a0e305a756cc1518563ab275ac9f713e63ace65b8c7319cb2a6c5e04eb19d62260c4c08a31038e13746728adf1d562faa758ceaf1272260c4c08a31020a39346724a1999ca28642de85d50279286650a8a1915d53abe6878ca69d5b141c63a4eab982e3942754c141134e20aa753c9811a053a967288bea9d4726144c18d1f176f077c5db4ea193ee27cc23a8c509d3f260c4c08e51146628c46908beb17dd351e5d487f31a8d368e02884371012235c2de82350e4a18d46d14bb7922a01445db4c7794c62ea463b4da580a210dc40488d706b2369274ec051086e20242de803f1b4533ce5c38b6719e53a6e59f8b91068613d2651cbaf14be328a56cca8f14be2b62659cb150cf600346594e99933619ec2ac88de9d2f259433d80391b013a5658a84fd128a32ca749cb1709fa191c2f04c3993fa04744598c389b0b107c15c8d849d232c5c05b87f90bc13a3e58a85050c4a32ca746c9fd0e1e102461c4e8b95321c3c35a80a49d132c540c88cb29d0f2c5418a8cb29d0b2c540c08cb29d072c5c0e785e09d03266c12b88de9aff25d44358d7e9cff25942e78d809cfb27f40488c389cf727f42cd8c389cf316dc6c24d01838e2e1c33a844f1a01338e1d6876119c532a65c88729195139de54a8bb104512bd64cc8af49ceb2e4c3d64c4f9396313a739c9e91762184a738c9c5174a1e0a737c9e917621212736cb3f17221962735cb3f1722014a734cb3f17220dc2733cb3f17220782732cb3f172213d2731cb8b097939865c88a670921397e5c88a6710d939765c88a6702ed396e5d28a71040529d65388ba50ce52e5e5368b9714ea091a5cecb9d12f623925a8c973083e12ec5a84e5980a210dc40485d51b49395e4b987cb16a12dce5c98a6916e52ae648a880911122ae2646c9d1023a20746464e5593a20c6c0fc8c8c9ca72744387866919192bfe3d5819315fe15a43154ae78f562b9c0c94d0f8f562bfc6874ca7994e05e2728c17905160c22727c17907fe120a726c2510d8614ec20e4ae584a21b0c3548ae49c97094429d81009883310414f4ad386a200cc376878e9a570d441688ad31a5533661a8803315a6187a607cc0f06a1304e60983509a4f0b442268d2711a60132617c2d1006630bc1e44c9f85a20fbc6954acf959e0b42624cd29057a0b424adc13103ee) (ReplayFast.packedGroup 6 0x36b66228f190fbe01e45818e491f163c946f7876d1b5a2b027c6c1bd0a0e31d460a8e510fe63e1a7c5cc7d154a2c1c1b68c271ec62e8c7c08e449f132c445604f8798762b1c4738a81188225f45718a1d17ca369c6f68cfd161a2cd44de896d1b8639ac6a18a0519b93e167c28ae31dbe305478a8f8715c63b7c7b28c149f0f3dd449c8f8515c63b7c60a8f631e1a36ac5408c6d1e8e239c7c381c70842393463f8b3502ce39ac4d88cba9f0f3dd449c8f8515c63cec7b481c71c993c567658f391eee33bc78a4d259876337c5cd8ba3150229ac5378a6902b6089c4218abf1e363ddc6be8f190fbe18c460c8d2504f61db460f8d2716da0b9419d8d55198a352415b87d116ea37a27c1c33b1aa93e167ba89391c962b8c76f8f851f0631f42dc836d184e2e8c7b18f251efe39127c2c1bd0a0e31d460a4f7f947a29046d48c7d0b720db46138b9b14d629b4534822701ca3dfc6224f839e4a2a945718edf182a31d428381bd160e0db47b18ba31f022a94583836d184e2b8c76f8c1518ea141c72281bc9f0328f45208da9184e2e6c5358a6d14d2089c0728c451eff31e479ecd8f044a31545bf8d5a9ec73d8c79e8f7f13f63dfc4bf897d1eea24e46d38e51182a31d428381bd1b5233bc7c087f31eb637ba7c0cf6319323dfc6d38a3513022b3c7288f3d1e363cb47be49fb93022a047868dab193231b45718f25137a25b479386610bde195c4888ac71e8e385c61d8c151ca227ec6f687f318fe3cbc7358e69163e37d405388c7191603845eb49fb9c2e26045868b351bea39ac6a18a0513f53df65408f0d1b5631b460a8f4711ce2ccc4db8e6a9b5b30645d28f5d1c893dfe5718edf182a3dfc79e8f6319323dd45408f0d1b5631b45718edf182a3d1c49c8e4b1e4a36a46778b7f10f22e8c5358a691b5a3cf47b18c991eea2a047868dab18da2b8c76f8c151e8e239c49c8e4b1e4a26f43598e4d0fe63c6c7968b331cd536b62dc8c1706da141c6138f77146a28ec56789c7130626144e28afd1ef22bcc6d68c450fe631fc62f8bb507ee1bd475a8c4b16de0cec6af83c50162306c7198f7c9eff06f42838c749efb358c7bdcb611a913de64c289830c86077a7bbccdf154a2b3a7bacd0f194d29c65678cee9e7b3cf460a8f7514e12bce27081de94e306f42838c749eeb2a047868dab1ec632646368f3d182a3d1c43c8ba315c636a46778f751b522a047868dab1ec632646368f3d182a3d1c3308eef14e23c9457989b91e4d2bce7b18c9918fa343c6538939154a30ec6d48ae315021ca45798f1a9eeb16e460b8f7515be271c4c089c519be3abc49c8a3f1476290426e87291c9a31fc491807518be392475a8bb516062db43428c8114b639827bacda919de28d45674af389ba2bcc7268b6d00ea307a579cd0f194e24e4583836d19de2e8c5718a8114de29a451f8a3b1482137472680d7124601d45608e49183e2c0c5bc86850b0232045e98c1915e62aac52d8e6095e72a045798de89ee7153c6c84a719ec6326463e8d0f194e24e45528b0706da30ec6778ba3150229bc5348a3f1476290426e87291bde3c6c06b892300ea2b047248c1f16062db45bc8a5b15e61a142c08c8117a637a47308aab18313dc623c83390f823aca7b3c64f18a53d1e7868dab158e3a8461d8c7518fa141c0de8da919de2b3c54f8aa319293cf65408f0d1b563d8c64c8c6d174633345718ea71ca23b7c6d38a35147e28ec5208f2512da3cf47b18e511b4e3c945718edf0cc23c9c4d98cba9e7b11d45638c3b18fa2b3c6778da9037a32e426e87291bda31fc586892300ea3cf46938cb7174a2c0c5b68df50d0a24446408f271356270473082e5189532667868ccd15c629fc53d89f9139a3b2c79c8c71154a30ec5678ac719de19846d481bd0a0e31d460a8e511dbe369c7928f27137a26cc65c8bd709ba37b458687291e8a2b4a793c96d12fe25f450e8a171e4e2b0a7b1cf0d14fe29ec7b18cdf154a30ec5638c99139a3ce46388acf19de36a40de850708423d1c5694c999ec630ec5408c4119322b745e08f67182a3dc47b18cdf154a30ec5408c9918822b745e08f67182a31d428381bd1b5233bc5678a711ec6337c5528c3b150232646208add17823d9c60a8c750a0e06f46d48cef159e2b1c4738f2d1eda32ea7b8c1051ddd3dbe4ef8c049edb26c47b5c0e11cd13da661d8a8118822b745e08ac711ce2cd46a189b119753d9e61d8ac711ce2a94583836d15c63b7c7a88421020a3d9c59a8d43136232ea7b3cb0d184e333456f8cb9037a36a46778c171e363d147224c999ec630ec5528f3b160e0db46138ac7199a2b8c7b28c151dbe3d447558105197239140de4f65820a3bba79dcf3b136232ea79dcc3b1e763d9456388e7095e2ccc7354f6588423c6a79dcc3b158e239c5528cdf15c62b3c6778da9037a141c63a8c151ca23b7c0e38ded166a2c347358a051b8625c45844eab8a8e3d72538c4211e353d465718e51038e37b27b1cf631ea22e945388ccd15c628ec0e38a41020a3aac63e85b906da309c5408f0d1b563b2c6368ba3199a305c567850715be271c57e8ebb1b5a3a84449892300ea21e46228e491d6a317c58186f500f23cec6254eab99de36a40de850719723aac6d481bd0a0e333475d8a811e1a36ac7658c6d18fa2e8c5718b3501ae224c49180751e26)))) (q (q (ReplayFast.packedGroup 6 0x3ca463a8f25182a394451e84dd1e2237b251ec99f13023d8c51a8acf19de36a40de850718ea30547288f291e4a28f4520897f12fa2b8c5358a6d182e27ec5cd884301ca089c6478d7d1b1e089462a8f7f12e21fcc63f8c3b158e36b47c08b0a9eff3c446f64f8196221adc6e1499f9ec63e147868dab15c62a047b28f25146a3b7c60a8f1518da3e2c7a38879133e2b8c76f8c1515023c346d58f1518da3d1c7b18f8b146a3d9479285b906da309c7c28f7512723e04421822718fe1fcc7268b3518ea141c0de8da9188a3dfc6778363159e2b044c1898518413e065718edf182a2a047868dab1e2a31b47a3887903da19847c58a3512de3d947c28f751272300472687f318fe3afc5678cef1b5206f42838c74933f267c63f88431f2a2b3c6778da9037a141c63a4c01937a2cd46008f3d92ee25d46834f95938e27145e34c17999a2b7c65c81bd1b52305c6774f8b9eee3e2c63a4f659eea24e47254f6395c631f45528f631eca25f44bf8f951e7a3c947c084dd14762c1c1b68c271c8928ee0de850718ea30547288f111bd93e0663e8aa5160e0db46138ccd197239140de4f3d98fa2a94583836d184e3ca42838e4503793e567ca8f651ec63cf479288431e361ca47ca8f631eca3cf479288431e36089c63e8aa5160e0db46138c3b158e33345718cb91dde06f460a8da9188a39447c087f306c637b456086b71eb93cf663e8c3b158e3dd449c8f2915be1ca426e8f1b1bde25765868f449f2b3d944bf897d1ec631f461d8ac70cc23e544b6895d18fa30ec56386611eea24e479e8f45161a28ec26e8def1e4e26cc65d4a3b95be3ca479389b319753cf663e8c3b158e198478d872915be3ca479389b3197525765eb89b3158625740ef4f959eca3d8c63e8aa5160e0db46138c3b158e3dd449c8f251e52141c56f81bd0e52137478d8def161a3d147224f659ec63dd449c8ae31dbe392c60a8f251dde13743598e4c9a6f34dc6bb4c019586259c788ca1d142e3c42610c1ed161e32fc0ef499f95c61ca476f8eef18293d8e63e8c3b158e239c5408f3918823d8c78d8f2d133e3db47ac8f251b4e3df4728499f9ec63c6c7ba89391c963c9463e8c3b158e239c79689bd166639aa7becf2d1e723df27b6c0a7118e2b745eb8f6d17813d8e63e8aa5160e0db46138c3b158e239c5408f3918823dd449c87f31ec63e1c7288c1518ea141c0de899f1bde27ec79289bd1ed2307c7228c7d154a2c1c1b68c2718413d8e3f98f7512722b8c7258e4d0d663c924cfc97f12fa3d6a610cf81044e30827b4cb371a8639ac5e0801b15b93e166668f8513023da44cf8f63146a04146004f63933e3da47b18f6518293d8e7b18f851ed2267c63e84211e3602745528b0706da309c61d8ac7199a3d440828f5d197239140de499f933e3c5460a8f94933f3e144c0899f1e7a3cec60a4f3d9e7a267c7b48f8513023d8c5cd8ba3199a2b8c7288da7146a28ec5208acf19de36a40de8cb909ba37b46928c7f106e248c6be8d271e3201e45814f3b946a26865678c751f1733bc7c585069ed716e41b68c271b5233bc7bb8c7f10863912692cb0d13022b3c677897d17ca287467e896d18762b1c6e18ba51a4a2c2279ec99f1ed23e144c08ccd146a1ca4600cacf180232e27c5cda90379267e7b48f8512fa3d8c5cd8ba31eea24e45408a1d14de29a45f28c7d154a30ec5838ac706da309c4cf8f691f1630543948eee9f173da47c2897d199a28745f28e511b4e1ca467e8cb91f1606f24cfcf1b106e02747ca8c1518ea3bbc28381bd1b5231146778a3b1482137478c87df00f22c0c7248603108e248c60f8ac11bde2de467e8d6f12da2c4c6e14f959f0a25fc4be8a1d17ca39446d38cfd0392077a7b4cf8513863d8c7868a7f14f63da44f389cd13da3b2c78a8c711876305456388e71f2a3d442108b0d166a2b4c6e78167133e39aa7cacf691e2a30547288da71f0a3b2c79c8f77154a25f44c08f63143a2f9467e86fb1afa2e6c5d18f951e7a03946474f699ed23e144c08f6b146a2b3c6778b089ed33da40de85071f0a26047b58a35159e3d8c4d08f3b18fe3e345cd84c1191e313463a8c14989b2e8c5358a6d1ea228ec5208a3d1246363c6938225189a2c0a7b4cf8513023dac7b189a11e7631fc0b385b906da309c5408f0d1b5631b46d48cef159e2a7c5518c9511ce3da458f8f5f1cd53da67a28e449e773dac7c68f3b1eee3da46778f171ea126862108f8c9ed73e347c28f63150231f461d8f3b158e310456e88e71782108478d8167013a3dac58f8d0b19753dae7a28dc317ae26847b54f8d9f0a26047c68a351f2a3e144c08f8d1ec63e3c51a8acf037a141c7948f931afa25f45f28a1d19fa2e6c5d180e51e7a323a7cbccef16113e565678cef16113cf65358a6d14d2290451e8f3c9f271bec7b14f299b4e31d47944f91983a36727c7c9811b5233bc51a8ace9b5b29ac5348b7f1ab53e367c28c7d18762b1c7b18f8d1e36059c04e8f591e4a369c7be8e509eb3239c4de896d1eb239aa7c6cc7d1f0a3e3463e8aa5160e0db46138c3b158e3e147b18b9b17463dd449c8a6f14d236a467787f3147629046d68a3d148228ec6d48cef18fa2a94583836d184e3d8c5cd8ba31eea24e45358a6d1f1e3e144bf897d15e53e3e7928def066a392458180791a9a363c63c81ab1c89) (q (ReplayFast.packedGroup 6 0x10ec01e840b1e3631f461d8ac71e72326453f8a9b15ba092420c85471b7635a46e18a7516262bbc73b4f8192e23e0273bccf31aca0b4c73b4faf9e4a26cc7d34fad99762a8c63e8aa5160e0db46138c3b158e19844d88fa71e52141c0de8e451f5731f461d8a811e722b1c4738c41197626c45518fa915ba2f045998d429f5325c465d89b11386239c2a389e51b862c9458f8dcb01da39927d3cf271e492a8e78d8f3918fa2a0461d8ae315463b7c60a8fa71a4a3bbc7cd8cba9f4f31f45718edf182a31d428381bd154a2c1c1b68c271f4e39127afc82f112a3d327cdcbb518fa30ec56388e715023ce462089b11ed239a460f80e104fa2f027d3cc7d1f4e2afc79c8ae31dbe305463a8507037a36a45528b0706da309c5408c3b18822b1c64c8cbb1476297462280bf1f3626d47af4f9b9dde3c5c1e28f9308520d8c60f8ac11f3a3e6c2978cdc9f272dfc6584fa78d9229945718edf182a326465d8fa7197631f479c8ae31dbe305463a8507037a30ec56388e7150231047ba893913623da460f8f9318fa30ec5408f39197626c456388e718823da460f86c915c63b7c60a8c991eea24e47d48c7d18762a0479c8cbb13622b1c4738c411ed2307c5b78b7f1f3d3ea67268b351a86399474d8bc1171e3e8457f4fa79dde3c5c1548fa514ae36745dc86ef1cbe002c6648b7f1a753e962c981551b163e8e5e78e5e9f273e4c1588e4c9f43092420c80e71d993e7e3648a651706164c6a34f9d93be31f461d8ac70f3e29fc53d89b518e2303c3f18b451d0a334c55e878b06d6375c6704f9b968e277c1de8f998c0a375a7c9cba31b5231f45528b0706da309c61d8ac704ba239c5408f39188226c47b18b351ed2350c60f8bc10c9210a456e8ac1188a2814587886f192d27ee13c8d8a956f2adc6b34a3b98fa2afc65d89b513be30ec563879f14fe29ec3488f7f18e2303c07a817b1a123a145008ce09e7b32ec63e8aa5160e0db46138c3b158e1e7c53f8a7b1b52311463c864f18e23e346074f8f94ca3dcc044815917b2362a551caa31f1e3dd449c8f3d1c961acc7924f3d98fa3ce478d8aa318ea141c0de8aa5160e0db46138c3b158e1e7c7ba893915c62a045358a7f14d229ec7258e4d1e4a3cf45da8a3b157e277c4e0815b19a63dfc5d58b7f188a31c43978d5f181e0adc3f18c1f04fa08446f44f3d92de31f479e8abf13be056c4fd4f8f98fa2a94583836d184e31d42838e45037934966928c409e2f32040aa8e5e9ebf31f461d8ac711ce3ce45408c4118d22ccc7354c4d8562307a5accb591a2d3e364ed80f5180934961c784651e9928ee63e8c3b158e239c5408f391882240c3af8eef183e26f47b44c218a5e181466e4f7f98fa30ec563879f14fe29ec66980f51e3927ee63e8c3b158e19844e08b7f15861e7c5408f391882326465d847718a630146348bab05fe3bbc60f8c8716d60ac44a18b05185229067bd8d56947b14946c84f3d92de31f463a8507037a36a45528b0706da309c61d8ac70cc229ac5368cbb13663de479e8ac301ca089c5bf8c79188a1cbc658873517be149407f8d8e9e7b297c4d98c7d18ea141c0de8da918762b1c4738aa5160e0db464c8a6b14da2e0442587110e3631e42a78d9102b221046408c1d19d2367477789ad167e30067328b1d1b953de64d98b9b0cba2b0c38d8c789427104478e49a38fa23922551cae3182a3b7a54fcc750a0e06f46d48cef159e2a7c5518f3e9ea31b8463c499f814e27746eb4f9588f20ce466e4c9999323e544bf897d1eb53e567ca899f1ea230544d18c991f2a267c7a88c15020a305c5408f0d1b563c5463684211f1631fc7a08f4711ce3d1458f8e6b136232ea4d1c5b906da309c63a85071c8a06f27c2ca35191d3d064c08c750a0e06f46d48cef159e2a7c7a04f959f2a31f461d8ac719323e145868f4517ae2a94583836d184e239c4cf8ccd020a268c4cf8c99020a31f461d8ac71f0a2c347ca8f45154a2c1c1b68c27199a3cb465c8e450379268e7b18cb91c8a06f27c2cf9518fa2a94583836d184e30ec563887911ce2a0479c8c411932267c7c28f51182a31d428381bd020a3bbc7968f6d180e3914736c8e71e8a2c9c58f8e6b1cda268c5098f6b9df633727cac99f08423c6a7cbc54715b9316603b814705ca3d3a64ccae31eea24e44cf81c71c9a28d464c8edf182a31d428381bd1b5233bc5678983130a3d6a7a0caa31e813d567aa89a0991f16e41b68ccd191e31e462c4c999eea24e45718c991dbe393463e8c1518762b1c473899f1f2e04147778f2d166a39ac4d88cba9f2f267c2108f1a9ee729ac53680891ee53d8e4d88b351cd532660e3899f933e32644c08f63146a2b3c7cb4c999ec63e145718f651e4a326451a87291dbe30547c58c7f1f2a3dac0de850718e93e565408f0d1b563c546368f4710f23e545678f789f233e444204f7999de36a40de850718e932667b18f651e4a3dd449c8ae3193228d476f8c151ef23d8c3f98f6b037a141c63a4f799c9a31d428381bd1b5233bc7bc8ace99333d8c60b8f651e4a3e147ba89391e1a36ac5718a811dbe326460a8c6d1f163d1c33081ed18022b8c76f8c151e8e21e451a8f850fe631fc75f8acf19de36a40de850718e930067268b351802259479e8f10933f3d8c571899f130225f44bf8a35159e33bc6d481bd0a0e) (ReplayFast.packedGroup 6 0x31f45528b0706da309c61d8ac70f3e29fc53d8b9b03d202fc63c8e470c9e3e346388c0e9f572e946e14c779f5a29745518c7d18762b1c5408f39188232647c08c77157e3eac6758b3d1f6a32ec4da89df18fa30ec5638aa31f023c6c5528b0706da3ce45718a81173607a405f8f3d037a141c63a8c151ca231344da8ac70f3e2b0463c86490c9e3eca626cc5b15b63dfc5e28eab0c0a31327dac59302aa397c0058cc916fe3622675cc7d1e7230ec5638a8118822a8c63b8abf1f56277c7c089711f5a29745c18cbb1e362a94583836d19322b8c6758c7d1e7230ec5638a8118822a8c63b8abf1f5632ec4da89df1f5a297478d8aa5193233345718b9b03d202fc79e81bd0a0e32e463a8f17182a102c01e843b1ca23ed44da89df18fa30ec5638aa31f023c6c3cf8aa5160e0db479c8ae3150229bc5348ac118f230643278ba50f6a314c7ae8bc50c0a39e46f64fb598b62b6c7bf8bc51b6e18147558419183e37b46b48aef14e933ae6758f17081600f421d8d671ac22e947ae8dc3164e2c4c7da8ba518fa30ec5638f39150229bc53487b51ade2f145bc8dd70c0a307a7dacac114ea36a40de850718ea30547288ded0b2603fc5b58d4715b60b5c62d4c4d989a37b27d9cc1f180a0bfc6294e7995de307a7d5ccbb136a239c7d48c6915ba39a40708bc098ef31f461d8ac715463e047d68a5d19763c6c64c86c918ee3eac63e8c3b158e2a8c7c08cbb1e36239c5528b0706da2a0479c8c4115c626c47d48f6915ba307c5e086490562350c5608b351b523adc6f64fab967a3c5c7d282a914ae367437782791cbe002c6648b7f1b1131de78d8fad0d9231f461d8ac715463e044b88a5d154a2c1c1b68c9915c62a0463b8f1b1f5a1b245518971197631f461d8ac711ce2a0479c8c41193226c47d48f6915ba2f1460f8bc1151e2dd46a18b1f1b862e947d54c7799d63c5c7d2843b0552295c6b38d611b3a31dc5d282491eba36dc6f687b51cf1266e0178f7996fa39f259ecba3154625fc4be8f1b18fa2a94583836d18762b1c0f68f39199a2b8c5408eef197230540de8e511b522b0432481d1183e37b459e8b0d19213ade0de8eb71ca139e67288ac1182a36a4667cccf18e933ae63e8c3b158e2a8c7c08fad14ba3c6c5528b0706da32646668ae314de29a47778cb9182a06f47288da90b262b046128e779bda3d745d28c479ac2311c60c4c2598fa2a945408a6f14d22d4c7d8cc63081610ec6b78d6716fa10646db4c6397b22dfc6c44fab9ac230e44054fad99762a8c78d8c7d154a2c1c1b68c2718762b1c3308c99199a29ac5368fad1f56391458481bd0a0e3ca463a8f251f5e30544d98e5118c631f45528b0706da309c7d58e45037a141c63a8c151ca22a8c7948f2512fe25f478d8ae31f622bcc723872f18493ec652f8aa318fa2a94583836d184e3eac72281bd0a0e3ca47928fad12fe25f464c8ccd1f623ce463e8aa5160e0db46138fab1c8a06f42838c75182a394465d8aa31e523c944d9896d18762b1c5848fad12fe25f478d88e71502310464c8f691f0e307c5a88ac115de1f7c6218dad15e6391a7d8ccb902aa397c579800b1e32391a631cabf011a31e407f85251b1e05645ef83731ace318c65c8a5b1e2d30967888dec98c72a8c78d8c7d18762b1c4738a811e7231047b48c4d1f0d2d465638b111b862e941208d61178a202c5478b7518713eae7d68cbb15463c6c63e8aa5160e0db46138c3b158e198464c8f811f562d447d58fad19762a8c78d8c7d1932297c6318c2518c62e8c63e8c3b158e2a8c7c0897f12fa3c6c5528b0706da07b479c8f7512722a0450e8a171e52141c0de8da9158219240e88c1f1bde2c3459e86b31f61309679289b3184a39dc78b8cea984b30ec5638f81154a2c1c1b68c270cc2333456f8cb91e5206f47928fa71b52089c6128ac096a32afc5a88f290a0e2b7c0aa81bd14b6397c6d48a3b00162b0462283631e312d46792815b1f5d39de61d8ac71f0219845528b0706da3c947d380e5044e31e44ad836318b533ae154815918fa2a94540854f15b233ac3f68db698c73eac65d8c6313663c947948e7715bd318e52f8fab18fa30ec5638aa31f023eb478d8661154a2c1c1b68c991502318c78b8e7708763c947d38d6701ca358420c80ff1b6e1ed44ad4c6395463c6c63e8c3b158e19845528b0706da32646668a6b14da2b7c65c8f29037a3c947d38da901ca31e42a780ff0a4a318c6c84c7795463c6c63e8c3b158e32645b58ce918ee250c5d28b051b8629145898d6498c7318c6b34fad99762a8c63e8aa5160e0db46138c3b158e19845cd8faf1e52141c0de8e4515462e6c7d68c7d18762b1c3308cbb1f5e3ca456f8a5b1932055472f800b16a23c5c2058507037a36a453389c31e362a94583836d184e29bc5348a7b12e23e045608e79154631f461d8ac70cc232ec5cd8faf1e52141c0de8da9154a2c1c1b68f81158225c47d68adf12fe25f478d81ed1e723dd449c8a81143a285c7bc8e77174607443248def183e2c3459e8fb09cf32afc51d89df136a31141b18c19174a1ed46e18e79164a29644cd8dca9f6332fc6d14e7795463ca428381bd1b5231f45528b0706da30ec5638f811582296c64c8f7502aa397c4a18b051e2e102c78d8939150229bc5348c19174a1ed47ae8db71bde2dac551897100b6))) (q (q (ReplayFast.packedGroup 6 0x35ba688cc7d18762b1c0928d1117563e4a506cb9d1f5a31f461d8ac71e8a2c3458f8b27118e36745518abf1a06299418e8879154a2c1c1b68a811e72310464c8a0d173a25fc4be8fad18fa30ec5638f4503be2c3458f8b131f02231c6ce8aa3157e340c5328ba9154a32645408b5916da345c69c800b0c460c4c6328cc91bc6164c6518fad175231f461d8ac710f22a0479c8c4114de29a45bc8d731ade396c5d18a9b17fd328e5808cd71c1a328c63e8aa5160e0db45608aa3157e0f3c62d8c7d18762b1c1eb8f3914fe29ec56e89e51d9e05ec6388c0e9947362c52b8ca2941b307c6108add178a2f04547884d1416317c5d1857b0dc228346a98bab13463c5c68849a394ca0f141548f371772268c62d4f0b89ca3552688cc7d154a2c1c1b68c27199a2b8c65c8eef037a30546d48c451ca231e41e78ded05ae34424d1c4fb18f1335e5478b751d192d6663e8c3b158e04945528b0706da33345718cb91dde06f460a8da91ca22b046f68b7915de2dbc08780ef1c6635245d58f93935e2bd25cecd9d18fa3eb45518abf1a0629945528b0706da309c61d8ac7063a3ce45408c4119322b8c53f8a7b1dbe305463a8eef0a0e06f46d48b9d17360e8c2608c4518f2370460f8c2116762b746388bc1181e213414e8b451aea2e8c7c98f1707892e7663e8f3915c63b7c60a8c750a0e06f46d48d9d1dde3eb45518abf1a0629945528b0706da2a0461d8c41158e32645ce8f3918fa36745718edf182a3bbc7d68aa3157e340c5328c3b19322a045b68d1719022d645d285ad178a2a3c5ba8e7c96b331f47d68aa3157e340c5328c991b3a2b8c76f8c151dde2db468b89890016332469c8c65062605542c98b5918fa3ce45718edf182a31d428381bd1b5233bc7d68aa5160e0db46138c3b158e21e412e83d71502310466f8f75127213ec1e78c79188a335c5608aef1c9a224c5058bc717822e9c3d8824913452d665bf8d88973b307c6108add178a2f045478b9d174a109c5608b7d187239f40778c8116b23c2a6e0ca6516da345c0058d4d1ee52e767d6884d18fa2b8c76f8c1518ea141c0de8da919de30ec5638879154a2c1c64c8f751272282c62f80750c062e9c7268e4919d20b4c0aa85931c160c4a4d1c9a3159525ee5778ac092d71ec47244cd7895621bc5e38ea919ae1ec44b5897b173a38e46e04bff94162f026cecfad15023ce463e8c3b18822b1c4d88f2d19d63e240708b2117822b742d68b5c9a0731f47d68aa3157e2a94583836d18762b1c64c8f751272340c7a288c71f022c4c58f8b0d1f1236747948def0a0e2b7c5b581bd1b522b0469d8a6317fd36767d68c7d18762b1c3308d9d1f5d340e63e8f391a06305463a8507037a36a46778fad154a2c1c1b68c2718762b1c43c855f0cc22a046208c991eea24e45358a6d14be392c792896f1366210c5618b8112ce212c38d8c790a9e33ac7778f1702b234546c88ba7117a0a9402c8bc11c92311417c8af3190a25dc4bd8a0718692ffe5ff8d169a773eb463e8aa5160e0db46138c3b158e21e45408f39188229bc5348aef183e308456e8bc517822df46b78ba30ff6282c1d18c449b3b210c7924f899f5a31f461d8ac711ce26c47968e6a954731f461d8ac70f3e2a0479c8c4114fe29ec2958f95136a277c6298cd306d631c45e08c0f15ba275c2d68dd699d73eb463e8c3b158e239c7968e68984316b44f2892718413eae7d58c4098432d0c6eb4f9996863e627ceca811e7231f461d8c4118423e727cbc971136a239c6348e6b1cd22c7c0708dc31f2e2f02793cf251382056c7934c259e4a089c7d74c7792fe25f45718da71bda3c447924f9b93623da27d6cf1b18fa2a94583836d184e2a0479c8c3b1882333465d8fad176a34947cd8cb9037a39147af8abf1f3a3eac60f4fad9e3631f45528b0706da309c64c8ccd1f5a297463b8e45037a164c6128cb902aa397c0058cc919d63eb452e8c9918fa2a94583836d184e31dc72281bd199a309465c8aa302aa397c0058cc91e2e0aa40a78f89161232ec78d8c3b158e2a0453f8a7b0d923e9452b89731b3a2ee41248d3b0bd236dc4cd8ac11622370c5d28e7d16ea3502675cabf19d62dfc6c44fab84fa08447a64f5f9ebe3102612cf8917463ce463e8aa5160e0db46138c771c8a06f42838c75182a39445848cbb154625fc4be8f1b18762b1c47381ed1502310457189b11ed2307c32482b1158237b45888b3519213e267d68aa318fa2a94583836d184e31dc72281bd1612297465d8f1b18762b1c64c8ccd15023e247d68aa318fa2a94583836d184e31dc72281bd0a0e31d460a85931ca22c2452e8f1b18762b1c64c8ccd15c629bc53486c9184a3c6c7d686c918fa2a94583836d184e31dc72281bd14ba2a8c61d8ac7193233345888fab1e363eb43648aa31e7231f42c98a5d197630ec56388e71502310464c89b11ed2307c5a889731b162f6421d8d6708322f045998d429f5732e478b8fa5087625cc7d58d60984b2b046128ded161a2cf465d8c7d18762b1c4738a811e72310464c8d1b182226c47b48b35183e350c7328e9b17822e3c7d08bf6967b32e478b8fa5081625cc7d58c189f132afc4da8ceb1f1231f461d8ac711ce2a0479c8c4118d22ccc7354f8999723c5c7d2843b12e6359c6b08419174a36dc6e187b51f1133ae65d89b51612) (ReplayFast.packedGroup 6 0x306c2054f2b9eea24e47258f2913023caa7d7cae31ca23b7c6d38fae9f4f3c944de8fa698a311d40d2876f18a129c62dc836d184e33347228b091d7629c277dc9e51df530de23a89bf1cd6350c0d28c509ab71cbc6ad49b9997626fc473879f1cd205846294f8d9e1a29fc53d81e9017e323c6be864f1f1a3b22600ccbb167e19844738ac310961c446004d7d8b720db46138ccd188a3aec6be4bbf99de2b3c4e38983130a272c5df81de9f5b297c65d89b1167e362c5358a6d0cc2239c5618b8110961c4438d8e65191e2c7432e854f1b9636444d68f9099cb310417d84af19c939264db8b331a85362e63e8a811e7230ec6c58e491f122afc7d68bb51b3a307c4dc8bd7136a2a94583836d184e2b1c3cf8c4115c629fc53d8e45037a141c63a8c151dbe34ec56e8bc106d631c460789db0fc62af269dcb43133d3e26620814700ee3d325e1c21d178526e663e8c3b15023ce46c58e491f5a3c346d58c6d13722b1c0a38f8918b126e655f8aa319753676620857d0a323d32793cae31b4e3c9c5f54f8998422f12724cc7d154a2c1c1b68c271c922f5c7c48e45037939267248d9d197539267d68e4907461d6c5cd89b918fa2a94583836d184e30ec5638ccd15c632e477781bd182a36a46228e511dbe3d147c08f5d16262b046f687fb1a760b5c3ef8c43196139267248d9d197539266c58bb51f5a31f461d8ac710f22a94583836d199a2b8c65c8eef037a30546d48e511dbe33bc7a288c71f022c4c5868ac918be2b046f68ba3174e0a4c69d8e49069a0b4c61b8b02937326e45ce81bd18fa2a94583836d184e39124dccfad1372210c7928da71efa3ca24dccd8b176a3eb463e8c3b158e239c5408f3918823dd449c89b9182a3bbc7368e4b1e4a26f47b48ed7183e2f143408cea937331f461d8ac70cc22b8c7288edf1b4e3e9c4dc8f2499d733ac55f4d8b9b1632ea7bece511efa2b7a7b5cae31ca23b7c6d38f2699d7277c63e8f391f5a2a0461d8c411f2a2b1c3cf88e7137e33ac7358c53164228447b54e6d90f2231c7368c5e9b1731f479c8a81187631047d68d8b183e33746818f6d14ba2d645cd8aa5160e0db46138ac7063a1e7c64c8a6b14fe29b453d8e45161206f47c48eb718163ce463e8aa5160e0db46138d031c8a06f42838c75182a32647d68f6d18762a046c58c1f14ba3e2475b8b09188233745ac8b9b158e21e45718f171f4a3b7c0ac8a571ef23dcc603848718f1302e55f89b50b2a31e46388089181e276c3f18b45157a35d45d68b2b1b22302c68b4d8b9a063db452e8b5917363eb463e8aa5160e0db46138c3b158e3ce464c8ae31502391458481bd0a0e3e2463a8b6d182a345c728800b190233245fd8d4d1b162c2452e8b9b184e3dcc63c84031c8e0cec4fd4d8b957e16542398c791c8e02246c58d8914ae25cc16b8edf1bda3de45868dc293f72ee46cc8a5713f53db65ac8d031f5a31f464c8f6d14b63c5c0ac8b9b154a2c1c1b68c2714d629b47228b09037a141c7948f250bf222ac55f8c790a9e28f2667cccf18293db663e8aa5160e0db46138d03173a39140de4b9d9f5a31f461d8ac711ce2a0479c8c41199a2b8c2838cb918ea3cb460a8b9d1eda3b7a5cecc7d18762b1c6668ae30a0e32e463a8f29182a3c947ac8ede96b33eb463e8c3b158e1e7c5408f39188229fc53d8b59157e3e544da8b9d1932340c5068a5d12f63c5c0ac8c7d16b22afc79c8fad150230ec6208f95158e21e45b68d1117462b245d28e7d12d62c22688c159078a26d463e8f39150230ec6208f95158e1e7c6888add12d627746698f7f17563cdc62d4b9d973a307a75bcc2715c6391475b8dc09cfb26d463e8c3b158e1e7c5408f3918822a945e08db706d62dd462989ad1cf925ee6818c7d154a2c1c1b68c271f1239140de4dc194ba01d46e08ded05d62f6c6744d158f1a3452506cd03141a31f45528b0706da309c2838e45037925ae4da8c3b158e1e7c5528b0706da2b7466a8bad0c9e31e445e85251a2934460028c7d18762b1c3cf8a811e7231045528bc11b6e0dac5ba8bf3175635225cecc71181e276c3f18cd296b3340c7d68c7d154a2c1c1b68c2718762b1c43c8a811e72310464c8ae314be2d647228b09037a141c63a8c151ca23e2478b8edf078a0564205859302aa397c311894306262c145ce8f3918fa2a94583836d184e39140de850718ea30547288b0919de3eb461d8ac710f22a046208d1112d62c246138a6b14d22e8c4bd8e47079e3e0a4b5ca0b178e2f045d382491a2a25ac5654b9d983e37045ce80a71ef22a3c5e24dc19612309c03a857b0f7a37b47238ac116d60b5c64d497b95c6224c255897b1bd93376493884d19b93e266668cb916663e225accd0318fa2a94583836d184e28342838e4503793de65d282ad014e2b047bc8bc49a232e940538cd7178925ae3e8896b18f1283663e8c3b158e19845718f2918ea3ebc60a8ede973b282c5648bc1124e2b72681cfad18fa30ec5638a811e72310464c8aa3157e340c6ce8b9d12fa25fc7a28f81164e2c4c58f8b0d03be28345cd83a30982344463e8aa5160e0db45358a6916b237045b68c7912b634e462d8c5506763c2a688cc1f18422b745e28bc1151e21346888a8f14ca31f461d8ac7063a2a94583836d14de29a478b815908160aa47b98bb912b62eac5be8d751746)) (q (ReplayFast.packedGroup 6 0x36bc5408f0d1b563dd449c8ae31dbe392c60a8c63189628d47668b9b108613047928c8f114e3dcc0ac8bd91bd13b366c58ae31dbe30546d789a11eea24e47258c17136219847b58f251d9a3dd449c8e4b0cc2362c60b89b1146a2b8c76f8c1513423dac79286cf199a13ec1e78c8f1afa2efc75d8f3a9d9b299451a8ae31dbe305443c86cf11ce362c64c8ecd1096058479d89c7138a272c62f8c09176a323c7c7854f1ee6295c7c84ecd9b16305c4d88b331cc93dae4b78ac312ce13440ef49a193063cea6d7ca811e1a36ac6368d8b14d629b46d78b9b13422b1c7a38c3b182a31fc7288da7146a3dac65d8a811e1a36ac63689a1158e30ec63f8f47182a2b8c76f8d8b182e3b346c58c1713422b1c61d8c7f15c62a047868dab18da3d1c60a8edf1a523ae451a8e511b4e36bc5cd8c991e4a30940728d7d191e03fc7cb897f12fa3c427cbcded0e5e359c27b8c431b593dae62587cf02b6323c79288a701fe363c0ac8bd9193229745bf8d88934332ec6c58daf1342056c3e78c17137e277c4738b9b15023c346d58c6d1ed630547c58c7f1f2e26047d68e6b1cd238740708a9e9f2f362c7ba893914d629b47258f25146a323c45380ff1b1e05645ec8de89ed7362c6d789a10d2235f43e78c170cc22e6c5718a811dbe3dac51a8c8f114e3e5c7c08d8b146a3c4c5358a6d01fe0d8c6c7822518aa36b27cbcc7f18763e5c6204de9993229745bf8d88934332ec6d78a811e1a36ac6c589a1182a3e2c6318c7f18962a047868dab18da37a46c58981182a239c60b8fa91c922a7a4d0cd8b182e239c3308daf17362b8c5408ea71ca23b7c6d38f81146a26847898acf1ed23c9461280e51afa323c65e8c7f18763e1c6208b0b1f3636b460f8f59056d37a65cd8ae31eea24e47258de91e4a28d460a8d8b182e2ccc63a8507037a36a46778acf130626146c98a351b16305447389b11cca31d428381bd1b5233bc5678e9b15fe39ac5da8093024a2d9c5bf8f9f1c261cbc75a8d7d0d3a33b26c9cf5b1c9937a66c58b9b1932089c0728d7d146a323c56cc0ff146a2a045358a6d0a4a363c347884117be378c60e837315b237a444a8d671b260d8c53a4f5997a62bba65eca351b163e047898c9906c603fc65e8ba51eb22ed46b38c6f1b5936be5408f0d1b5631b46c58c1715c636bc70c8afb197538667a38c151dbe32ec4b88a811e1a36ac6368c511d4226fc4ef8e191b8e046c15f84391c7e314c669836b1c12322c4eb85471bed371e4b88c5108ea26fc61b8e69163e03846e38c0d0a8e2a6c5de4e1d8a8e25c45908b1f1daa371a70ccc51137e2cfc70b8e19186e39a46298b1d0fba387257dcdaf1b16305c5718a8115f628d46c58f7d173a362c5408f0d1b5631b47be8f8b1b1628d460b89bf0f3e3cac73b8f251f1a277c7ba893915c626e45da81a501b21dbc7598e131c9a3eb44c189851eb52bee63f8c3b1f16310460a8f971dbd36ee2088ec89c27164c52e82b116de2dfc6a34e779b16305c4df89df12de30024d0ca3513413df63308d8b182e2b8c60a8edf1ed628d46c58c151f023c4c728879f11ce26fc4ef8a811e1a36ac6368c9915c629bc53489b91f5229742c98bb501b21dbc7be8eb3187619247c68fb11ced324659a8c909f5b06943b78a9e9b5f2a047868dab18da362c60b8ae31b5e3eb465d4daf958e3d1c61d8c4b182a31fc76f8cbb15023c346d58c6d1e8e30547288da71a523e9c766c6c914ca3ae451a89711e8e305472884751b16326457185931d9a164c3648a651d723c346d58ea11b1628d45678cef1b5206f428389711932346c6d784391f6233447894daf8b261b2453289b108ea30445998e6b1cca350c74d8b8f181a2fdc54d841904921d4c5de8daf1c26006c5fd843b1b7632dc6cc81231acd3b366f68b0d1d9a10e46fa8ba50a8e1adc5de8f1316fa2a3c746894b16fe3622766cb35161a26c475c8f0d1b563a846c58a35159e33bc6d481bd0a0e25c44bf897d08ea326468d8c111ec639946a18e9b171e30345fb8a9b083209245de8547003637d465b869b01ce077c7668ba3197d334635b8b111be93ae644a882f192934a67868dab1d4225c432b89b11222385c2f78b3f166639946a180ed1916151c4f28df5164a38724d0cea713413eb651a8a811e1a36ac6c58fad1ed23e2c63f8c6318962e745718d8b146a1b3c7ba89391a52164c3648a65146a362c64c8b7f1b1218a40088bdf18aa3dcc6478d5b1afa2efc0de850718e934a67268c750a0e06f46d48cef159e260c4c28f5a9f5b362c60b8a351e5619847d78f25182a3e2c63f89b1146a239c3308d8b1e1a36ac5408a7b12de300456189e3109639a45da8fad18963d544fc89f713e62a046948c131d7230f2694ca351a5205e450b82bd19a22bec1684b9d93022682736c895105e3cfa5dfcbbf1b51356e5358a691ab5318e57e8f549ed3362c60b89b1146a239c64c8ae3150230547288edf12e23e047898f69146a362c60a8f811e2639444738c991e1a36ac5718a811f5229742c98f7d18961b24631897f12fa3d6a631cded1f62318c44a882f1b6d3da663f8c3b18823da460f8e6d0a8e3aac6e18ded1626043c5778b7f16de2e72736cc3b1502239c6208add1c922f025cecb9d1aad3ec651a8a8114de29a45a981d11f613df65408c41178a2a6c7248bc0973b) (ReplayFast.packedGroup 6 0x13ec7c28bbf1d763cea65ac967196a02e421e8a5114de2e6c7868dab15c630547538edf12fa25fc4638d0d08ea2b1c62589af175215ec795880d1c2a163c5054ed393c63b4a5d4c8c71b5e321c3118de317a625cc5d48a3515023c346d58c6d1b16316465b8aef1e262c0443784ab1622335c6e48bbd14e6325a686cae31dbe231c7538daf190e250c582800b1a9a32043118b6b146a299c6c58c991502287443c8f811e8a3c4c5898d0d1aae29143a982d317463bac6938bc716c61ec45be8f851a2a36da65acdaf12ce298464c8593190e002c6648b7f1b0d39e67868a7f14f6167c7644a6f92ce362c5408a6f19762bf47aa8a351b162b8c60a8edf12ce29bc5638f811e262d4c3cf8daf16d62e6c64c8e79157e32d463f894303a22c145bf8d569cf32b8c60a8edf1b5e259c5308c9915023e24674862317a626bc73c4a6f9e1a36ac61d8c4b0d9231fa73cc97f12fa28d46c58a81158e04947c08f2b1cf23c4a5f1ca6119d20b5c5f14cf79e1a29fc53d80f51d9126ce4da8f71196e26cc67b8f2a9c3f2d046e54bc396ca2f0a4d9c9b51e1a29fc53d8c5319a6193c7218f8518260ddc07a8d7c9e572cec34e8af503bd364608481de94db29ac5368bad0c9e3e140448d909a0b36246828d9892db2db460f4cb5950231046d7896714c232645b58ce9196a2ed46928bc118fe2afc4ef89b512d9259e6c58f6512ce3cac792884314e13d966d38f651ca2260479d8c149e57362c5388d8b146a3cac792896715023c346d58c6d15c625bc4d986610bde244470f84751d423d1c0428c151ca23b7c4638cd11bea3c4c5898b0d14de37b24d9ca811e1a36ac63689b31e8e30547d78cba9dab298c68b8cb51da929be5d48a811e1a36ac6368daf14de29a4643862317a6378c5778cb714162e8c60c8d6f155e396a505ca0b1592249c6454ed5828e32526c7c4790672322a63bc47912db0dac62949679b16259c51a8f2b1e4a25b46c58a351e563c944b38a711b5e3c346d58a8102b631dc6c7496d98fe25b461d8daf1502056c6c78f89157d25b66c58a7098ef34944818c4a92cf362c51a8f2b1e4a259c5408f0d1b5631b46d78ae3197629c452d815512de26cc5638f471876305476f8faf0cae24446688f1318fe3d1c60a8e5108ea36bc64c8a6f14d231dc4b68ba50f6a37d45de8b2713ca3b524b6cc190816320472f8f6b871e119464a49b39b1628d47958f2514e232ec4d986611f5e30544d08f6a92cf362c5da8a351e563c946c78a351b163c346d589671d422b3c6778da9037a141c7958f2515c62a046368f47182a3b7c4b689c31ca22b1c61d8c7f08ea2ed46d78c991a3630445378a69197629c456189b314b605542f789111cbe3804311894317a62c146688f1318ee30645d287b51bea2ef45928b1316322c7c58689e51ade37b467c8b5b1aca33cc0d880ed170a353a579c9811e75363e5cd8a351b5e362c64c8a6b14da29c452d815502b6039472f8c8f001614946a68d911b1e153c07f8abf18fd353e6a78bf698ef074463b49678cc22b0a650cca117712e064c28f3a9587362c51a8f2b1e4a2ed46d78c9914d629b465d8a7113663ebc52d815512de2b0c60a8e5f1702259c38d8f8b1342002c6478c7f15e6353407f8d7d1236363a7c7cc4300152c7658e8b1b1b9536be6c58daf14e328d45384daf9b16305c7868ae314fe29ec6d789cd13e227d47658f1518e22a9461d8f77182a18545638cef1ca23b7c4738da91f0206f478985071f1e36bc7658c3b158e198478a8c1515c63b7c6c58aa51e56305c7d38d8b1b5e3b2c7bb8cef1b5206f42838aa518762b1c5718f15182a3b7c7c08f1312fe25f447381ed13ea27c47288c171a3630445378a69197626c47058ba513223d8c4bf897d15c62e8c0e88c911bd93d8e60c840b18363d8c61d8ac7176a3ec45da8c3b158e18546c58c9914de29a436481e9017e2afc6be80d915b631cc5de86491782306420c8bd30cb635a27d8c59314ba07b460a8e5119322b8c5378a691f6237b459a81df197e2e8c6234f639ec639ac6f68b2f16a633cc5fb4e0b936225c44738c991a3630445718a8114de29a47ae8dc31bda2c4c58f81d11d3639945fb8b8f19e61d4c0a8883917a630643da8eed0b26382a7d3cfa71e4a2e6c11380e51afa32f46474f8f95a63d145898b1f161a37b465d8c991a3630444d88ad11d363acc5fb8b6f15de043c3a9840b18363592705c4191c1536be6c58c171e1a36ac5718a8118da36bc7c78daf1b16305c76689df0dea14ac4dc4ecd9d9a32ea7c7c4751d423d1c7978c151dbe231c51a8f8f17360e8c6be8cbb12e230547288a811e1a36ac6368d8b15c629bc5348de90872388c6fa8b2716262c445868f411e2637b45de8b7d0ff636b45ea8d6e9f1f231c5408f0d1b5631b47a38c151ca23cbc75084751f1e28d446389711b162b8c5378a690872385c7118df50b1e2c9c5898b11161a317c5648f131bda2e9c1498ba31a4e0b4c7a08b03177a16045be8bd31add3e3e65d8de992e226c47358e6916422c7c0708be71b8a322c7a0c9e51bbd3b364738daf15023c346d58c6d1b16305c64c8d1b18222b8c4d88ecd13023d147c08ad116262c7c5868e6b1a863a6c7a084af1d6630547288ded146a2dbc5678f1319de2bbc0878da9081606f460d85071aca1d4c5fb4ecd9b16))))) (q (q (q (ReplayFast.packedGroup 6 0x51c03b8ec69e472b8c7918dec96b728d4583836d184e32ec5518e4499f3277c55e4eb393e227d47594f9d946a2c1c1b68c2719763e747224b199b162b8c0368ea4964b362c571888b1d492b0e4ba89791b9d3b4e4a38ed29f3327747cc4ac9843a3982557c9af147130665bb8a8d1dd1345638685331989348674e8d209dd705cc68b4a45969a276c3ca80f51d09325e2978dc986d62af2543cd1d150e3522505c17b14cd385633a854119353b664ed8b451db13d9e3e78f66975326bc14e8a389cb32db42ef8d169def296c77b4a199a46286275dcbcd14b230447274f299e523c9275ecc9f18761452624ce4114fa31c2687ca1b17e22bac76e8c6b1d8130f64e68f0d19b234326d5ccf11b56343461e8c88994f24e46878ca699e333c46778da918923aec75e495792aa24544ab8e5894df286c5f88ccc9dcb27347724ead92fe3ab47524a5997d230ac65c4a519c82336428a8411157d336666c8e41149729dc6384a4394862f226c8c64f1b213d864f28f609617266409289df1b76372c0d88cec9f5f27945008e8e92cf11d44b38cb715363eba597c5931b113bc65978ef09b3f315c6cf4cfb92de33ea51bc6f119293a6e5978e9a9b632c146d84bed97da37aa69bcbc316ca34da686cd0d1b5228dc6774d0d946228cc6908edd18d63b026a2cd451ad93d760a38c4a9a8f2e0c05f872f1a8d2fb65f68e4e977f278c6e54f2b93623caa65acbf718213d9e4ef89b51ecd333676e8d209eaf2ccc7ab4f0f93be1a447874d8f901a38846c7851118a5352e76e8aea936716b47a04f55998e31126c8c9df0a56314a609c52b19a5326e3838d889a2703cc689496d82761cbc5e44f3798d63b025f7cea711ce2f046348d0a9d8f27c47634cf78c2a30ea764c29d1d9128e65988a389cdb27dc4f98e6c9473216c6764f218dd219e46fc4e9b86863c8474d4d6b945e35aa51bc5b906da309c6e28acf146e28e46908edd19ee30ac2834edd9dba255c5f74dc59d3e305463a8c2b0a0d33de67b8981146a2b3a67bcc75182a3a92647ca3314623b745754959923e2562753cac718752bce6218d5e92cf2ef400d8cb69d17108c6d24b17962e3a2a570cbed15c13b065e68ec11c9d3dd648a8da495b32d4c0e88d569f5f058c6064f2b965e3a6a630ce210881256614d8958984b279c4f68dce95c3393c5704f279cca3c8631b8e669dbb3b745f74ce798d6339c50c8bcd17d230447274a199dba286275ecbed1d793abe757893913023932786cf0d14fe29ec7904daf8f3e239c65d8c6918a60a5c0b08b1d1ccd32662cf8f1c954b1c54533c9e31d09362e6c58a7114ce3b2c5528d8b18762b1c5718f15182a3b7c7c08f1312fe25f47288c991eb637b264cca671d96326455f8cbb136a36bc5338ecb19322afc61d8ac70cc23c5460a8e511b163c9c5384c999932309465d4c999b1629c2612cc2514ce3c5460a8e511d9630ec5638aa513da279c6c58ae31dbe270c7c08f13133226bc6d78ded161a2ce46e74daf95c6299c78a8c151dbe25fc4be8ecb18762b1c092861513ea27c46d78d8b1932321c63086231afa2f4c7958aef1d6530966128faf197530966c58a709f5f362c7b28f2514ce3b2c61d8ac70cc23c5460a8a7f18e2273464c8f0d15c629ec76f8faf184a2e6c42180e51afa2b4c56c8f8494cf362c5338f7512722b8c4b389a117022bcc7ad8e4c9f1b3c3453f8a7b1b75259e60a8ae31dbe299c7288ded12fe25f47ad4a6794ce36bc4b38a611932164c643800b19922dfc6c44c6185ae3182533cd8b14e2299c5cd896715023c346d58c6d1b1629fc53d89df1f1a35f41bb8cbb1f0a26d43278ea7182a3e2c7a3879f1b763012753c9671b163e346be8cbb14ce0ddc7c2864f136a106c4ef8b9b146a36bc64c8ae31d4e394476f8971191e231c67b8f1318c237b45868df51b89323e4b38d8b1f1a35f465d8a6706ee3e1432789b5017e277c5d78b9b146a2a0463f8c3b158e1e7c7c08c8f180a314c789800b17560bfc6218f3709ca307a647cdaf12ce29846c58c99150202fc1bb8c7f191e2afc32789df136a314c6028bb505fe25b468b4c6196d6321c6308c9a99ef231c4b889df162233446e2cdc5111a363c6294f8d9b163e347c58a6715023c346d58c6d1e8e1e7c0928cf713be2e6c53f8a7b197626d4602822d1c86304c0bd8e85164233b27c6cae3182a39447c68ded15c6305476f897d12fe36427c6ccbb15c6305476f8f8d118e25c44bf897d14ce277c5cd8a3512ce2a047868dab18da36bc6c58c871eaa188c23a8ac717a630ec4d98aef1e26352c5888be70c753e3665d8a67136a36bc5718c151dbe25c44bf897d173628d44b38a811e1a36ac6368d8b190e188c5e98f5508ea2b1c61d8c7f1f1a22340378cd119ea3c4c5778f2b196d3d5653389b515c6305476f89711386277c5cd879f13320ea46e582971809299e5cd8a351b5e259c5308a671b163c346d58ae315023d546c58a71146a259c5408f0d1b5631b46c58ccd196a3d1c63186cf189613ec65d8f85177e3aec79d4cb5996a2b8c60a8e511dbe37b44be897f1b213d566be83cf083602fc5388c4b157e164c5638afd1eaa31fc5678c151ca23b7c7c088c71e263d746f68c871a1a2c2c5258a5314a2296265accbb146a259c5408f0d1b5631b46c58ccd196a3d1c63186cf1896) (q (ReplayFast.packedGroup 6 0x3e346258c63182a3b247288b1919e6307c579cb6d1bda345c2d78af300153be61e78af89e2b2b6c78a8ef91f1631fc1e78af898ff2b6c78a8ef91f1626dc5cd8d8b15c631fc56d8f151df23e2c05f8af898ff31fc7868abf1d4a26345408c3b18823a9c53889df1b5d3e2e63e8f1b18d21b2455f4f1595b62c1c1b68c271502305478a8b33136e31b47a3812511ce3e2c63e8c6918ea2afc28386c9079e06f465d8f1b188a3cb464c8a3a9f172a0478a8c6d1e8e1e7c4db8f8b18c62be405f83cf06ee31fc6258f85197629c437a8d909477399c0498cec95b72b8c5bf8adb14763ec45928fb115b628ec5bf8af9136e2ccc5358a691b4229946c58b8914e2164c6c4862900222f7c62a8f731ab632c47c28ba30ff6241c75f8f129b43305477c8da11996004462a8d5b198e31fc5d58ea7024a2bd464f4da19b1629945c48a6b14d236845768c7f00223a9c62a8125198e2eac57a8c9e964b2c9460a8eaf15023c546368f47024a26dc57c8a651b162e245358a6913422e046618bab198e0f145ec8b2e9d5f3abc5678cef1b5206f42838f22964b2b8c7288b251bd93afe6c58a8114fe3c547c58c6d18463d1c31b8427098221e475f8bd10f62349a7d8ca3b15b62dfc6c58b8915c62a047d88c4b157e3b2c6318c151ca23be45928ded18fe2be46ad872f078a2f646658a5d1981332e5268cca9b43362c5c48d5b0e5e368452183c49f6328ec57c8a5d15b628ec4db8b33167e2dfc5718a6b14fe29a453d8fb112e633c460a8e51164a332c6f680111c4e31546588cc70b5e360a678ca7119762a0453f8a7b1e2a3e2c6368f47161633c251dcadb18fa28ec55f8c6998fa3ce45408c3b188231a44df8ea70f3e239c0928b331cce284c6768bef15ba277455e88b51975284e53f8a7b14252fbe4df8ea711ce31a4733879f17822fbc5088cf917ad28ee63e8c3b1e722b6c5408a3b1e9a3d5460f4a3b95b62ccc63e8ea711ce30ec79c8b7f150228ec7768a031e7231f461d8a811dda27bc5e28a8f16ea26dc5998a651d4e049459f8b0706da29fc53d8cbb17c2307461c8bb90f6a2eac57a8ced036231c46078f4b133231f475389651322372c60a89e31f4d3d2e7a58b4d158236a46678c9e9e9731f4753812515ea266456181de94073c6c6728d0b197528ee5408f3918fa30ec56d8f55183d3bb64db8b3313322a0479c8c7d187631047538b3f17822b747768bab1476280c5008f4a947726dc63e8ea711ce2ccc733812519da024c65d4f4b9e9625a64b489651b953d2e63e8ea713322b0c0928af503bd3bb65328be1049230746cc4f5598fa3a9c0928b33136e3d4c67688e714fe29ec65d809318e2399c607801b02c6338256dcadb14ca2dfc583836d184e362c5c48d1b18222b8c5408a1d142e3d545bf8eec9eab305c56f8f3918fa3a9c61d8c75024a3b0460a8cb91ca226447b181bd1b4e3d5460a8b5b19753d5660f8cbb135e332c0088b0518aa3d547a58a391bda2fdc3a98bc90b5e3a2c6224f4d98821bc43408f4c9eab2c1c1b68c2714d629a45d58c991ea92d6e4d78c7d1d4e049459d8f5315ea327a776ca6517c22f6c5328d8b17122a047768d8919760fc45ad8e5e97c3362c5c481970b2636225adc14700ee2a9a776ca651b162e243148eed02aa397a776ca81028e01dc7764adb95022b6c52e8b5b16fe2f8460a8a811e2a31b47a3879f024a29ec53f8a3b1f1636ec4dd8d8b171232ec5388a3913be37bc57f8d7d17861a440058c051a9a29b25adcb7f14ba2c1c1b68c2715c62a0450e8a17182e2b7c79c8c7d18ea30ec60a8ec11ca226447b18cb91b4e3d6c74581bd1bda31145ad8f9d1e36307c5b78fab0b26351a56dcc4b157e3b2c63e8c1718c630545308b7f17c12be67b28d7d08462be464f8acf182a33bc6d481bd0a0e31d251dcb7f160e0db46138d8b17122a0479c8c7d187631d428381bd1f3a39145ad8c1f14763c6c6ce8c4508523c5c1e28cb097c32b8c72889911ec63d6c6f68b6b1996065c5ed8be09997362c5c485931b11290e60d8a429bdf2dfc6c58b891bde164c6c44def96fe29ac53f8a6914f600440cb8c551c4e2f6c0aa8cc7196237bc6654fb196fe362c5c48a6b14fe29a453d8aed1982004462a8e27198e10b46c14def8b8a360a705ca7f14f6382c5098d7c9dff2dd47064ef99b162e145714fa798ea141c7d381bc9a572a046208d8b17123ba45e289ef17822adc1248d98956f1fc45fd8c2909ee2adc6624ee996ea2a3c7744f5394fe29ec14e8f1c9d7b26ec29589df1f2a334a64cca7f14f6326264fc9911ec6077a51aca35139a327c7798f531d79387e51a8c9f1d7a3c0470f8ac69deb28d475e4ec99d9233c26ddcdbb19e1308e6118cf095ab28d464f8ad50a2a3bcc4d68c3b158e3bd4695817b1df22d242cf8e849e2728d47894c2f946a16e46178eff1c8136ae51a8d2a95a72b4c6784c4b989636aa750cea11b55329e6538dee9b47329c6d14aa7946a2a9a6daca351b6936e651a8db89b6f28d46db4e0d946a3832725cca71c95349e51a8d26992328d464f4e4d994e3932636cc6d1b552b3e51a8ace960f28d45834f6395c625f4752499195c625fc7524e0b9cf20ea455f4fa7946a2c1c1b68c271c892e161038ea49a9f081c7524f5d9b562b1c7ae8c9499e736ac6368c591896367460f4ec79f12) (ReplayFast.packedGroup 6 0x2f9450b8da29d4f3ce475381251876362c5c48a8114722bfc5388ba30b5e337460f4ebd9d4e1e7c75e4f899d4e1e7c61d8a81176a3e2455f89df0a563d22567cf3912aa3a9c3cf8c3b1a362b6c5408acf176a3d7c5208abf1e52277c4dd8ec8959f2b3c4aa8ea71a362c1c1b68a7f14f63c5c63a8507037a36a4634836315823b4c6388c0e98d33ce478b8c7512aa3a9c0928c3b150232ec4d78a3915fe31a45b28b6915be3d5460f4c699e2e2b3c6348eef197626bc4aa8ea7024a28e457f821d1e2e31d428381bd1b522b3c4aa8ea70f3e346c583836d1b162e244d78c691dde39740058f191736246c4708f329d93056c6694c6998d23b2479c8c3b150231a47aa8abf183e297c19d8d2a9e2f2b6c60a8e511b4e3c5c7924acf95ba2b6c583836d184e31140de85071e5231d460a8f1692ab2b74583836d184e2554567895519de36a40de850718ea305464f4acf988a06f42838c75182a327a677ccdf15b62a046778acf1e723e547ad8c7514823c6c4a98adf1ea6284c6794f9599be33bc56789551f2a383466f8cef159e3ce45d58c3b15b62a045358a691aaa337c6778acf1e722eac61d8d8b17122a045358a6916d63d4c5098c1f157e16bc5318d170016310c5bf8d5e9aab2b7c7a98a13183e2afc5b785af12a63c6c4708d551a5602c439a8a4f183a38cc6cd8cc51a922ad477f4e0d98ea305464f4f959e722eac61d8adb1b162a0450e8be5142e3d4c5098c1f157e3e546c58b89150229ac53488e10852355478c873509ee17ec3188d67198a135c20c8e0d18f62dd45b48d489f2b3c6c6d18c9294833ce461d8a811a4a3d7c56f8c69157d3d6e79c8c3b15b62a0460a8ae314263c6c7af8abe9b4701b44138da292a7362c50e8be5142e116c1038da292ab25544a98bab18762b7456d8b0706da309c6c58b89150229ac50e8a6917ca285c5bf81c91eb63a747948ca71eca141c79c8f53142606f460f8abf188a3d345b785af1abe0f140588c1b1c6629026d1ce4b1d392b7656d842315ba392c2a28f249a372b6c68d8b0706da309c50e8be5142e368c56d8d1b160e0db46138f17182a31d428381bd0a8a31126d1ce9d1e52392c283897d12fe06f462284231b452b764be897f03bd3c5e0e48c9e94e32c145384ae39b162b8c7288edf1b4e3c5a538c75314e1324e6c58ae31c9a329c78bc6791e4933765408c3b1e723104753831d14fe29ec59d8cdd1aea31c45a28c0e94e32dfc5e44d1b97ae2b8c7608b0706da309c6c58b891a3630445408a6b14d229c47228f3918fa06f47538c3b0a0e04947948c75182a394476f86790ae20e0478d8ded197234943978b6b190e296c78b8943078a2c146498bab14263554764c8e1157d324e4d78a3917ee1d4c5bf8c9295b72c1c1b68a8115b62e6c7648f3918fa3a9c61d879f188232ec56e80bf079e0ddc78d8abf1f2a2a8c5848c790c9e284c5f94add95ba2c1c1b68c27143a285c7238e45037a141c63a8c151ca226447b18e8a95bb29fc53d8ec915ba278c6388c0e95bb32ec4d78ec914fe29ec56e8b0706da309c50e8a171eee3b2456d8c7d1c162afc3648f1b19762a0479c8c3b15c63b0475383d71e2a2e6c583836d184e2c647648c9902f62c547648c7d1d4e287450b8a6716422c8c5a4896919c23b2c7648f3918fa30ec5408ea702f6299c5a28c1f1da62b6c3648f1b15c60f5c0618f1517362c1c1b68d8b10aa1df41c28ac5131a258c64f8c151dde31d44308b6d1a72141c63281bd1b522b045778e4c9d973b2c7648adb0d923c6c27d8cbb18fa3a9c5cd8b0706da31e4370811310f21b3c0928ced03621a646e58af1181224ac2a68bd09d9736a40de850718ea30547288f631d952c666228c5b037a141c65c8c75182a394458c8b5b1bda307c5b58d3918ca2bbc56089471da23b7a7bbce471c8a06f42838c75182a39444c88f631d152b766388c0e9d17369c7454e0b99762a047648f3918fa30ec6208ea70f3e2b6c5cd8b0706da29fc53d8baf136a382c56e8ec914fe29ec4ed8c71181d2b766028cd31a12193c7ca8bc118e23c6c56e8c0f03d2280463c8c5b14162c22765cda71d153b265718ec916722b6c78a8b2b16762cc47658f7719de36a40de850718ea30547288ded1a3630445fb8ea70f3e3be455f8c3b19ee305c5308d8b171232ec5388bc312862c1457c80bf15020ddc66d8f85183e3d9c7b88c3c9d973be460b8a6114fe3b2c73c8d7d017e106c7c68c229d973b2c77c8c1714c2362c5c48d1b18222b8c5408c63182e3d1c4dd8b9b0f3e2be41bb8f8519763cc45384f4795023b2c6368d1b18222b8c23a8ea11e8e32dc5678c1519de39446d48ded037a141c5fb8a611b162e245e18943160a336c57c4c63989633cc57e8c63183e345c5678c15128633bc7288b051b5237b40de850717ee2be466dcd8b1712106c2d7875317913b2656d8f151df2305c5308b9b150229fc7648b9515f13b266be80bf06ee106c7c28cbb14e226bc76489af1b162e245718a6b14fe29a453d8ea719ee3ddc55f879f19de193c7b389df1b522ed46028cdb037a2eac2838c7118ea2b4c60a8f711ca22c645794ec99d96308c6368f8d1d923b2c4d78a81158e318c0928c1515ea327a764cc4b0c9e277c602879f00de3d1c67a8c1515ea327a7c6cecb1b162e245718a8114d629fc5348a7b1756))) (q (q (ReplayFast.packedGroup 6 0x2a0656d8fa306da309c615850718ea30545248a17193d3ce656d836b12a6277c7d1836d184e30ac2838c75182a39446d38a2f0a5e2af40378cf515ea2d8e48a8a491ee9397e0aa87291cbd254e48a895292b304ec4ac4f6b958e2e5c7b58e92945b28b45b149558a6630ea6f5cac70d4230ea65accb51bd528de5638b97146e3a4a68dc7151859326e364842119352b8e56d8fa306da309c6088be915c63114635496d889e25b2571c59f1859254e7d1836d184e39146a54f1b853a30b2567cac7172e3a4c2be851919293cee56d8f070c46321a6d2c7e318593a264d48e88934310446164b8195b63e8c1b68c271856141c63a8c151ca2369c51781c91ee9327e56d8fa306da309c615850718ea30547288ded1915285e56d8fa306da309c615850718ea30547288da7145e1fd47ba4a1d98763c962618c949a7f2b6c7d1836d184e30ac2838c75182a39446d38a31150b28cc74ece9d15d53d0e1398f429a972b6c50d8bf11e6e352a60cc0f5185935e656d8a331462384251bc681146d3d765d78ac7172e3a4c03b8f5c993b0a7478e4d2f95b628cc5188d2f193a2a6454a82ed05ea0d4c6bc4dc994fa2afa525cd6114953c167828d0c9ac334344f98f04985b34345638ab51802303a4fccadb13f2273463a8a4b18593b167258ae517d61fd46918f74949b1fd47ba4fa3958e3a8477a4d8d95b602fc3978541148e300c6d48c791b1a03fc6b34a478a821cbc16b80bf148d36267288ded199929264be8a0e985b30b42834a4794c236346b38a4714923e8c6c44d8d89ee196c6648d8c98db18545cb8c6c9b1b2b6c783850b07fa36345268c9a9e6b2b6c5da8bab153a2a6c299842d0c1230ec78f8c411782282423c876f1e6a3b146b08b6d1dd62a0c0054d6195b630ec6d5836d158e1e7c54e89df1376300c6028da917361f3c63c842101fe359c54184f69d8b3b146864f358a66182461d8dab06da309c563879f175627dc299860918762a6c54e8f1f18822f04563879f13be2eac79a86090a6630ec2168bab153a2e6c0ad852b1ac227f454d8ac70f3e27cc5d58c9118ba2f046388a4b0d4214cc4f18b8f191214bc65d89b51b9135861b68d609e6b342465d4dab93e636f46d54f1f9e3e34326b0cc3b158e31c46868adb1432303c7208ed31d8231ac6d48ac10f6a1ca46b04afd95b630aa6b0cb751ac210ec32d8c811d1a293c72c49f795b6277c4dd8c0502b63aec50c49f38c2a27cc4fb8afd153a2a8479f4dbd8c2a31c46488afd153a2a847614b8f9896379c57e8c909bb72b6c6358ec114dd30de4fa89ff13c32b1c64a8e92941f3a94645ca331462352a6e6cea519993a067408dcc9ba32b1c1d68c3a996b32d47274e2194be365a5c2cccd15b634340928ac7172e3a8477a836d184e30ac2838c75182a2ccc4db8c011d262e1456d8125158e2e5c7108dd118763a8477a836d184e30ac2838c75182a394448a8b33136e3a4c71e880f19ea1cf423a8edf1e0e125c64589ff1a8632544458ded195a259c65b8e67168a0a745078d5299172b6c0928ac7122a2e5c7508ef506da309c615850718ea305476f8f07146628c45a78e211ba239447498e3d101a3034645841913c22d2461b898f1116376c6f68d6912cd30de0928ac718762ccc4db8b971d2633d439e8c371cd639946258bb512ce2e3c46784c31b792e167208b851e6932b61088b7516de0ac45434ab5958e29dc61d4a2f95b62b1c7508ef506da309c7568d22999b28cc5188ccc9c873a944ab4b979a1a2734782cc011e0a30ea50fc8e1143d3a4e7498c6c962f2a6c54e8c0d18d93a4e53e8c3a984327cc6108ac71de93b0e51a8ee593e627dc79f4c89991229f455c8ee5139a307c75a8ef4994b1adc5888c829573343453e8a77181e36ac57e8c009dbb286476e81c9157138c648f829b1c612e465c88baf194934de52d821d1a6d315e62b89f31d8534264da8baf1a112a965a2817b15493a6e4d88e9a9eeb347c7ba4c8f930a323a748c9ed1d2125e64bc8e929d0727b47414a2d945a2c5a513ca27172d2afe6448abf1c8530ee6448c3b1c85379e55f8514980330ec28a4ab784fa2ada774c6811dd126f64de8c0097c708ec5f14c77936a31da775ca611dd538764f28e1c9a771f0469d499f8672267a778c9b11de13b1e763861499a325c46684cd78d02335a758cb911d613b6e6918eda943f2b6c2d786f11542287c5278a8d0492366426d87f11bce30a45174a1f95b62dbc2d786f11542287c55a8cad14be3062517c4c319892ad637881c502fe366c55a8cc4943f1bc446784c31b362ff46624d658b3e282a56ccab71b3135a656d827d05622dbc3f98419146228cc54d876304ce1f7c2e984f70c62359c6b48a7516a62b645bc8d65143e352416982e9145e35bc5428b731c2206da515ca2b145a34fa525cc91149636aa78ecd0d14f229f478e4ef3992214547798bc5187532266448d0d95b634327b2c9431852352263ecb3702c6342a66fcb371ccd2efe58a8bbe95b72b6c66f8c7d1eca3c9450e8a170392327c60a8b811342369266fcadb19be3cec56789af19752b3e56d8acf1e36254c5718c151dde346c4aa8f39150230ec6208ebd157e298c6c58b891f122f946498ce912862c1c1b68c2715ba31d428381bd188a3a9c65d4f3b9eca3cec7928c150392327a5f2cd8b143a) (ReplayFast.packedGroup 6 0x363c6d48c4515822df43fd8b531a7e298416b8d5702a20bac5e98bdb1ada2aac6744df392a614ac4ef8c2d1be627641c24e3f985a254c29589df1d422b1c5cb8f431bfa31dc71f82870a2211d47498bbd1be637c44da8e43145e317c2b686e11bf2313c4b8845f17ce276458f8f389e87254c4ef8df7169230b2797cc6b17d13cae5308d16956735245598d709c3b2b1c5cb8e9312a63a844d88e1d1e563cbc7a182bf1c4626cc5c28967146e37445638b971d263cac7978e1d1c863e8c1b68c271856141c63a8c1512a628bc75084751c4602146fa8e23170a2b1c5cb8e931e563cbc70e89531d423d0479582730f8e02145c28967146e37445638b971d263cbc61b8ee10ada2a3c5d18c5f17362f745cd8967186e2dd451b8dd1175a36643f88c291b3635225eecbdd176233143188bfb14be2ee27a0cdfd1e822d246164df59bf225c41038df519a22c9c5868f411b12376c6cd8bbd1bfa36a45478b751582043c6a4863117f6297c5dc8d971736153c7a88c5e936738fc62589df0a5631dc6698dfd185a275c4d94f43958e2e5c7498f2b1e5e38747218a2f1d423d0c6f48df8970b3cac70e8e4312a628bc75088c7131237e24b3cac7172e3a4c721847512ce32da795ce43158e3cac6258b851c3a2b1c6008e4118a22f646e88e911f460db46138c2b0a0e31d460a89151bb6366c6d48ee71ba23a444a989711f460db45638b971d2611d44458b0d19a237d4560854716f22ef46a48a8f156d3b9e6c48f251af2001255bce8d092d2f667d1836d184e30ac2838c75182a254c15886491bb636246d4888b19a22b02628ca2f1c86387475089891bf1366e5178e431f460db46138c2b0a0e31d460a8e511b4e3dd45b787f51b11390e7d1836d184e30ac2838c75182a25f47214b8588ea2b1c5cb8e93196e2cdc4d88b851f460db46138c2b0a0e31d460a8e511b4e28bc7ba8af5053a30b26cccd99149e366a4b3cb3713622e147d1836d184e30ac2838c75182a39446d38a2f185a0a7457a8f749e5726c45c28fa306da309c615850718ea30547288da7145e24545248f751666268457a4e1d9f460db46138e1d1856141c63a8c151b993a465638b971d2609f41088c949e4b2b1c7928c3a996b3e8c1b68c271856141c5b78b691969387621c8ac71c3a3a447958c3b11162b1c5cb8e9312ce31446258dd118023cbc7208bb5170a3e8c1b68c271856141c63a8c151ca22abc5bf8bd91712222c1c08dd11f460db46138c2b0a0e31d460a8e51156e233c5188ee71bda2b8c76e8429079e299456c4bd9992a2a3c52f83c71c420aa43f88bd918523c9464f8ded142a326c76e4e91958e2e5c7498e1d12ce31446258c011e5e39045da843913622ccc7488ac7172e3a4c4b38c51189637446008f2f1c822ed44458d8d07022e247d1836d184e30ac2838ab71dce30445fb89131b61363664a8b75151e36341588b6f1a9218c452f8bfb1b2e0f1c61d4e919a863034748897d17013a466e88e910d92245469f4e9194be09246cc89151af20aa2792c2b1158e2e5c7498cad1e4a331255bcab7122a34fa55bc2b11ba22b1c53286c9156e36644678c3a9c3b25f421c8b3f158e2e5c749895308ea3bc470e898f13162ccc6858b17177a26647128b49185938967a08e911c4936c613e84190702222c5c48d8d05621d4c6d889151a7d36c66d88d791e0e10ec0a88d7b1ace0b045e44d7b8bba35ea6d8c3fd1b62340270ec9b1158e2e5c749895308ea39ac7348e1d01c22c5c5de4de9958e2e5c4a98ea1118e081c6f44d6b96da3bda6f0cde117a635aa68dcc2d12a605ec5a28d1b13c63a3c32f8c371676281c4d78eb8992f26d464b4d0d93c634326c7cfa306da309c75d8c8a940f35d45038cae959f2bd47ba4eb9958e2e5c58b89531f460db46138eb9159e304452c8c7d087234346164acf9c9e2f346664d8d9f460db46138c2b0a0e31d460a8d889d732b1c5cb8e931e72312c600857b1c823ae41f9838d151e298c6c687291f460db468b86231d1a2b046d48dda9d1b2df43da8e8c9b1b3e8c1b68c271856141c63a8c1516d6362275ecfa306da309c615850716d62d9465a4d0d968a05ec7474987945e3a84068806d130d25565638954972303845c84c4998923432756cadb1d59343e56d8d0e99b333646864a5194a2343275dcadb1d75296656d8a589e6f2b6c79b4dc595b63712783cadb1e0d3bf656d8efc9c232b6c7084e2995b638a25e5cadb179539067208d0c98572b6c6154a8395b62a0a607cc0f1a192d3e56d8b4e9a5b2b6c6964de595b63792635cadb18d5300e56d8c029e73343456d8475158e2e5c7498b171e7232dc1b5895313be3e8c1b68c2718023af46c68d0d15b611d45638b971d262c5c79c8cb706d6254c4ef8fa306da309c6008ea1176a2b3c1088abd1c8214442958d8f1c462bd46858ebb1db536366c68adb06d6254c4ef8ac7172e3e8c1b68c271856141c63a8c151ca2369c5178ea10a56363c57a8b629b1b39046c68adb158e01bc67a8af5187632b477e80049b1b301455e8b9b02b61f3c3488c511b1a3e2452d885f1cb2002c4a18cc9160a3854673896d188936365638b971d26314415889531f460db46138d4b188a3cd46c68d8b13ed3e2656d89531f460db46138c0313ee36346224d8b96ea2db46a48d3f000a32047754ebd922a)) (q (ReplayFast.packedGroup 6 0x11b46558acb130e2e9c5e34ab59cc228fc76a4d4b958e32dc2618c3a943b2b1c7a18c4b196e28dc6e88b971d2635246628b75143932de48a8475158e2e5c7498cb71a9636a47d1836d158e30046138c2b0a0e2e5c63a8ab5181e254c23a8e93162e2ef45a18f1b13ca2b3c0908e8f128e2b045178e43182a39446d38f7502de2e4c4068e011c7a3d0c62589af1a1a31146f58c9518762cec4cc8e1d1b1e3d745a08ea116fe1fd44af8b81193e2dac3fd8d3f1bf235fc6fd8e830e0a2b343558d31081e357c1e28c811ded34fe4a989e5158e30042a38d3f1bee291c4938e40959f3c6c59d89af1c863e8c1b68c271856141c63a8c151ca2369c5178af51ee9343678d8b3b1c863e8c1b68c271856141c63a8c151ca2369c4a98a2f1a1a04845674b179e36254c58b89e318592c5e5638b97162e346c7a18c4b151e3e8c1b68c27180236945318f5d1bb636a46228deb1c2a2b0461d83c7168e2b1c5cb8b171b4a2dec48a8b6b15012dee4268c011a363e8c1b68c271bb631146d48e1515822dec6078b451e86312c5478c3b167637ac7ae8a63078e365c1548c8115d230445638f4318963d745318fa306da309c61585071cc22fe44608aaf18c2354a5a3cd971c823a3426d4e159c2a2b1c6008953168e2ad460789471d1d39ee5fd8e7a96f72dec5aa8ac71e86312c7ae8a63151e2dc46f588811ca6395464684db1772365c1e786011cae36ca6d2ce1d122a363a70ac1211c863e8c1b68c271856141c63a8c151ca2369c51789af16762bd47ba4f43958e2e5c749895308ea277c7a1888d1c2a2c5c6d28ac7172e385458b836b1e86223409089b512a6277c70e8e431f460db46138c011f5e26846848abd0a561a447208f37188a285c5578f349e6f2b1c6008953172e385458b89df1e8622344d08d090a5639041b589b5157a2ed40ad8b9b1f5e38747218a171e6d369665b8da5192d38567a1888d136a254c4ef8ac7172e30047498a2f08ea2ef470a83bd169633543028da51ec9335665b8cd5158e2e5c7498c951e86048470e8e43180630647a1888d136a254c4ef8fa306da309c6d48c4519522e6c48d8c790c9e26846024ca99f460db46d48f43111a26d44a989df19523e8c1b68c27183231144aa84291d2238545cf8ac7172e3a4c64a8bed158e2e5c7498c950fda10a474884971c66378c4058a751b292fb666284c3187532a663c87cf0c9e26846024c0398d6300c5b68ca91286268450b8aaf0e522fb457382b114e13356720852b19aa0ce43278f651bb22fd46168e0506ba27646278ea8983311d45638b971d262ef470a8b4b12a60ef47a18121136a277c7218fa306da309c615850718ea30547288da7145e30644378c2d1d0e32cc701856318ae2c7c57a8f749c2b11d45638b971d262ef464a8f43111a26d44a989df180228bc70a8bb50672280450286051c8232dc4d08bad0d2230143278c2d02f63a5447e842f189e3aa25d6c953136a3d0c44689df175a30143e7815b17363e8c1b68ee3024238747218c27142e2abc65a8f371b5231145608c7912aa2de43f68d490c6238cc7178d4d1016359c3948a271b1e27dc3c680891a25385623a8ac7172e3a4c5de89a11ec93cde6358d4b18063cdc5f68a1914c23bac5e78e14975b3e8c1b68ee31e86048470e8ac7175a193c61d84c318b618c40028e2f1a9a320475e8c271b52311463c87ed12361f845138b989d7b300c5b68bf118063cdc7758edc98b738747218fa306da309c662895518b6311450b8aaf1582300c75e8b79150d3d965a08f43111a26d44a989df19a62af46168b1516923d946ef8ddd1d2a187414b89a89ecb2c544ef89b519a63d94199878b1d113d0e4d08ac718023d0c7208f211ed6390c5cb8fa306da309c615850718ea30547498475181a32dc5b68e3f142e26246ed8d89188a25547924c0d981a26d44a989df158e2e5c7508dfd158e26d45cb8e9308ea3ce460689ee9e732ef459d8f389bfb334c64b8c2d1bfa2d24747878b1bef2d0c6fb49ef968627bc0378e3b19ea15cc7038b3b155e354c6ba85991cdd3c8670e89151b1d3d964da89df052e2af27d7c9b51656268479c4c0d934238fc6068c37136a3ce423a8ac7172e3a4c2978cb718023d0c7208e1d16562ed47d1836d184e2b1c5988b391e6a31146358c0317da26246568c3a9e6b2dd45da8fa306da309c61589531e6a10a46a48005183626246c78cb915ce2fb42e6813b0fe62f224c4c00519021ca452d8d16981b2ed45638c011e86390470e8fa306da309c5cb8e9312a63a8423a8c0d1bfa181465b8989185a26847d78947122a376c6c78da9188a2db4560895516f23e8c1b68c27122a376c6c78c451ad610a47b24ee3885219247714989958e2e5c7508dfd12a63064616817b1f5d3d0e5638b971d423d0c23c83391bf93d0e4a98a2f1c863a847a188c7131237e271fce431f460db46138c2b0a0e31d460a8e511b4e28bc6ffc4231ee93d0e4a9852b136a277c7218ac7172e3e8c1b68c271856141c63a8c151ca2369c5178ea11e8637f463b836b0ae637fc71f8f21133a25c46fc8f75114a26540b781a29e43390c7508a2f1c7e3c844a9852b13be2b1c5cb8f431bfa31dc2b98987171230b423a8e93177a26d470e8fa306da309c615850718ea30546f98f3916422cac7478b9302f6251c48a8ddb1b12) (ReplayFast.packedGroup 6 0x3dbc6698a09034a2ef275dc00b1cbd2ef65e08bbc9d2738744738c41183e31f45e04bc595362a845e24f319c3a1e7c7984ee59dca3a4a761cec31d253d364e68f4c99e727346794e6d9cda3a4a672c9cd19c93d3e7a78e929f5727347d54f719ee23a4a6cec9cd1b3934964e68d2498b331647494f5f939a3d7a5e2c9cd178931ce6398e92977b2ef474949cf939a273a704c9cd1c1137564e68dd4988327346204979939a25e26e9c9cd1ba5307e4e68c1e92bb01b44ae4b5d96ca2b225a1c54716862d7273dce7b1b2d32267778c151d493ad67498eb5191231c46484ef3939a3bca749c9cd0c2a3a4a4f0c9e1139b24544e68ebb196e27e460a8a491daa3aec74e8a1d0d9235e44d58e9d143a298c5cb89d31d8e0aa45dc8c6d12a63acc59d8a8d135e32ea65bccd9196e35e41544cb7996e30445f48c6b139a292c1b68c271e3e30b46224f1f972e274c4d58e9d143a3b1c53183cf17721a843bb8f1e985b274c63689531d662cec4e68c2d063a27a44f3869d0af632ba74ec9d318da254c75989cd13f230546168125122a292459d89bb012a2bd476a4ebb94663aec51889f9182a39446d38e9c9d7727e460a89151492072476a49ab939a292c1b68c2713563aec66649ab93a631b44a98eb313f230544e68c2d11ce2cdc66689ab13da26c465d49ed999a2f3472789d318da254c7598b3713da2a346a589751da927b66668bcd1c9e2734525836d184e274c6368ead12a63acc59b89f9182a39446d38c2d024a27b46668ec118d6274c63689531d662734525836d184e25845988ccd1a9e30f44e98c6d12a63acc59b89cd185a239c47089571aa227e460a898b1d4935467358bb51772136c48a8f0692c31a7462249ed9a962bd44ba8f749357287406c89bf1cd63a944c58957999a2f346a58e4e9a9f274c63689531d662cdc4fc8c15139a30b447383f71a9e26c465d4d4f9a9e39aa546c9cd185a04945d58af497732ee46cc8a8d078e3c7a598cb3112ae2cc44fc8c15179a393c6a58ea513a631b44a98eb3166e26ac4e68c2d11ce262c73580d914be28724abc95713a631b44a98eb3166e26ac4e68c2d024a3b5457a809514be2872598c9cd14960db46138ebb1999265e4cb8e6a92a7254c58f89751daa2cc44e68a4b06da309c6158507196e30445fb89cd185a171c4f689e912be258276ac9f9182a39446d389cd14960db46138aea9663254c4ba89f9182a39446d389cd14960db46138b311daa2baa598c915166235445b48953163e27d44f889d318da2734525836d184e30b44738b771e7e3cbc5bc8ab317822ef4108868119b2287472e8af714b2304465b4e5d93f230545074f2f922a27e460a89531e5e283a5bbcb311aa22da46a48cc516ee3972575cf751d5a3b6a4cbc9971ccd33f667e8aea9dab254c58f89cd185a04945d58ed5143a26ec57a4b319976001477e800518362cc46a88b6912a62734525836d184e30ac65b891518222fa46878da9162600146408b691e7e2b22589ccb913622c7c58989cd185a157c4738a4b13d227ac4b18b7f12be07246ab8d63184a2e2401a85411cd634c466c8c330e3e2e8272ec70d1e3d2cc64a989f9182a36245868dcc9aa3254c6a88f2f13f230546e64f2f939a292c1b68b11158232dc6d48f2f1821354648a810f12a627e460a8d51161a283a51fce61147e345a4a9c91512a530fe7278bcd191535464fc8c151ca237b46454ac994b62b224a9c9f9182a283c4fc8c1512a636244fc8c15149239446d3897f0fea3dd24b0c9611aa130964fc8c151ca2369c690495392a636a44fc8c15139a292c1b68c2d04ba27ac4f38c2517460ac40878cd9158230fc1568dcc984b2dbc4e68a4b06da309c615850713f230546168ccd179a3b7c72789c31822352c4cc8f3f09ba30945988bf70ea6148c72e8943160a2dfc5e44d4b939a292c1b68c271822352c52c4f2b84763caa6a5c999139a30b459f8b3318493b7676e81c91a3d3256261827d1989254e6358ec114dd3cfe4e98c6d13ea27c42be85191e7d3b5623d83ad1e3d28764e68abf1bce29dc6074d1996d2039c68c4a37946628c45a74f4397f2398253eca7d14962b1e6de8c3a9f473e8c52589cd154a32246d58c711d263ad46484cb79c9e2f346664d21922a28cc5188d209e03324462e8f011781363e29986091b5630ea6edce1d024a30445578bf69c3b38746ed89151b1d376e6ed8cb716da2b1c7a18c4b14c628dc5cb8e93143a00146408e61147e3b5250eccb716da2b1c7a18c4b1f460db46138b971d2628744a98c951a9630ec4678e43186e2ad45638f43189632dc6e885af1c62327a721cc451c863e8c1b68c271856141c63a8c151ca2369c5178dfe92a7254c61bcac71e86312c65b8a37172e3a4c0058c3714c62db47308a3f1da930de70e89151b1d254e5638f431896298c65b8a8f146e37445fd8d97078e30ea55ace1d156a24546c74ab5958e3d0c6258cb7146e2e5c7498a6316da2ad465b8b6d158e3d0c6258a63146e3744005894317f630a44a98a8f16ea365c68c8a891875254e65b8b6d128630a450e8ba300162fec1898ac71e86312c6ed8da9146e37445d98e1d1c863e8c1b68c01172e3a4c4a98475192a30dc5de89e51a9634645968b7916ee2b0461d8c0f077a2c3c46789471b32320c5cd83db10f629cc70d8bf50e02)))) (q (q (ReplayFast.packedGroup 6 0x292a5c8cc1b136a0dac3b78abc95232bac5e68cbb151e2e3c4da89fd135a36d45488b3315ea2e447518f0095232bac5e68e1d19762a3c5258b8f1b6a2abc5d789b5155a2aa454889f31d463a7c61d8af5182a2c8459d8a0b193a3ad2548caeb18362f3465d8a8f1522292c5c78db5155e2ebc48a8aad155227f44d68ef519222b546d58ae1192e3ad464e8c151ca229244b28915146d25966d38631195a36243fa8f7512fe283a64eceef15fe31d45b28ac90e1a141c4a18d2d185210a468e4baf983610444dd89ad17ae245461f8c1117d22ebc4fe8aa91796141c63a8ddb182a3a7c6488ae1192e0dac75a8abd16d21dbc65c8ac9146e002a5d7cbcd183638745eb8411137626645d789ad18ce32744b28c1b179a38744d68c9d08222f5c55789bb149e11cc2fc8811157a08b414b8ced16422cec59c8b1d1d0a2a546eb899f0e5a360254aca9518ce27fc5e28ef31876271c4e489811b8a2fc47518e9f1e1222b42fe8e7f184e257c4b18e071829293e60d8bcd1c3a2a5463389ff135a32742088bd7155e26ec6028cd3045a0a5c19c87c119da2f147798b39163a30ec4e389c9130237145f88ea31d3e3c2445685fd184e257c4b181c9182a381c73f4965985e259470e8bcd13a2319c5578999149e26b45958b1b16762ce44b48eb504fa3b6c2118b7f1b0a2bac13e89d11dde2bfc63a8ef70a0e002c4a18d2d150630a42148d149b0b305474f8d891dea0ac43f98dab1b0a2d8276dc9151db6347c0288bb7169e25f475d8c8892cb33b457a81b1045a3a8c68f8e1f157a3bcc4b289a514022b0c5db4b618ec618c46ab8b61150d36066c08e371ce936064b288f51b01381e7778e071d6234dc7398035186630c264ecbcd183626ec2088b3315ea33b45eb822d1d462af40d28ef29437291456b4e118c6200147158e0f144a28ac7084db58822292a5a1caeb1c3a2ecc7498bc500362d0a6dccaeb049236e2504cc1b19a628246024a6f953a2c8458f8c829d832a2c6ac4da99b52343a570caeb15c23002793cb6b1e4d343e48a8d0e98d72bac60f8c009d4b260475249e18fc6292a51aca3514952b865708c409cc32bac6ce8e6095c32f145e049c393862b82544cf0518022a247828c011746192415889e118d63b045374a8995d618c464a8a89042236d2544caeb122a18c464a8cc50e1a2a2450d8aeb0c6230ac6da8c27195a32741b64a1b8a0e286c3188cc50e1a167c5604a1b9b6a2b04656841118962fc452f8a8f1dea365c1b684db184e311450d4d3d8e1a34f25b3cb750422352264ecbf119212b0648a8c3f1bb632ea4f0c9e115820db46488dc515ae251c5c54ac19c3a36a46138ac1188a167c76949e197e23bd41b68c271c892fc678187f51d452e2e6138ad717160db45878f031921286e50d8bf11bc92e2e54e8c2715ae0db45a68c91138a320a78ec31d1c39306e3cf8e1c952721e470e4a958abe387254ec25d1c392a861eb8e1c96d7239c70e4bcd824a3872727c1ed1c392ca64bc8b2894fb37b476e4e1d9c3a32ea633cec314953bde2be8ef695d72bac6338a7d06da309c615850718ea30546c44aeb8fea29f41b68c2715d5319e6338e4f179a3332795cb6b1e55319e65d8c6714fa0db46138c1117d231ac6228c2b0a0e2a8454e8a9515262dfc60d8f1d17160bd479d4b8b9e3a319c53e836d184e2fa46358c4514b22a5454e8aa1135e2e2c4f08125166633b464e8f4f0b5e2a4c5b38bab1ae234bc0bf4c1b9bb62eac64e8f4f16de16bc6b8800514fa0db46138c2b0a0e2fdc54e8aa113c2239c60d8a591d363dbc6244c1b983613745e48d789dbb3b7450c4f1d935e2fa46358a9d154227840928f1d16ce26bc6338a7d06da309c5f48c6b188a2a5454985af18262d9c31880051c1e2a6451b4c139a3a35c45da8bab182629646e48b8c9e3b3d3c59d8f1d053a2bd45c68b45053a319c53e836d184e31146d48a9d154227845498a971da6299c5608efd17262d4c3fd8b5e9b932a545498d711a3a01fc6e489df18b12e3653e836d184e2fa47228c6a982726bc54e8aa113c2239c0928b331cce024c6764c59953a2a844f0879f152a2a4c5d98d1d1ae22ed42ef8c59175631246098dc895332a6454a85cd1719319e6338a7d06da309c7228c6b1d8229ba633c91518ce32dc53e836d18d636a45608a9d154227045328f4f16de2e544f0879f152a2a4c5a9810f14f22f4c68e8bb500fe3c3a633cec119152f4e54e849717a6378c72d8c6694f32dbc54a8a93152e29e40878d710c62125c7168bd316e635ba532ca9d154227845528f1c996f3c7454e8aa113c2167c76949c1953a2a844f089c105623d3c5528f1c93832a7455089e113823d3c5528f1c95d730ac2838c75182a39446d3891514922baa4e0c91516de270453e836d184e32dc5308a651b921a445de8ae9137e28a265bc54116de245465b8631000a306c5bf8cc89383270451b8630938329f41b68c27153a2a844f0879f152a2a4c6b88d1d175601fc5da85df1b92277c34889bf19a6270457e8a1919723b02514ca59182133266648a291aad32de5b78a95152632dc68e4f0f9e1e3722664ccc9169e28845118d86996f2a7455089e10f3e2ed43af8dc913be1a445de8cd3136a32ea5dec0f51e393dbe0028c1b0c621fcc51b8bc9889e2f224dfca9d154227843cf89df137e) (q (ReplayFast.packedGroup 6 0x2cfc75a8aa51495260e77a8ba9171e2cfc7a68eb5154a292a4c2c9811c9626144c184231ee92ea65248a331dde2cfc5d489df0d2226ec5048cd3034a2b846488b331a41292660a8e511b4e2454524897f08463dd26f6ce511bda322a4bfc97f1b992cfe6088b3f182a2f5c7a28b8f14962ea44ed8dbd17d23a7c77a8c41162a2a6c5e08b91179632e258acb3f182a292c74f8bd71e8a24545248e511b4e2e3c4da89db162a3bcc5a0896908463dd259fcc751796141a6a1c9b5166e03647338161157934f674d8afe9e8b3d1463a8bcb0a0d2d5e3248c2b1a5a2b5c3ca859f1d0934662fe8d1916d217c45ab8d3c9e8b292c7a28eb512ba306c56383c714be2c545eb8c151ca224546d38a491a862cfc4d88eab08463bf2755c2a91b2e26b44b484231ee9350e6088a3317d22f2c65c4f45979630445198a4b0e2a2ecc5eb8be90a0e32e459d8c75136230546768e9f01263bd45758cde9cbf320c5878d8898ef1dbc6854e699e4e03845704a4d94923dd253eca7d1b8625fc4be8a4c9b87369c6e1836d184e39a26e1cda71ca2370c60a8eef130231dc77a8a5b1a4a397c48a8f069cbf188c72f4dc398ee26046e18f45184e0db477a8cbb16863ad448a8a371a8627f47558a351ad2329a6a1c915146e18c47a28c2706da370c4c08ef519762d0c75a89b1192231dc7798ae11a86329c6568c709d57222c7554d43966a222c6a14f459b4e39a6615850718ea30547284dc39b4e394460a8c751796141a63bc98118ee370c1b68ef5192230bc1038ce51cd2260477a8ce5040e3d1458f89b71cd539a65eb89b11cd1370e6d38e51182a31d42838c27185539a67358e6916422c7c0708ae1014e370c4d38dd698ef369c63b8da71ca2305463a850718562f2c613836d185e28cc5638e1d1a5a329c6438f3b06260e74227895898ef3bbc60a8e509823304461fc915187d31ce6358c7308ca390256dcb9b174a2b6a70fc4791c3d3e8e1e38d9896032c0466b4aa79c6632546568aa69cc3278c5a485ad1bad29de4ef8bca9ee314ac7b889df19a5303e6078a77157d3cc63e78f309467292c5198dbd1a3e167c2118b4f001632ec5578aff16ca2b22519cc15146621846c44a33982a24545248e511b4e36f468f8915084615145a78a3300163caa6decb8f1b7a39845b68fa3149533f63028ae0946728cc5188cfc9cc324546de8b8f14963e8c7308a37001539866de8ef514b605547304fa393b627446488ba91d6a3e8c5eb89b518ee325c5228ae105e633fa690caf51d453b96232838f1dc936f66de8ea31302392c2708d209b7b2e3c6de89c7138a2f446668dbd1d4a345c6668dbd1d4a305463a850718562e3c5488c791b6d345e60a8c751796141a5e8cc2f17a2345c0058915146d2f465e88eb49b7b292c6488b8f1752276c6de86911a1e2b846848cba9b7b3bd46de8c9114c22e0c5ca8bd718ee30bc5228d2502e63ad45b68e59128630a450d8b790c922a1a63bcba908e631dc4ed8a4a98ef26d463b8cd31c3f0ce45704a459dea31046488bd7136a2ea458a89db148a325c5708bc10c0a3e6455e82971c3e264c74b832b1ce12f462398bd09a2f31e45b689c5138e29845c18d171dd62e247588c2f112611cc5494c798afa14647724a919d6a2a945254bd18af63dc45e84db796da2ea47758943190230a46db862315223a3463c8a4a9b6f36dc5258ac714163b4c2618b2d15ae192468e4c799da62b5a687cb4914152ea607a8a4a994b34b42834c1b875a2b1a4aec6810de2319a5b5cb79021e2a1c5634d1f9d8e051c03b8ee51de9270e59f8cb913852d3e48a80511a3e2d3a575ceb51d26006c5e24ac3962a26bc14e8b3b15ea25a45618f749aeb2d143f186051ae93a4e5758e92932f2dac4cb4cdf96d6337a70ec95d1c39325e60d8c969de32dac7784b8f95d62e3a6b2cd651c392a7654e8ca495872b0c70e4f999f32387263ecb6b18f92efe5df8e1c92d325a470e4f4d95d63d327b0cf611c393b4e7698e1c954b2a9470e4ed99db23872522ca451c392f365e68ba899e72bac6794a0b94163872763caeb1d8d2abe5e68aae9eaf2dac7ab4e9b96d63a6a672caeb19c92c7658e8e1c937b26f470e4c77983631da7d5caeb1f5536765758d9c9a4b2bac6924d3b9a7638726cfca9d1b3d3bee77d8e1c9e8b3d1470e4f819f0238727afcaeb1ebd3aae7558e1c9d0b3a1470e4dc39b863872685cb6b1a15350e5b58d429c8b39146874d339a66343a553caeb154d36de5758db69b5331e46d44c45988a343a620caeb18812a865508ed09b9f373c70e4dd79bae38726e5cdcb1c39307e5758c1e95a32dac5684cff983633fa684cc1b1a1133b65e68cec95eb2f3457a4e6b96d639aa734cb6b1cd135d678e8d749ccf2dac7334e6596d63992754caa11d51320e54e8c829a0f393c6834a9395262f1a5e8ca9317a1314e60d8c5299a7306c6694adb95420e1255ecc1b1579301660d8c04939b2bac4e68adb0ecd2ab65758c1b15422a446178cbb151e292c5c789b5155a2aa455889fd153626b45d7852b1e0231dc5c989d9128e2f046698c5d1ee21bd44e289cb1b8a3a7c5f88cfb15ae30545c38b6f16a6043c7778eb11a892ebe5758a8f14962ebc5c74c8f9d4a323a780cc1b154232ec2958c77178231744e289cb1d51286e6878e1d1c8a286c6994ac7958e) (ReplayFast.packedGroup 6 0x2b1c6028abd173620445da8c2f08523b046624ea394be2e3c6da8cbb136a2cec5258ced15ea276c1168ea3192e2af467e8c9094bf297c75a8a4b197626bc59d8c211836024c5e68cdf15d63a8c77a4bcd9976297c75a8a4b18362f344ae8a4d182a2bfc7778b6515922d3c0054a4d94be3ad45268cba983726bc59d816f1841297e52f895d130a306c55c8b6f13a22b1c52583c716d60ac45538bfd1cc20d3c07784c3192a287c2838631092e05fc6228d3316e631d45fd89e3182a365c6cc8a5314aa2e6c3648ad705622dbc5bc8b53145a35b42f8834515952b5e56b894715423b7c76e4b6b958e0f1c55c8b6f1836297c4ae8b6b0c62001424b8bfb1c1e378c6cb8a5314aa2a3c6338e5b098635ac5bc8b53021e28b46f085fd0be200d46bb4d6b96d60014640895d158e0f1c60d8a5f0c622fec6cb8a8f18ce35ac2618c2f1b9a38c451b4dcd98222fa44c28c451a5a34cc56b8507197231d47c08dcc96d72b1c1e38a4b15722dbc60d8a5f12ba26145b589ad18222ae44ae8b6f16d630bc5638c1b19762fa44c282a909b6383c6408b0118ce130c6b58d19198a16bc696850719723a6c5fb49ad9b2e36644d68a8f1736319c2618cc50b5e31146968d3315ae141c4a38c75122a2a8460a8a0e93a327445254dcd982a373255cc985157234b42838c75182a39446228c271a6632946828c2f18362ecc4ae8ac71496315415484db0fe22fec7078c291512338c4f98c311d8630fc65d8c951a322f145d186491bb62d2456b8ec513b22a72761cec3155a335c7468ba515ae2d344a38e5f0eda2b945888d9e98ab30444c28ab91a66292c4f18ac7078e34b42838c75182a39446228d05185e306c52f895d17d236646cb8b9b0d922a3c63384c318aa35ac236894306262b2c61487c91989315665c8c550c922b5c4a38aa11dbe2b9450c896f0a1e26f262acac712ba0f1c60d8a5f1b2e2a3c63384c31a0a30bc64a817f0832013c5654e5f969a397a55ccd05185e306c4ae88e11572306c6828c2f085225743f88c29198a31544708ac715162dfc6ac4ab99b320f1c5634d059a0a2b1a580cde3160134166088d051b86306c52f895d19762fa44c283c7157225fc4be8c75182a345455c8c75182a3d7a68acd331c8a2f2c65c8e9b17ee2da438685fd1a2a309c5d185e318623dd46c48dcd0c42222c5868b351a0d34565fe8d150be218c47188e109ebf3d7c6c44ab9878e2ae46828a5f197626142838adf185634b45e58e6113622e8c2728ad7169a27144a38efb14de39a45c54d0594be26145638a4b078e34142838c2b1a5a2f2c7308ba309ca2b5c5a689c5128e2a746418b0f1c9a3332682c95d18362b1c1e3898512fa31d460a8d0518ea30544be8e511c3a3b12682cd3314fb394452f8b7f1d8a29f42c983cf020a34124e2cc1b12ba2e944e2872d1de62ab45ba8e7a9cc326146968e6117952ff652f895d158e319c1e38aad16ea365c5fe8d489c3b38746c44e619b1e347c56383c71cc22b1c1e38a5f1976292c4f18d8f1a3e2ab45ba8d9709b61fc466b8c55185235246628d1516da2a2c62988e1079e30bc69e8c151ca2272c5c98adb12de25c45f58a1893972dfc6af4c5396fe3562730cc670986331431880051c6235e27c0c2071f0134f669e8eee9a3f292c68f8c2f12ba2e3c5da89df0a56398466989b51975347e68f821104fa319a63ccd1f1b3a31e477a4e6192ba2e3c73089b5197539865da89d91cc22ed44ae8b8f0a56277c62989cb19222b841b58cba939725745c7852b138a272c75449e197d23042652ce4b184e0db44c28ca512f9392e4be8c2b0a0d25f64be8c75182925f64be8dcc9b87370c7254d2392fe141c7568c2706da2614696497f92fe31d460a4ead9d5a348a68fccbb1a3e324477a895d171e3ad44f08d25185e3e644ed8a4a93c33ad468f8ef512ba2e3c4f08e931dde25745c78d43182a39446d38c9112ba2e3c4f08c9714962b845a28b4115853e664ae8b8f136a27845da898519a6325c52585f915c23e6469d872d013a3b646ba4d4393b6292a749ce931a8627745e24d1f92ba2e3c75a8d1f185e3b9465d8a77182a3a7a53bc9e118ea3bbc2838a771a85347e65d8eb5176a25745c789e1136a347c63a85071b022f2a68fcc151d3d36064ef852b19a53b664ed8ed9136a334c55e852b052e360458e495d92ba3ad468f8f4d1dde2cdc65d89b11cda30bc79380931496308614e8cec9e9b3d3460a8e9e9e9b30447368c2f1a3e2fa477a8f4d18422f5c59f8ad1179632e2568ceb515a2373259fcc21182a31d45e5850698433bd47a68eb51cda30bc6108bc51a3e2cfc60a8eef1d2632ea59fcef51e9a3ad45268cba9ebf38746e64a4d9ca2369c59d89af14960a7448a897f15ea2932736ce6d1ebe3bd24c2c985167e32445708ce5149228cc7778cbb1666342a59fcce5167e35945248c750a0e30ac6728b3f1ec22b5c4c289fd146a2ea45c78aa51836260c56a8649158e233c64a8bfd1c4135966178e61149533964c28b3f1dea29245198eef19ca35944fe89e5140228d477a8a4914663bbc6728c2f17522e3c5528c1b13062cfc56a8c9118ea141c5ca8a4b18e2233c71087f118522d5c64a4d65985e2ea45c78985154a306c4c18b3f15aa32445248c750a0e30ac7798a4b18e20f1c71084db1d1a2b5c5a68d64954b))) (q (q (ReplayFast.packedGroup 5 0x36741e78fa31af20aa25ddcaf51ee93c1e5c78e099c8a370c6158b6d122a278465c89c31c123c1c6eb4e099c8a370c6158b6d122a278465c89b71666270c7ba8af5084630ac2838c75182a26dc59989991c12181c5dd8c771ba6069473380ed141e25c44ef4f079e0e376c6f68c2b0a0e31d460a89b71692104452e80ed141e25c45df4a5d94ba2eac16b85af16de26dc5998f271cca2e245288d570ec62c145fd83cf1dd236e46cc4f079e0e31126abcb6f1aad29465d58b6f14a22afc5b08aa705d633226abccc91aae18c47bd4b49936e2ccc57a8f749baf370c51881c91ee9374e4e78d611ba526064c0898f1ba62d246eb4a319b8628c45424b6d96da300467989b518d626ec7b88e44980330ac2838b6d18ea305460f8915180230ec52d8bab0b3e10446228c4b078e3cec53e4a5b99762db460f8c3b14b624546158507135e2abc61f8bf916ba2d942fe800b0c46250c7158d351456379451283c7091a312c52f8f311c8930065b68b8e9b3b167c6224b6d96da2ed467989b50bbe36744dd8c011b0239125b6c91516d9376e3fa8f749e0f108c7ba4b6d96da296c7834a7d9c9629f261fcddb187d3a067568e80984f309c52c8c109d333ab474c4e45984e3912615cc271855297e52f8da8988b309c6224f759d5a392c7ba4dbf9d5a392c6df4bf997f23042635cc6b18e639044fe838f1e9d30066008e409bdb309c61585071bda31d460a49b599e610445c78d9d1e09277e4dd89df1b952e3e60f8f049c97309c7254ead9d5a309e6138a5f94be0db251fc09317ad3c1e7838623147d297e6088cbb14be2e3c4da8be9130a36d47608d23194a34b42838c75182a39446d38a4b187e30447518eb5130a3b046228d3314be2e3c6da8cbb136a3cc455d8ac7091a34b42838ddb0bfa2da468f8aaf14b62fe45ae800b128638ac69a8a25145624547144a4b99722ccc57a8f749d83297c5c78ec113b6292a760cc11187e3b045998b211d463ad46c78a5f171e36d465d89b517d2334c5258c11176a3b0459c8b3316562c847518eb51b1e32ec52f8b8f1b6a2abc4da8e85158e2e4c6028ac71d822cac7518eb51b1e297c5c78b9b102230bc2148b7f1aba02c47198c9516ce319a602cc0516fe193c66284290b5e30bc7818c90998b33143188005188632046af87e1157630ac52c850714b63d0a669ccd3157a2e6c327829714962c747428b7f0c3a2b1c5c98e4517962aec2838cb90fc2376c63c8cc71f1e2d72648ce1f192133165638cc51a92130c5ba8c669d833a8c75a8d8f14be2e3c6da8cbb136a3b0452f8b8f1b6a32ec4da8af51df93b0667683c5000a08b45bf8a4b13b6) (ReplayFast.packedGroup 3 0x28c46e181c91ee9273635087771399303e6f38c0e9ac32e3c6b089cf1e0a2d0c6df4ec79d8e3c125c7cb8f18562db44e18e09176a309c2838f5718ea305448a8b33136e399c4cc8a0f191e26344c5898f17ae2ccc4db8e6713323bc46858a3f177e23b467689d71b9e25e47258e2492f325e46ea4a3f933228fc07689d519d92f5e5eb89e3177e3a0474c8e3513022ca425c89d715ea398c6764b299302262c25c8b2893ab27546e54b8f971e30ac2838c271c122ed463a8c151eae2454507820719b23eac7824c2796da309a704ccbb1b8630ac5b6891513c232e44db8b331c12307c6eb8f0718762eec5d584111896)) (q (ReplayFast.packedGroup 2 0x2e3c62289b71676370c7ba8af5053a31f47228d61132e006c6e94d619ac231166e18f75188a370c7ba8a31122a30ac4f08cb9181e306c65d4c4588463112607cdc3171e2cec7ba8c0f15ea26bc65d4a31922a28c260dcb8f18361fd476389cd1bda0f3c5308be31e56295c6504c0f971e025414e8c0e9463) (ReplayFast.packedGroup 0 0x1976))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000040081049000000000000440000000040400020400000210 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000040081049000000000000440000000040400020400000210 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact eq.mpr (j14.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  exact peel_all [4,9,34,41,58,66,102,106,156,159,162,168,175,186,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b20,b29,b33,b51,b53,b78,b79,b81,b84,b87,b93,b102,b117]) rfl
