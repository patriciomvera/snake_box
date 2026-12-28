import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70927023808609)) (leaf 4587989)) (.fork (leaf 141304224751841) (leaf 55990941))) (.fork (.fork (leaf 35737953542185) (leaf 732911280207620468745741565960)) (.fork (leaf 4424105) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 464584073995)) (leaf 99513654485013)) (.fork (leaf 693292364427837485998026178580) (leaf 476665144109))) (.fork (.fork (leaf 139105067229307) (leaf 112705109794829)) (.fork (leaf 4538839) (leaf 4260143))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4440501)) (leaf 121510330736837)) (.fork (leaf 4243795) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4325659) (leaf 55827081)) (.fork (leaf 437603017411) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 53332287348761)) (leaf 871577492225609516479488393296)) (.fork (leaf 121509793800269) (leaf 4407687))) (.fork (.fork (leaf 88521357598865) (leaf 4358465)) (.fork (leaf 4210987) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 112706183602251)) (leaf 955748349207967563039883952259)) (.fork (leaf 4587981) (leaf 4243813))) (.fork (.fork (leaf 58384681) (leaf 35737416605713)) (.fork (leaf 4432411) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 110512261243017)) (leaf 4596271)) (.fork (leaf 4456905) (leaf 47782756376))) (.fork (.fork (leaf 57056031) (leaf 57731139051561)) (.fork (leaf 457066963705) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4260135)) (leaf 445254361817)) (.fork (leaf 57105189) (leaf 41743278143))) (.fork (.fork (leaf 53926305) (leaf 55024167)) (.fork (leaf 72019286728707) (leaf 4407723)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 56924943)) (leaf 53582199)) (.fork (leaf 53959077) (leaf 4571565))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 80823165411331)) (.fork (leaf 965653078595662189055595044870) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 30239724216359)) (leaf 114912455172233)) (.fork (leaf 44535388905489) (leaf 134702322573365))) (.fork (.fork (leaf 4292893) (leaf 41877512257)) (.fork (leaf 4473315) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 836910939368709853920291733522)) (leaf 55056939)) (.fork (leaf 439213826761) (leaf 139104933028021))) (.fork (.fork (leaf 55531042021381) (leaf 460288582399)) (.fork (leaf 99517413531813) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4473303)) (leaf 469282267927)) (.fork (leaf 117111747322053) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 476933612333) (leaf 68725718491165)) (.fork (leaf 1129071441495703231432567619656) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53975463)) (leaf 34637770743823)) (.fork (leaf 62127843385361) (leaf 62129722662957))) (.fork (.fork (leaf 56548065) (leaf 110512261177481)) (.fork (leaf 4440531) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 1049843277800703140339202981928)) (leaf 448073278175)) (.fork (leaf 4440475) (leaf 4456873))) (.fork (.fork (leaf 42145980485) (leaf 106115691372703)) (.fork (leaf 1059748007188411278803332268172) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1129071441495734758279226654792)) (leaf 18144022437905)) (.fork (leaf 123709085556881) (leaf 140204578791547))) (.fork (.fork (leaf 44535523156041) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4440525)) (leaf 70927023743073)) (.fork (leaf 45636067449) (leaf 120406925860891))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 117110136316053)) (.fork (leaf 4571527) (leaf 134702859460661)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 140204577906811)) (leaf 1129071441495734758279361364040)) (.fork (leaf 56908557) (leaf 455858856691))) (.fork (.fork (leaf 4571573) (leaf 54483429)) (.fork (leaf 45501833335) (leaf 4424089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 44535522664463)) (leaf 4407783)) (.fork (leaf 673482905652448238364382035976) (leaf 35738221977645))) (.fork (.fork (leaf 106113677910161) (leaf 4268551)) (.fork (leaf 140204713140347) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4374849)) (leaf 56892171)) (.fork (leaf 4473319) (leaf 43354087511))) (.fork (.fork (leaf 47832447049751) (leaf 26941189365777)) (.fork (leaf 54303183) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 112707257475149)) (leaf 629)) (.fork (leaf 44) (leaf 4342033))) (.fork (.fork (leaf 54352341) (leaf 827006209390692394298373619726)) (.fork (leaf 1267728283084202655529647472768) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 106115288703129)) (leaf 140204444672231)) (.fork (leaf 4260169) (leaf 4342021))) (.fork (.fork (leaf 107211712913411) (leaf 70927023825007)) (.fork (leaf 98) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 133606435217507)) (leaf 45631544647683)) (.fork (leaf 575) (leaf 451160662759))) (.fork (.fork (leaf 119311307448517) (leaf 812149115899509319876720771140)) (.fork (leaf 665) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4292941)) (leaf 103915996749877)) (.fork (leaf 4325697) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 136901614280873) (leaf 66524279119913)) (.fork (leaf 29140078370853) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 693292363247137775041065943048)) (leaf 127005875314855)) (.fork (leaf 4407767) (leaf 4334095))) (.fork (.fork (leaf 4538779) (leaf 4571563)) (.fork (leaf 55401045) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 49259331630)) (leaf 67626341195803)) (.fork (leaf 583) (leaf 118210990497927))) (.fork (.fork (leaf 51407077454) (leaf 56498907)) (.fork (leaf 4555247) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 99509359386645)) (leaf 106114751766673)) (.fork (leaf 647) (leaf 91818415939715))) (.fork (.fork (leaf 4227393) (leaf 121510062301261)) (.fork (leaf 91818818592899) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 1158785629363652716749034913876)) (leaf 250)) (.fork (leaf 99509359501333) (leaf 99513654517813))) (.fork (.fork (leaf 40132468775) (leaf 4522493)) (.fork (leaf 4227353) (leaf 61027123585067))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4366867)) (leaf 4473241)) (.fork (leaf 53332689936415) (leaf 4227453))) (.fork (.fork (leaf 106115288719541) (leaf 52228882915351)) (.fork (leaf 1104319288879598739917588643902) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4227381)) (leaf 455590388467)) (.fork (leaf 85214097530891) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 54663675) (leaf 4243789)) (.fork (leaf 55253571) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 138005018534011)) (leaf 130304007577645)) (.fork (leaf 48051224604) (leaf 4391245))) (.fork (.fork (leaf 114912723574861) (leaf 476799378221)) (.fork (leaf 455456154355) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 54499815)) (leaf 70926889394241)) (.fork (leaf 52212482138) (leaf 116008879808643))) (.fork (.fork (leaf 55614063) (leaf 4391243)) (.fork (leaf 464718308107) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 99509896421429)) (leaf 653)) (.fork (leaf 136905775308983) (leaf 113810124955783))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 139103053717709)) (.fork (leaf 122606352326811) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 125909315919971)) (.fork (leaf 123709085196433) (leaf 66524816023605))) (.fork (.fork (leaf 53205321) (leaf 66526963769431)) (.fork (leaf 1143928535060736335292688089166) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 136904835915945)) (leaf 693292364427837485998026178568)) (.fork (leaf 4210971) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 88520954880137) (leaf 58384669)) (.fork (leaf 130) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4571583)) (leaf 52231030431771)) (.fork (leaf 66527500738601) (leaf 54628696190))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66526963769417)) (.fork (leaf 139100905971885) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 35736342732825)) (leaf 87421443301511)) (.fork (leaf 1049843277800734667185862017064) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 56367819) (leaf 85221614641283)) (.fork (leaf 4342093) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 85218258296859)) (leaf 727958917284696619459446849542)) (.fork (leaf 76425118900227) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 67626206978075) (leaf 4506023)) (.fork (leaf 1247920940039705215139034103928) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 56875785)) (leaf 4292939)) (.fork (leaf 106113677861009) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4260225)) (.fork (leaf 101716973658265) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 112713163448397)) (leaf 4571537)) (.fork (leaf 464449839883) (leaf 54893079))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 55777923)) (.fork (leaf 4505993) (leaf 127008828350631))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4268551)) (leaf 931005867666333555936184696888)) (.fork (leaf 141304358969569) (leaf 53188935))) (.fork (.fork (leaf 123708011454609) (leaf 1247920940039705221737177612408)) (.fork (leaf 940910596906454227163330347068) (leaf 4358523)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4489665)) (leaf 470758843163)) (.fork (leaf 473577759523) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4243837) (leaf 138004481728683)) (.fork (leaf 35736342749201) (leaf 469148033815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4571571)) (leaf 4530727)) (.fork (leaf 4276505) (leaf 134702322065461))) (.fork (.fork (leaf 4243787) (leaf 435857973953)) (.fork (leaf 593) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 58384705)) (leaf 4456953)) (.fork (leaf 53332555767837) (leaf 51132995575837))) (.fork (.fork (leaf 4538769) (leaf 681)) (.fork (leaf 141304358985975) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 812149115899509319876720754696)) (leaf 4342043)) (.fork (leaf 14844279480323) (leaf 58384657))) (.fork (.fork (leaf 128108608430249) (leaf 99513654550581)) (.fork (leaf 56531679) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 473711993635)) (leaf 69827243728959)) (.fork (leaf 53332287348809) (leaf 679))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 130305886822477)) (.fork (leaf 124808194449539) (leaf 4342039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 72018481422339)) (leaf 114912724066449)) (.fork (leaf 99515801968661) (leaf 70925010083873))) (.fork (.fork (leaf 435992208065) (leaf 4506063)) (.fork (leaf 69827243729007) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4260113)) (leaf 112707257376845)) (.fork (leaf 1158785629363652716749034520660) (leaf 124808731320451))) (.fork (.fork (leaf 4440533) (leaf 4440451)) (.fork (leaf 4587977) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 57629541)) (leaf 55958169)) (.fork (leaf 443643552467) (leaf 56335047))) (.fork (.fork (leaf 4374827) (leaf 69825498701855)) (.fork (leaf 114912724033613) (leaf 35736342749209)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 4555257)) (leaf 87421577486363)) (.fork (leaf 48856629288) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 623) (leaf 931005867666333557036501631032)) (.fork (leaf 87420906365063) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 649)) (leaf 639)) (.fork (leaf 444985893593) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 67626072629275) (leaf 55433817)) (.fork (leaf 4243835) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 737863646672391243276268879882)) (leaf 1109271653573455062324326301760)) (.fork (leaf 31339638497305) (leaf 29140078338053))) (.fork (.fork (leaf 4391269) (leaf 698225385127853240133640929290)) (.fork (leaf 53331750395977) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 53332287234073)) (leaf 53330676293649)) (.fork (leaf 95115071037453) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 62127843418129) (leaf 123705863905425)) (.fork (leaf 123709622493385) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 657)) (leaf 74225826193411)) (.fork (leaf 35738356228129) (leaf 26941189365801))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 100615582834823)) (.fork (leaf 140204578857083) (leaf 103915728511021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4358443)) (leaf 46843117578)) (.fork (leaf 4530727) (leaf 139105066262651))) (.fork (.fork (leaf 55450203) (leaf 56351433)) (.fork (leaf 141302345244833) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4276569)) (leaf 123709890928845)) (.fork (leaf 448207512287) (leaf 4506027))) (.fork (.fork (leaf 44964896879) (leaf 69827109511255)) (.fork (leaf 138005018599603) (leaf 970595771292620742025836265480))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 66524279119897)) (leaf 4399639)) (.fork (leaf 56187573) (leaf 26941055115281))) (.fork (.fork (leaf 55530505183301) (leaf 742796666782183246296282071052)) (.fork (leaf 4522421) (leaf 4588003)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4407779)) (leaf 136903762026697)) (.fork (leaf 83022322917507) (leaf 53689057392))) (.fork (.fork (leaf 453979579121) (leaf 133)) (.fork (leaf 4309253) (leaf 4292891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 34636696870927)) (leaf 4456961)) (.fork (leaf 53795217) (leaf 466194883345))) (.fork (.fork (leaf 54696447) (leaf 57269049)) (.fork (leaf 37934560485379) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 135802505322663)) (leaf 139105067163771)) (.fork (leaf 4432411) (leaf 17044242358287))) (.fork (.fork (leaf 109411004637315) (leaf 4235779)) (.fork (leaf 62129453998121) (leaf 69827243663455))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 69823216607263)) (leaf 673482905652376172523805573128)) (.fork (leaf 53330676293663) (leaf 55417431))) (.fork (.fork (leaf 43756789853) (leaf 57731139264581)) (.fork (leaf 4424161) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 109410601984131)) (leaf 31339772813337)) (.fork (leaf 655) (leaf 4571553))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 757673105447744466510940487698)) (.fork (leaf 53332690001951) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 48934106112023)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4292907) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 62125695672337) (leaf 4325657)) (.fork (leaf 635) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 931005867666333557036501762104)) (leaf 56138415)) (.fork (leaf 110511187435657) (leaf 134702322327605))) (.fork (.fork (leaf 140202833862871) (leaf 46732801155093)) (.fork (leaf 129208120270947) (leaf 4211019))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 4506057)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4235779) (leaf 62127843418185))) (.fork (.fork (leaf 122) (leaf 18143888220177)) (.fork (leaf 141304358772929) (leaf 4243717)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4522465)) (.fork (leaf 935920755438411884356153589818) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4358513) (leaf 70926889590897)) (.fork (leaf 58006419) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4342041)) (leaf 69827243532351)) (.fork (leaf 62125695672361) (leaf 106115288703145))) (.fork (.fork (leaf 123710025097375) (leaf 4301323)) (.fork (leaf 58384761) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 29139004465157)) (leaf 4596271)) (.fork (leaf 127007083520135) (leaf 4260121))) (.fork (.fork (leaf 95111044505613) (leaf 88521357615255)) (.fork (leaf 68726792233005) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 5021876)) (leaf 51944013910)) (.fork (leaf 1247920940039705221736103870584) (leaf 62129856700463))) (.fork (.fork (leaf 4456857) (leaf 43488321625)) (.fork (leaf 68727329169461) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 70926889590881)) (leaf 671)) (.fork (leaf 68727597867061) (leaf 53328528793617))) (.fork (.fork (leaf 57465681) (leaf 4374825)) (.fork (leaf 48934106603603) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4522395)) (leaf 4325661)) (.fork (leaf 136905641205941) (leaf 55530236715013))) (.fork (.fork (leaf 4374829) (leaf 119311441764553)) (.fork (leaf 70926889525345) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 437468783299)) (leaf 4555235)) (.fork (leaf 120406926319643) (leaf 133606166782051))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1005262323854377006304043515926)) (.fork (leaf 645) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 58039191)) (leaf 114912858317001)) (.fork (leaf 4374789) (leaf 84122371432583))) (.fork (.fork (leaf 139104664330421) (leaf 4309291)) (.fork (leaf 138004481663099) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 47832447000599)) (leaf 106113677910169)) (.fork (leaf 4211023) (leaf 4465183))) (.fork (.fork (leaf 4292909) (leaf 4276553)) (.fork (leaf 52822711) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 123708011454617)) (leaf 439079592649)) (.fork (leaf 58203051) (leaf 39192829977))) (.fork (.fork (leaf 69826438094895) (leaf 110510650499207)) (.fork (leaf 101716973494325) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4571559)) (leaf 95111044505643)) (.fork (leaf 57613155) (leaf 472235418401))) (.fork (.fork (leaf 4506083) (leaf 4342113)) (.fork (leaf 58186665) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 68726792429613)) (leaf 141304224555201)) (.fork (leaf 50601672770) (leaf 4260217))) (.fork (.fork (leaf 70927023808577) (leaf 38655893521)) (.fork (leaf 69826572574767) (leaf 55531042054213)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1030033818471898054197563752480)) (leaf 4473301)) (.fork (leaf 58399683) (leaf 460154348287))) (.fork (.fork (leaf 4374801) (leaf 53401953)) (.fork (leaf 70926889607285) (leaf 4292989))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 58384737)) (leaf 4276521)) (.fork (leaf 464852542219) (leaf 58384765))) (.fork (.fork (leaf 110511187370119) (leaf 54335955)) (.fork (leaf 4424149) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 56515293)) (leaf 911196409186092209084383756336)) (.fork (leaf 4588027) (leaf 70926889607277))) (.fork (.fork (leaf 4424097) (leaf 136903761928345)) (.fork (leaf 99509627953173) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 138005287166179)) (leaf 85214231765019)) (.fork (leaf 113809185431687) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 450892194535) (leaf 452771472107)) (.fork (leaf 35736342732817) (leaf 40266702889)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 841863304062557166928214392852)) (leaf 139104127393965)) (.fork (leaf 4227429) (leaf 43433863553039))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 114912858316945)) (.fork (leaf 69823350956063) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4571575)) (leaf 1084509830362490931464203714614)) (.fork (leaf 70927023349823) (leaf 442032743119))) (.fork (.fork (leaf 470893077275) (leaf 4325655)) (.fork (leaf 95111849844781) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 54843921)) (leaf 30238650343447)) (.fork (leaf 641) (leaf 440556167885))) (.fork (.fork (leaf 4571585) (leaf 4456919)) (.fork (leaf 4407759) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 88521357615247)) (leaf 110512261111943)) (.fork (leaf 140204578660475) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 4587983) (leaf 136905641074869)) (.fork (leaf 4243763) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 871577492225609516479219892256)) (leaf 473980461859)) (.fork (leaf 138004481728715) (leaf 48933972287513))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 128108608643239)) (.fork (leaf 4489643) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 55040553)) (leaf 4407743)) (.fork (leaf 99509896388629) (leaf 95110776053773))) (.fork (.fork (leaf 51809779796) (leaf 123709622067353)) (.fork (leaf 35738356211759) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 57432909)) (leaf 599)) (.fork (leaf 129207986053219) (leaf 226))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 53746059)) (.fork (leaf 4506061) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 643)) (leaf 58383297)) (.fork (leaf 68727060930605) (leaf 57252663))) (.fork (.fork (leaf 48453926946) (leaf 4325717)) (.fork (leaf 24740152582149) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 55531042086981)) (leaf 4358451)) (.fork (leaf 101716972740661) (leaf 66527500738633))) (.fork (.fork (leaf 47834058006599) (leaf 4227345)) (.fork (leaf 57088803) (leaf 136903762043093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4563499)) (leaf 53332555767885)) (.fork (leaf 4571529) (leaf 1223161534459014884901141201006))) (.fork (.fork (leaf 4563499) (leaf 4391281)) (.fork (leaf 70926084153425) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 118207768879239)) (leaf 1054795642494563965795006758954)) (.fork (leaf 136904298930329) (leaf 4505987))) (.fork (.fork (leaf 138003407790235) (leaf 34637770711055)) (.fork (leaf 127008023044231) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 46173003905)) (leaf 461765157637)) (.fork (leaf 53008689) (leaf 4260119))) (.fork (.fork (leaf 70925010280529) (leaf 4489627)) (.fork (leaf 792339658304644129070137081888) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 138003542139035)) (leaf 1084509830362490931463398277174)) (.fork (leaf 136901614297269) (leaf 136905775440055))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 141303956119745)) (.fork (leaf 134702322458677) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 97318389293101)) (leaf 4522491)) (.fork (leaf 127008828317795) (leaf 470624609051))) (.fork (.fork (leaf 57285435) (leaf 70927023808625)) (.fork (leaf 4391263) (leaf 84122774184073)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 732911281978543932467369508872)) (leaf 85218258313243)) (.fork (leaf 631) (leaf 452637237995))) (.fork (.fork (leaf 31339772813353) (leaf 56711925)) (.fork (leaf 46732801122309) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 18144022454287)) (leaf 53942691)) (.fork (leaf 58022805) (leaf 54319569))) (.fork (.fork (leaf 58384741) (leaf 53002939)) (.fork (leaf 66526426767385) (leaf 57072417)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 792339655980340863884071403552)) (.fork (leaf 55073325) (leaf 119310501748873))) (.fork (.fork (leaf 53330676293661) (leaf 140204578693311)) (.fork (leaf 136905775440087) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 457335431929)) (leaf 62129454227497)) (.fork (leaf 461496689413) (leaf 44025258081))) (.fork (.fork (leaf 53598585) (leaf 4309293)) (.fork (leaf 4555177) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 47380054034)) (leaf 4571547)) (.fork (leaf 53823291506) (leaf 55810695))) (.fork (.fork (leaf 4292987) (leaf 141304358969537)) (.fork (leaf 5014110) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4260209)) (leaf 454248047345)) (.fork (leaf 58384725) (leaf 463107498759))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 440690401997)) (.fork (leaf 57449295) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 136904835899561)) (leaf 53331750412365)) (.fork (leaf 18143888236565) (leaf 112706183602245))) (.fork (.fork (leaf 123709622493337) (leaf 1158778375661147563935220793428)) (.fork (leaf 58384717) (leaf 447939044063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 46734412161093)) (leaf 120407194820635)) (.fork (leaf 57662313) (leaf 4424081))) (.fork (.fork (leaf 4325757) (leaf 4243739)) (.fork (leaf 871577492225609516479488393248) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 66528305913909)) (leaf 452368769771)) (.fork (leaf 29138736029701) (leaf 4211027))) (.fork (.fork (leaf 70926889525313) (leaf 43085619283)) (.fork (leaf 53778831) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 61027123585063)) (leaf 62128917192777)) (.fork (leaf 35737416622125) (leaf 53328528777233))) (.fork (.fork (leaf 4571523) (leaf 172)) (.fork (leaf 4210967) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 4276581)) (leaf 106114751766697)) (.fork (leaf 99517816021045) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 4276503) (leaf 4571545)) (.fork (leaf 911196408632676376074215096368) (leaf 851768033450251791294591041560))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 577)) (leaf 123705863954577)) (.fork (leaf 457201197817) (leaf 4587993))) (.fork (.fork (leaf 28039358603267) (leaf 35736342700049)) (.fork (leaf 138003407855771) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 34637770743847)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4522497) (leaf 38521659407))) (.fork (.fork (leaf 134702591025205) (leaf 475322802985)) (.fork (leaf 4325759) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 106115557138605)) (leaf 138004616012003)) (.fork (leaf 1079557465668652625655670014100) (leaf 4243757))) (.fork (.fork (leaf 4571543) (leaf 1168690358751333830316596461656)) (.fork (leaf 4309265) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 585)) (leaf 135805190037671)) (.fork (leaf 70927023611969) (leaf 34638307647519))) (.fork (.fork (leaf 4489697) (leaf 66528306044981)) (.fork (leaf 98416693764227) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4342101)) (leaf 58384685)) (.fork (leaf 64328477483107) (leaf 64328208916533))) (.fork (.fork (leaf 53330676293657) (leaf 62128917192781)) (.fork (leaf 100615985488007) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4407695)) (leaf 53332287332425)) (.fork (leaf 70927023825015) (leaf 50467438656))) (.fork (.fork (leaf 53017886822) (leaf 4473289)) (.fork (leaf 1015176725534081272640691126410) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53332555702301)) (leaf 101717107974313)) (.fork (leaf 1143928535577249675705230868558) (leaf 5014111))) (.fork (.fork (leaf 4424185) (leaf 5021748)) (.fork (leaf 4309361) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4473257)) (leaf 463241732871)) (.fork (leaf 46734143692805) (leaf 42951385169))) (.fork (.fork (leaf 92918464454791) (leaf 478410187567)) (.fork (leaf 443509318355) (leaf 985462537371051437238592258062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 85221748859011)) (leaf 35737953542169)) (.fork (leaf 4489679) (leaf 57826173))) (.fork (.fork (leaf 136903762026649) (leaf 24740957888517)) (.fork (leaf 55530505150469) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 137997098901595)) (leaf 42336097181701)) (.fork (leaf 128106594902153) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 49796268086) (leaf 62129722466349)) (.fork (leaf 135805189939383) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 62125695688749)) (leaf 822024830477183337389646970892)) (.fork (leaf 70926889607261) (leaf 4456929))) (.fork (.fork (leaf 100616656707719) (leaf 472369652513)) (.fork (leaf 80823433846787) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 33538661785629)) (leaf 4440493)) (.fork (leaf 931005867408065628105368862776) (leaf 70926084087873))) (.fork (.fork (leaf 130307497500845) (leaf 42414448713)) (.fork (leaf 95111849811981) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1247920940039705221737177874552)) (leaf 4260161)) (.fork (leaf 34636696870935) (leaf 4522489))) (.fork (.fork (leaf 42334217805837) (leaf 673482905652448238364382052360)) (.fork (leaf 473846227747) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 99517815234611)) (leaf 91819355463811)) (.fork (leaf 4358441) (leaf 4243797))) (.fork (.fork (leaf 35738356211743) (leaf 138005152948451)) (.fork (leaf 57645927) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53762445)) (leaf 140204578889919)) (.fork (leaf 4325729) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 129207851573347) (leaf 18144022437911)) (.fork (leaf 615) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 4456849)) (leaf 4227357)) (.fork (leaf 4210975) (leaf 48934106505287))) (.fork (.fork (leaf 42334217707533) (leaf 70922862583841)) (.fork (leaf 56171187) (leaf 53332287299657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 70926084202601)) (leaf 136904298930377)) (.fork (leaf 55528894341157) (leaf 4456897))) (.fork (.fork (leaf 4260137) (leaf 141304224751809)) (.fork (leaf 48934106505241) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 633)) (leaf 95115071070253)) (.fork (leaf 4374813) (leaf 4407707))) (.fork (.fork (leaf 112706183635021) (leaf 693292364427729395758477246472)) (.fork (leaf 54494462076) (leaf 127007486189767))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 443777786579)) (leaf 4358463)) (.fork (leaf 911196409186092210184164016208) (leaf 24740957921293))) (.fork (.fork (leaf 94018647187587) (leaf 48185458718)) (.fork (leaf 54532587) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 112705378295877)) (leaf 970605442699177659059233914888)) (.fork (leaf 112711552868493) (leaf 475188568873))) (.fork (.fork (leaf 58384665) (leaf 136903762043081)) (.fork (leaf 139103322218701) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 23641312026627)) (leaf 4358525)) (.fork (leaf 137997233119323) (leaf 136904298930389))) (.fork (.fork (leaf 119311441764505) (leaf 136904835915977)) (.fork (leaf 35737953558581) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 7129)) (leaf 136901614280857)) (.fork (leaf 437334549187) (leaf 69825498701903))) (.fork (.fork (leaf 53565813) (leaf 47245819920)) (.fork (leaf 54876693) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 120406926254107)) (leaf 103915996995637)) (.fork (leaf 4489725) (leaf 125906229502117))) (.fork (.fork (leaf 4571561) (leaf 4227441)) (.fork (leaf 35737416605737) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 54680061)) (.fork (leaf 4497955) (leaf 123708011454623))) (.fork (.fork (leaf 469013799703) (leaf 136904835899593)) (.fork (leaf 4440573) (leaf 53332287348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4c52d4ae594b2184452d4ae394b20b9c52d4ae194b211fc52d4adf94b219fc2b34add94b20e442b34adb8ae2296256cc5ed0f592b5e2f684de95ab17b4210830495a718dc52d4ad18686296a567c03b14b52b364538a5a9597175c52d4ac98586296a563ca5b005a09224b5c96b14b52b1652d860904912b0e4368a5a958316a452d4abf851a296a55ec6f914b52aee2078a5a9573040452d4ab789ba296a55ac1bb14b52ace19f8a5a9563296430a8a5a955f29641758a5a955b1d2452d4aab94b6120452c4aa994b6206452c4aa794b6155452c4aa594b608ac52c4aa394b61a6452c4aa194b20ecc52d4a9f94b6028452c4a9d94b621e452c4a9b94b60a6452c4a9994b622bc52c4a9794b6087c1244a9594b61a34124493b9276296a549ca5b046a2962548c3bb14b52a3e0558a5a951b220c52d4a8b8b7a296a544c2a714b52a1e3848a5a950b17b40d14a838b4a11d425e8675040e1e24095873d0f6e0e8402f4a818de2094a53ec2ff08b1293652684cb050d29763678a5b12d6259c52e4a7f941a1e8c2dd848914ee283c27283af14fe29345078a0914de0ae41dc828705e2132c1f58227021629f253fc27b065e0a1a53ec451036d29de3bd8a0914ed29ee10c868913ea27e43c14a798ef629de3f281b694df292445f898b1312084c0a885f714a129d653289231242247c53a8921123e29bc11c4a75910e274411c855f0c160252539c86f14e313844514a6f94ca0b8404a868b0c1613842af88a313a607e45354a6d8a3a13941d78033065e089c143810b140e11440db4a6b91f223ec3e1842d00c60f8a52bca49117e084c0a885f714a929a65328a6908f6025452b89190471295e2d5847b10de138404a874314ad29a6532847b012a247411c4a678b5629960df8a6391fa23ec531825b0cca1c7c15f81f9110e018c4d6842c94c70f8c47c87c3134e26a421688870af60afc3324a6184f60cbc1d74a5f8abe246411c4a578abe295c4e988a3085a07e40314a5d83f6013a52cc84314b1296e2bb8a598cee0e1a52bca57123208e252bc55f13a208e448d888694ab28c451b8a53873e261c3424a51873e28bc3424a4f850e282c3d14a4d90c6292e3fe8a49917e0b4a523c5fb09312916237849894870e5424c4a4183c2126251fc49906c605f251ec499107205f251dc499049605f251cc4990d6205f251bc499079a05f251ac4990ec605f2519c499093a05f2518c499030205f2517c499061205f2516c499075a1aaa515c49901321aaa514c49910e61aaa513c4990b5e1aaa512c4f30acd288e0e7856694431aac2f28498943f1aac1658498943b1aac393849894371aac22b849894331e943554a1789ae1aaa50ac5cb0d55284e38c86aa942318943554a0f8d561d541e44a0d8d5605bc1e44a0b8d5620a41e44a098d5608ec1e44a078d561a8c1e44a058d560ef41e44a038d560aac1e44a018932066c05b49ff89320c5c05b49fd8932006c05b49fb8932236c05b49f98d561ad418249f78d560f5418249f58d56030c18249f38d561da418249f190ae159a4f7c4190acd27b63d9856693d7139c2b349e98662159a4f3c567087209224f2c5670f9a09224f1c379016d278603580b693bf212c05b49dd8b0602da4edc3b7016d276605b887f0ebd275e05b82a30ebd275605b84270ebd274e05b87bf0ebd274605b84f50ebd273e05b86b90609273605b83d70609272e05b80c50609272605b876f0609271e16f8566938b0c140af80b693870c1440780b693830c142a280b6937f033c18249bd895e0c124ddc19d060926e618c8304936f237418249b58c320c124d9c2ed060926c618287b9000126be18281c9000126b6182834f000126ae1828045000126a618285e10001269e18282c500012696201817c934703bc0be49a18f3a05f24cfc4d502f9267619a817c933717240be4999856e05f24cbc24f02f92656359817c93270f4c0be499182fa23c424c498f82fa18b424c498d85fa05f24c5c17d047e12624c4c17d111e12624c3c17d0e2612624c2c3830491260e03a82489303214c124497f8b1e09224bec26b049125ee368824892f315741e44977846e0f224bac3c909f21aaa4b9c17d021a1d7a4b8c17d0f6a1d7a4b7c17d09d21d7a4b6c17d038a1d7a4b5c8cf049125a609e824892cf1fa412449658a4209224b1c20304912586336824892bf0dfc124495d909e09224adc58904912566133824892af1b341244955849201742b34953849220ec2b349518ada09224a7c249049a159a4a6c249079e159a4a5c249017a159a4a4c249093e159a4a3c2490306159a4a2c2490616159a4a1c2490012159a4a0c2490c56159a49fc2490926159a49ec2490162159a49dc3a9049124e6242875e926f20743af49358ab21d7a499c22f0ebd24c634e875e925f02943af492d90f61d7a495c2c70ebd24a63af8671016d249e3af8073016d24962c6875e92471d7c06e80b692431d7c25d80b6923f1d7c46280b6923b1d7c16c80b692371d7c39c80b692331d7c23980b6922f1d7c2148000922b1d7c08b800092271d7c3e08000922304bc124490f8fb60922486c50f0491242e0f782489213197c124490786d60922482c001107e1d7a481c00104aa1d7a480c31d000123fe00084cd060923f60008361060923ee000805b060923e600088350609) (q (ReplayFast.packedGroup 6 0xd5262cc3e311f21f0a5a7cb4f18af29845a84c5589b207b2629c8b90cf531464ba8b1d152a22ec08f88650efa18845428aab0ea1313e35d827509222e765ce8532936f2ca445889b709e13136170868b0471312e4fb89f3144a15e437e4b538a1a06e4045873d0f1219d44598881057229be5378b53050d2d2e0dc850c94e326ac5c2816a94e7275c4ea82e114e608e447e868b14e2221a529c05515461cba524ca3b146a084c5248b4b14a5312658980fb0d861caa5ccc0c71731311e5ca876a988b299423d83f702d5310e38e8b7095d30f14574882e987f2c8c5628c3e98831b9c2b780f0987f1dd455d84fa987b2c5c0784bcf979e06d261dc7d90d6d30e61098596986f05543988830986b0fac5278a05036d30ce4f989f5039930c60aa8c2f853a23b45084c2d8292217a5d6c2ff0eb12a0615c8bb503a2051413680250a821e9c540868714fe2eb2530ca2f146e28e41cf8a61050d30ae1ab8c298cd20aa2613cbcb0e5130961df843098470fdc5a4855e971f2e3c4c38b4e97fb05545fe4b9b947e1e8c51e84e517360eba5ddc3bf17760bd2610c321011d2e6e51d8b9b130e307e342828716963076197821304f5306e3db8ba698332b444794c1787fa0e4c29c873314a5305631d81fe982719d406f4c1184fa002c4c64bfb8ef612225c7ca55075e0d1c2728875171e1e8c5fd8286981f2ccc4794c0d91aa026a605c4830315302622386b6980f29dc2444bb39766094a5d8c52d1762094a602c52d0da607a25e2cbc50f45300e3b586bb09213006044839f1492165a5ffc32d00a12ff6141804697f7235451c8bf987fa1a145fbc73307252956235821304f6183c19783fd050e0e4c29c873314a92f9e5a7851d07d60bc42dd83b909120ae43bd8be70cd52e562538b94972705cc5c94b918f8e2e4252bca5700392936526854e94cf08345334bb5976a08ca527ca4f08a12fd62db82ff03ad2f865f0879297e721d446a828697e3000c20a862e97df094c5f6c4d90cb92dd65138a2b056929665848a2514b21e5c5ba827f17d70bfc2694be9882a000a5d4c601083e2ea25f3ca35147a28fc1cf82870f4614e431d83fd11aa21d25d9c35517652f9639e83a097c7116c3694be18d0a1ccc3404bdf814e2f7608d8306939f2cc44e74bdb85fe16da528c3fd072614e43998a5097b322ac0ff81b696572cac3224bc985fe21425a7cb4f050e28c45c784e517920e7a5ebc6930dd92f5613a860a97a704ac02f845b042e0fbc3004b9b947a2e6c1434bd188b60fba5e7c6e30c9d2f363008ba8979708b443e4bc98a720ebc1fe860e978f18ec3354bc5875e13925bbcb7710552f0e584879696e32b745b84bc1864209a25dfc275023a2ef60298532977704745dcc0530ff12ede44088b2976b238452bc2610276293e5278227149b00cc5268a5704f52e9e045873d174e1e225d9c52d176303e41f78baf8c021a1a5cfcb9f0a652eb63008355175714b41f74a7994f21d3c01a4ba9842e017a525c32f149602225d3c52d0fe60fbc09586011746085c128805e974b120c2f34ba39132296c2e34ba18d4a1c3a5cfc0530ed6047435d8491077d2e761df811d00a52e6e51a8a3f073e29863d18a4914c213924e7c9cf13f227fc5158184973320ac5cbc67b015e13fc45c4a4f8386042c52783ae972b15845c9c88b03b22e462f8838914cd2e3e50587a2971b1e2439e4b8b890605fa5c4cadd02f12e1e3b5818f0d761d5a5c2c8f90f860f8c53483f70cf622e427f80af1056031c3b54b83931e0d925c0c7771292097a4dac497136a09125bfc90716260b44496c147125a08225abcb57110d2df633d876b1172031c27f882b015d2dee4d3842c96f31384345823896ef031c3b54b5d96ba23da5bacb3304a21edc56d812496d70c1c5b5817096e7023c190830096e32c0c3ad4b6f958a0974367835a96db26ac4d78a6a96d7206c0ca4943951a250c488896b0a0a016407081cb0d8e2a125b4c2ff11ed2d9e371887096cb0c841c54b63890612925b0c2a116bf1b8c0da4b5d85fe0052539c9191236157c443860b14e52d6e43784e096b3299423d83f702d52d5e45181f894cf05ac3c6816114cd293e3d18a0b146628e45278b4b0d0a261c5aa4a4f842609ec1978a4e96ab0e7c1438a4916a709ec1974b5196961a125a7c21304f60cbc1d7834709ca21d43d188d514662d361fe8539073d2d2e45f85f6949329240a84a4b9496020a5a4c74314cd299604a8a6494c71ebc5314b4780fa216a5a2c59504e12d0e36a83f09683130c0d64b3f865200aa59ec8cd0c0d2cee16e8740967311e40ae4b37901a150a59ac2190d112cce1d18092966321ac2d34b2f85161bda596c40d01fd2cae19e80389653227c2e74b2785761c6a592c44902612c8e3ee8510964307d43304b1f86de018258ec0cd0ee52c6e255819896330c5400b4b1791ae184a58ac2e90e8d2c4e40b8552962308a434b4a5982c62962587c54b14b12c361118a5896171a4452c4b0994b20e142b349f193e22962583c4bf14b12c160d48a5896070c9452c4b01804e296257fc8c914b12bf63018a5895f70b6c52c4af98e7e296257bc47714b12bd60ac8a5895e7095c52c4a5b94b21af452d4af194b20f6c52d4aef94b2032452d4aed94b21dc452d4aeb94b212a452d4ae994b2065c52d4ae794b2) (ReplayFast.packedGroup 6 0x321c60449518cd2141c4a84a858cd20fb45424dd58cd20dda6e9c6690e21374628180d51509373e28188ac9b9b140c2f14dcb8a0608526e4c50303cd284608d84a31421371e08d88f49b8b10540c98a1093d3105407589e895ab105434d8ad49b8710542e24dc1882a0e926dfc415075536f617f828901ed36ee17f8311142136e617f80a315a936de056812312a1249605687251249328e056829f194536d60568263150936ce05688889b6302b42e14daf815a074a4c6c8590eca26326d6c8590fa225425c1c859087e2e0a6d5c85903f936a642c85c09b4f21641574af3894207c45794da589421b844f449db8942121c4ed48ff89420dc447f4da38942059c56a4da1894222126cfc4a11125367625086dc9b3712840ab4d998942086a6cbc4a110153656190840901ed364e190869f13b5364619086c111fd363e19080be9b1b0c842154d8b864222da65ac59d05de32d26c4c59d040a24926c3c59d05c536162ce87bc9b0716741b34d818b3a1a9a6bfc509061a2632556c50900322ab26bec5090a4e24926bdc50903ca2e0a6bcc5090f76328a6bbc5090efa2a126bac5090d5d35ce28482409ae314242ec4d6f8a1204526b6c6a1043a0a426b5c6a1074e104a6b4c6a110de298a634c8870b7e0d0409a4b7b910e16fc6348b7a94831b8c3e78a409acf1b8c0098a109acb1b8c4208af29ac71b8c26789e89ac31b8c11889da9abf1b8c2da8ad49abb1b8c1e84cad872e32b26adc717170535663e98b829aaf049c5c14d558cb22e0a6a9c63317053546060898c9a9f061c4c64d4d91b22ab26a5c1e312a1352621b89509a8f04446514d458846328a6a1c703194535062778ca29a7f14146514d3d8fda249269dc141124934e622a89249a6f1b245424d3580b22a12699c2b3148134c621d8a409a5f1db45084d2d86da2bca695c79513d134a60b489da9a4f156c4ed4d259046276a691c74510e93486455866a9a3f06844124d1d8e7a022a68dc3d905f534661d3810698331a941564a679172299a628cc6718a1327e58e8c9e98832c5c620492d962624b25ffcb3d17fd2cce5998c189a2f2ccc0024d15967a0142596cb2d04ed344e59683f89a232cb436c4d0f962e21a2686cb190c19342e59b87e6963f2c7c07e4d0996261caa683cb1908f9341658c80309a072c7c3d44d01963e136a67fcb170dcd33f65a2846499f72ccc21e4cf9968a1aa267bcb330e2933d659982b499e72c5c03b4b35966a0362678cb35034933be594835099db2ca44584ceb96520732674cb29008d339e59484f091ff23fc1f04ce5968a22f2671cb450ac933865a280b299bf2c644694cdd966e155a66dcb3d1195336658b80f099af2c5c1404cd5967a06aa669cb3d0981334659e8326999f2d141674ccd968a17d2665cb2910a933265a38348998f2d1c01f4cc5968e18f2661cb3d0c09330659e8028997f2c4c1044cbd965214a265dcb290ce532e64ba8750996f2c4c3fa4cb5924e1d2a659cb1308b932c6589852e995f2c4c0a34cad93221b92655cb2d0a9132a6596868e994f2ca43204ca5962605c264ccac519312d265918b48994725ac0e54c4f963a313a619cb2918652dc658e8b7096eb2ccc5ba4a5d964629725d1cb3317452ba65a28ae8950b2a545424b83958e2e0a529cb4514a5316e58b8c5a96ff25a45bf4c4393da310a650cb29071a05b442a4c9f92762afc45d4c9d82561fcc3c44c9b882a14d264ccb23009e082c27d4a6d95b629b2626cc7b09c2313413a816a977f2c7c37a4a73963e102a640cb990cba1dac0dc84d90a1a320435d81f9092229cc1df8bbf02d5325e3c58959187d325622187890c8e19d2649c0d101ae03c2648c62711de0c843718761099e27a44e2893d093531664e2849a96f715ec12d88fb16f63162616c6a50e1e0d7c6164c89804a09b4524c145186b07445dacbb501520bc461a827b14920fac644851c972b2e543b54c8f85e20ee25ccc76b17322d62646c5e9191701e4540c4bd188f11d42d28bed97da0da46234a77825a321e6438a7718ea2a02644cc750571321e5cd8a7697db00dc32e833917d92e165c2865d09b226c41294a6982d626a45344b8582d626a45c24bed94e2094a640cb6d04a532166428bed190132164d78252990705ac4d38a6998b20fdc5344c8182d6269c5c24c7f92ae2c7449d8811156a140263ecb45048531ee5b681f91362228c47e888698f326ac62c8a6907ee05aa536cb3313f227cc0878b0f0e2930d61f58c3514da1e8a63bc57305f531d64c58989169d297e5a3866e94cb299411c4c6792ea2a545518c6696932b14071895903a93116622816b07ee2d242af891904712d660b589d507ee2d645a48a5e98e70d4c1f34c7192b22b1439b83530d8a0754614cc2906ed2e4e0638b9298df2d145558aa1117931b64fd8a010df931ae4b9896d12fe123c2274c6991461452633c75115420634542846d04c53196432865712a1318e281843298c310cc281870c98bf1c1c4594c5d8cea1e22627c93b03b5292e5258286971b022c33a8b8c94eb16ec1aa852d07de18043438a3b11fe094c07c816b0a1a2e1432e84d901161cf43c486751166220415c8a75189e1daa62dc4051542167a621cb1d188529de28e83eb05e202a40e8814504da00942a087a70de21a1c129860114ee0fbc244852d0b76))) (q (ReplayFast.packedGroup 6 0x3a3c21a8cea9dd33ba45aa4e4798f63bb45ad4eef9dde27547238bb69ddf31ec5ad8c03173a3bb65ea89191ce93bae6008c391dd3261c5a84ee791a2378c6b589191bc13b9648888771a7d3b8e7718dff1c06251c55088771a7d3b8e76e8833112a244443b8d3f19822aac55089a51c022d444a48e9d1699253e04f8d3f129e354a770c9590f1637fa76fcedd10662254660857512722d446ff8e03169a25245518d529dbb12e416b8edb96a22d3271bce371ad53b665388e4919022cdc4fc89f301ae230472a8c8b1daf2e8c76aca7b17820cca769cd1d17562cdc50789f913e62f6c5f58ba3193a12dc3bf8bcd1d9e292a768c9f513e633bc2088ce69d9f27d44f985d10f0e33ba766c97f0c860f9a765cb6119d53b2623584b905ae2942763cbc3092a33825a7cc0709720b5c5a74b8d971a06e2762cb9d1bcd3b0e4d88b6d1d8323f46344ebf8022397a75eca891d5d3aee3e58c329d73379c6018b9c9413282472c4c33979637044fa89f3135630cc75bcce7051e2b625a5cb9d1a3a2d2c6014e5594fe0d545388a81193a39545db4eb592b632de07d8cb69d6731645048dd918113ac64b1839d096531665388c5f191a317472a4da59b4a24f451084a10ad23162757c48f1a693ab668f8a09141a3052755c9f913ea2cd2754c4ad0e5a3452753c9d313a2357a752ca610a393a8e63a851c9d43258c4b38a6917753a7e16083751a2939c658585790fd62f0c7384e9d8b6212e46a94e9b960a245a74cca07149d3a5e48f892117aa299274ac32b1bf129a66438c02990731e46418a691abd3a4e6f28d69108a2992748c1f70fbe35ac5bd4e8f97ca31742dd8bb706aa3204746cbab17993a2e48388df12593a265ea8a64950712b43e5825119d62e8c37489ce97a737945324c35986a06443118bd297db2a0c5f64e879bce298a742cab91bf53a0e5f98bc69d032cdc6794b3195a22cc273fcc9d17c939f62ba8cd09cf72aec66c4e79957237ea73bce1f00d2319273acde716f139ce4bf8d489ce3125463e4e6f9bc22de2733cde71ccd39b658289b49cd7308c6f2891914c9399e5318e671ad139a668c88d11bc2246462a4e6792322f52646cc5f191a317468e8c809ccb1e847094e638aa22e0a730cad31c25397e4878e5d952234d272dc3231aa5305e2358c169cb3293c6eb4b319a2e2ccc1e18b309caf2ddc5cb4e559a3a3922729cbaf18f638e4468891f1bc53486691898b131234845e38c47146628e45f04d239c62262c4c48d2317e628c451b8be09ca3379c48f8a629c9f25b44b78cd50c6a334a726c97312da25fc2274e4b923e37945324e4983722fbc2868e47973e3132722cc7b1acd390e5eb8c1d1c7738ec5aa4e41923e299471c89211bc22de463d8baf17aa14345cf4e3f9316262471ecc39180238ee5178b50935b321c6018b9d123e38ca5bdcb7b135a16fc2e98134935b26a44d68a6a9c7331dc6164e37973e379a501ca031446324271acafd1bd5313648f8c4c9c67379c5bc4e31931626242358a509c5f2b14591832b09f52ff62258b2917f932e654b8669001e32e2716c93d0cd2158c4464e2b952e140c4738cb89c53288420a86ad18b1389e49e80ad02ea223254cca9910b213ac2ee4e25927a2164416888c9c4728b425088150139388654c859d0082177270fc93d0b3a0f044464e1d952e14243108cb89c372a64284834b0bb92f0e4c786e307fe2f0a70cca210dc602e462c4e17952e063465c4e15952e0bcc65c4e13952e05ec65c4e11927a08f44464e0f931e03b45e14e0d931e16645e14e0b94420f2c62c4c6b8cfa243c6354b6b93da2c7458289c715ba2c4c2e884350f0e2dac1224c3795ba2c742258c3694b3263c2bc8a589397272c58a85a29c1324ec58e86509c0f24ec58e88ba96df259c5918b6e965725cc5954e05964201fa489cb1512261d9a701cac516461932700cac51646013a6ffcac516460d6a6fec93b163a22ea6fdc93b163a14026fccac5164607526fbcac5164613ea6facb1b03b937ce58d84c49be32c8c4f8848c9bdf2c841ac4ded9642192a4e1cb1113861fda6f5cadd163a1d6a5c4cb1d1711309656e8b1d106126d658e8add13692ee658e8add0489245e58e8add092d2cc65988917112129de3b5818f14ee15cc3144b938ed62e4c0c74c778ed629dc63b4c1991d20bd460c8bb894cf23a417a8c2514cd2ef64748c191779314e4748c2518a52e4647480af17212e8617a8ba106be11826f4c2f514ce02bc27f4bd582d62f542af4c23984605aa616cc2d02d5379e0b5827505c137960b583f708f5378e11c86a10a8e104a531c2390d421a2c5314c558472151c0834c0d850e30343764c1d983a0a1a623c28705ca0a4a645c2b90886322c440804a94af0ae401a8a570771323e15c83eb191d2ede5db82b8991b323415282b897c704ac0f48c3517c52a06540820702552f460958c3517a12926524859103d1304e0f48c13188d3226129805f1912201c07c4b9584a61adc62a8b94975f094c5d780f89bc300bc2af4ddf873e022429c86de97c32f841cf4bf781121a145fb86de987330e40444bb5976a13dc2214ddd8c8e110a5f2c05f17ca2fb260ac7a3182a06da526c7a30dda29342724bc7978e1e8a6edc7a3007a01b26ecc7e5036d293e52781b69baf00d41f5861c981300d43bd874e990f) (q (ReplayFast.packedGroup 6 0x31ec73a8c4d166e29c463c8a0f141a27e44f986551da225244b089691dc63b9443b8aab15262a3c5438d6b09c629a46438c3b177606e468e8c5d193a3bbc6038bc5129e29b45d18a4b0af21c8c6a98b549db329545e28c07176e317468e81b91876138c37f8d6b1d662a1c76c8b391af222d4768896917ad253e68e8c5d16060d545d58b3708020ccc5d28bc119e629ec450894e9dc728347718a4d180d3b8e4ea8a71141a2edc62e8d1d037230ec37f8a4d1d653b464848cbe9df33be45068bc518ee30b45cd8a7f06aa31d463d8a0f183a3b445308b5516a23b8c5ce8c030a1a06e468e8c5d176e3bf477c8c75173628345e28a0f1da230745308b511dc62e74601850d0372347462e8bb718ee30b463d8ed31c6e3be463a8b9b141a2f145078ed116aa30745308b511dc62e74601850d0372347462e8bb7169e29fc1aa8a55106622546df8c9d017633044d28dff12ce293277eca69021208940b28ee71412035c6df8c9c989725fc1f34dbf938e347462e8a7f06aa2eac59b89b113f226bc4f9857917461e6c20083331b7e276c5e08c4b13ba278c21a8a7b129f2f3416a8ddc9da728345e28a0f183a29845a88a55112a2aec64c896714993b8e5068bc514aa225463d8e751c8e2cf420b81091dc62aec64c896714993b8e5438a71190e30ec0dc8d1d18ba3bbc7728a089da3283c5068ef9178a307452a8b9b18ea261c5a88c9f149a3b444be8b9d14e231ec73a8e47082e04246438c3b0372347462e8eef1412027c5678e5a9da331dc6168a7f06aa2cdc63d8a0f136226bc6018a690a1a04241128165037234a47738d1d1b8e31745db8a0901ae23040378c9d1bba292c58787911602161c63e4c9f941a327c4b38a4c993f28345e28a55112a327c59c8ed11c022a8c4c28d52993f28345e28a55112a2e6c63a8c7b193e0be47718c77185a234452a889514fe0d5463d89b1135e347462e8bb7141212e47008aa315422ae455d8b3d17423b4c69381c1129e378a771c1b90a1a300c5ce8e75167a2a1c55d8e01132e244469f4c9f941e28345e28c1d130e2d4463b8c2d14aa22545cd8a7f06aa2cdc63d89b113f226bc4f98c9f1dc631dc61688d114fe0d5452a889518f626c44d784b91c022a8455c8abb167a2e745d08c030a1a06e47698d2703823b946f14ee39412153420b8e471b263b9c5ce833306ba2aec6018ba31c0214345a381b91a2a34740de8c5d193a1cd46ee4c9f941a2f1452a8895173631d463d8bb718ba34740dc850d18062e746f38e751c8e07046b58abb150e38044cb89111a7d307e2a889ca9d9f31dc5de4ed1941a2f1463b8c2d14aa2e6c63a8c7b09723b4463b8c2d112a31ec7678b9d180614340dc8d1d18ba2edc504841713962de46f08c9717793b3e63d8e75150e244469f4ed1967a2e74601850d0372347462e8bb71c6f282477dc54d082e3b9a59ecc7b1bce391c0e08d6a9df331647568c7b141e301c2dd8bf306aa2eac77c8c070b760d545d58b3d13f63bec59e8b3913f629c463d89dd0382278c0848e37180e283c62c8ead1dde2edc643896f14de348c4198cc10d9e2f5a71bcc5d1a3a06e42868c3b1c6e34740dc850d14e239245078c591d5a2fcc6038b3718f22aec06b884d118201bc72a8e8f191629ec038858b07022f2c5af8dc71da22cfc7678d1d037214345078c591d5a2fcc63c8895183e327c2e88ee309720b5c71e4c9f93ea27cc21a8cea9d9f11ac61c8c031d9e307c5dd82a912be374c64f4efb9c82391c5db8b9d18ba34740dc850d18053be6759854d02ca105c7208e47173a31dc5348c2d1dce300c55d850d0372347462e8bb7146a28ec7788c17112a3bcc6cd4ef787622b446a94ef595763264779cc591d5a259c5eb4d9b941e31647568d9b17e5272e54389111a7d366e7008c9916a230745a681a717ad3b7e4c28d529daf2a24487830f1a69394e5508d3e983f31e44fc89f3161e3b3c67b8ae71dc631647568a0f168e1b3c16b8c7d17ae1e4460f4ee39c02257c6018bba967b301c2dd835517562cdc4fc89f3167a06e468e8c5d1dc627544ee81c113c62edc72980d71182395476b8ddc9dc72cf40dc8d1d18ba301c2dd83551756283c62c8ead17e639045db8a351476305c59e81b91a3a317460385bb06aa2eac7208bb718ee30b451d8a3513fa3bbc5078c591d5a2fcc59b8c7b13f227cc4d58ee316f2378476f8b3d0372347462e8c070b760d545d58e41176e31dc6168c7b1dc62de46f08895141e3bc47238b9d18b23ab44c38eab044a29a41f98b6f17ad3b7e5a88b4d1dbe321c1128ee701ae23040378c9d1bba366c61c4edf947628d42d88ede9d57317460385bb06aa2eac7208bb718ee30b451a89fd141e31647568bf3166e31ec4fc89f313563b9c06b88c100de32746ee8c011b372e8c20083331b362f047558a7b04f2272a771cb3d0372347462e8c070b760d545d58e41176e31dc6168eef141e31647568bf318f63b8c64382251dce2a1c7724ee3912a28ec51a8edd1dc53bc651d8a351a1b3ba460e4b3d980e14347778c5d1a3a143468d8c2d180e2cdc63d89b113f226bc4f98c81167a04241128ee701ae39545d189db08012cf62868c0718f62cf44ee81c113c63b6471b4b3d9902301c5388e49167a2cdc4fa89b113f226bc4f98d251b262f2c0d983331a1a2e8c0828e55096e) (ReplayFast.packedGroup 6 0x391c6f08d251a322f2c634896504222f346758ce711422cfc7814f019e1a37844ee89e31e02277c4f189dd1a3a31746038b9b14fe0d5477c8b2f166e313446889f513ee26b41088ef8935b3b0c6b6831f1bba29ec0388c9b1a2206c46024f01979a30cc3cd807114f637747848ec31ada1cd47808c9c9e2306e42868c03173a379c72387b11e193c266038b9b14fe0d5477c8b371da93c365068bc514aa22545078c1d123631ec4d88b6d1a3235ac6348a87157625944848d3f1c0232644cb8c569e073c0c5d04f059df231344688c7b18aa3c147868f09180e16ec1aa8bab1e223c3c4d64f119df231344688c551e0a31ec73a8b9d1e1a3c247888c4d11a231547828f0d02ca321c6cd4f119d663c447848c07141e31647568bb71de214dc5eb4f1198ba34740dc850d18053c3e0848e409e1331ec73a8b9d141a31d45cd8c0314d2143452681650372347462e8bb70a6e2822786cc4d11a231547828c7b1cea2e7477c8c591d5a283c5f98ed9112a3c3460385bb06aa2eac7848e410382105c63b8de31d662aec0ad8e0112b22ef2784cf091e1a301c63d8e75173a2edc62e8d1d037214346014d9b98f639d46018b9c9e133c3463d8e75173a283c62c8ead17e63b6444a8c4d16f23be44ea8de118ee3c246268c7b141e3bc451d8a351cea2e7462c8ead17e63b6444a88d118aa3c142a68de315763bcc6cd4f099d66056c7708bbc9e1b31344688c551e0a31ec73a8b9d1df22cbc59b89f5136226bc4f98c751736300c64f8a7f0a1a3b4c1aa81b91bc62eac68e854d020a070462e8d25176e2f2c5048ceb0fde2f32782cc7b1df23c147618e751e1a3c246038b371a3a31747778c871e161fec7594f0d837214346018b9c9e17347462e85bb06aa2eac59786ff10260cb47208bb713f627f468a84fd186608447474f0998f639d45ce8c751736300c534850d0372347462e8bb71d761fec5044ebb94fe0d545d58b2f166e26c44d786ff10263494619821117993c1e506814d14993c1662688d118aa31ec73a8b9d1e0a283c62c8ead17e631ec73a8b9d1db22de47618f071d762cdc77c8eb71d853c1e6268e8b1bc13c160dc850d180539560d38eda9d6f277c4f18d1d180e16ec1aa8bab165e27d44fb89f3135608443fd80e5179a3adc7594ebb941e31647568bf318f639d45ce8ed916f23b0c52e8b9b18ea31ec73a8b9d180614340dc8d1d18ba2edc53f83551df22cdc76ac9df13c634745d58b2f13ea27dc4f989ab04221fec0728bcd14123ade6028d998f6234440a5820f1b322f6c75b8cea94bb3b0c6268e8b1bc13bfe5dd8f03957237f2745c8950caa25944858d09126e37dc7458aa11a693be677c8f031dfe263477f8919189a34646f38de1173a27546018a7f0a1a0d540dc8bab1a3a317452e8a0d189a3bfc48c8d191bc2275448f8d1d18ba2edc6038bc514fe0d544f189dd11a22cdc5078ed51a3a31746268eff123234646f089d514fe0d545078c591d5a2fcc6f38b9d1db2278c4ee88d1166e27e44f987b11ada1b2c18f8c9d1bba29ec2c58b5f1e013b56504884d096e0b542c28d6d193a37745258ed514d929765e68a5d141e3be46268eff123234646f089d518b23ab45f98de7173a3b640ef8a7f13c627744688f03166e1ec46b68a871576343c41e8ddd14f63aec0384a5d989a3bfc48c8d191bc2275448f8bb7180e379c7818929141126365078c591d5a2fcc63d8a0d1d8625944848ed10caa192445a8a551db236a45e28b9d1bce391c4c68d6b0f623acc7648e01154221dc6bc498d9b52247c5438abb1af2380464c8997131924a65068a0f18b23ab45f98b9d1db222544948a5d149924a65078c591d5a2fcc5ce8ed915423b92780cba31672272a77fcf031df231345078c591d5a2fcc63d8e75173a3b6432a88d118aa3bf47614a5b99e6296c6704d2798ea2e6c5db4efd92ca242c65f4c4d98ee30b2781cf03189a3bf45ce4e37977a242c75a4efd837214346014f039df22cdc63d89f913e6347462e8f03189a2e745348ef9141e31647568bf3173a3b6477e8ec318ee195471b8ed112b62ef271bcef9141e31647568bf3173a3b6468e8efd1d86301c5cd8a7f06aa2eac5068bc50caa31ec5bc8e371412349c5e68eff1e013c0e2dd8eef1e060d546438929123e31d471c8bab11a239044ee89e309c61bfc6f18eb301ae21344608e55179a377453d80710b1630cc5af851917453c0e68e8c5d141e31647568ef917e631345ce8ed90caa31ec5db89d518ee30b44688f0318ee30b45078c591d5a3be45f98b9d1db2195448c8de11a323b0c768895b17793c0e5bc8c551bc23b0c4838eb517793c066588c77185a378407d8bbc9dff31dc61688d114fe0d5462e8b3718f627e44f989dd13c6138c6f180d7118232746ee8a7b00e2162c6198b5f0a322e8a693cc77185a234453f835518f6283c4d889af109a12dc2c28de3193a292c2718a6d17d6349a71bccb118ee30b437f8de101f62ef277ecc77185a234468c8c551232378427186ff1ada28245438ee4929f11c419187851c7932ce32180d2996332c44a38cb29db331647568a0d14aa348c5e28c03180e14340dc8d1d18ba2edc51a8a3b182d313662c8ead1df229c463d8a0d189a379c73a8e471a3227544ee89e31d86242476c8e4713aa29fc1aa8ef91bce346476189e313ba)))) (q (q (ReplayFast.packedGroup 6 0x31ec61d8a6903722e7468e8bcd1bce391c76a87b1069a35ac64e869513953b8e48c8a0d180e2f1452a8c4d11a234647628de1190e1bfc2718a091ada26be5438ee49b2724c44d88d93141a301c5e28a550caa31dc63d89af1dc63b945438a6d09c635ac7688de712b62ef2536cc7914d23b444ad8c529dc726bc6038a0d178a295432a8c751da225a47714d93926224644d88c07189a23447618d191d8a378464386ff09c628246c98d6c935f24646038a0d178a295432a8c7718f62d6c5ea8ed112b62ef26c9ca0d178a29545438ee4926331344688c7b1262282473a8c551d861fec6038a0d178a295463b8d9317793bce5ef8ca694bb2a24786c90f1d5d364e4ad8655120e32fa498c9b1141a301c5e28a5503be195463b8f05189a234463d8efd1c8e2de462a8b9d1bc23b0c53488131dce316c49889071a12256c5de492983be2a2c61e4efd98f61bfc73a8a69173926c66038a0d178a29544d88a09169e3bf443b8e531d8634644948de69dfb26c45048c4d11a2315476187fb180e28345e28a550caa3bf2494c929180d26c64d88c07141a2f1452a8895141e30747828c4d11a21ec46c98f0d1bce2e74601850d037229746b6898d1d8625947798a4b180e2e6c53f8355175626ba6c9c9b1180e2e6c53f8355175628345e28a55112a19545078c1d189a234463d8e7518aa2e747618c0312ca143477981b9149626bc77e4a5d980e28345e28a5503be2a1c73d49af9daa08445d449b1980e2e6c53f8355141a2f1452a8895141e30746268c7b16b626c44d78a5d123237845ea8d931a323c345ce83331d86300c4b289090a1a3bcc0dc8a4b1a3a29b464e8a8f0d2a34fa6dfcb510b62298252ecc07141a2f1452a8c4d11a231ec5bc8c5514b93bce55e8c991c022d440108a609e0b29c4782891f1de636fc77c8b8d1e0e36fc77989f89e0f283c62c8ead17e6391c5ce8ed91e0e3be46df8ef31e0a247c6268c7b1a3a31747778bb71a4e321c4fd8eb3044a3aac60f8ee69e0f06e42868c02971b27540848b8c9df336fc7798ef9141a301c4fc8a090a6e29324fcc165082e29a45ce8e469b7f3c1448f8ef91b7e27e47838b9d1a362e7448c891b189a26c45b68de11a3231a44f981b90a1a300a783c9f91b7e3bcc782891f1df22cbc59b8a7118f6379c7238d1913aa27744f18bb718ba34740dc8c3b09c635ac7838eb30fde23047478c8b186601c453d4d1b93aa3aee5db8c031e133174784850c93e7347462e8d270ff63aca783c91b16da26c47838c6893f336fc5078c591d5a2fcc7798f051232246c48f8ef9165e2cdc6268a7118f626c44fc89f316da3aec7238de1173a346476c8c691212346c68e8f0b18ba321c7774d1b8372320461d8bb710263b9c5438d3f167208447478c330f362e8c34a8a809d77275437f8b8d976e2e3461d4f099a3a06e26dfcef31e0a246448d8ef9165e2cdc62688d1141e26c450689f913e62db46038b9b178a29fc52a8355175636fc6038b9b1de63c1448c8ef9189a3c245ce8c0314d2143437f81b91bc23aec68d4f099de63c1448d8a7113622db46f38e471a321bfc6348c3b1e1206e26dfca090fde02446df8b9d180629a428681b91a3a2f3462e8ef513ba278c2718c330f3601c453d8ddd0bf21ffc4608a4b193a35b45878c6919ee24245498d3e9deb31344d88b6d1bc234643fd8c689b7f3be4782891b13622db46f38d190ff631a268dcd191d853bce77981b90a1a346c782891f1b7e32045db8ef91dea327c759815b1e22283c62c8ead17e62cbc2638c1317922e7476c88951dca2a84700895917792f2659b89f513ee391c59e89dd13c6277c4608d111916083c5e48a7a9de73c1448f8dbf1df23bd464f8eb302b6283c62c8ead17e6347462e8bb7146a28ec7788c17112a3b945508ef31c01327e6df8f11193e349c7698c5d16962cf277acdbf1e22283c62c8ead17e63c1448f84171df6391c5ce8ed91806225428681b91a3a31745db8a3514763bc477a8b51183e2d326dfcf111e0a283c5068c0717362f1464f8a551da62d5459e8b9d180614340dc8efb14123b9468e8a7f06aa2a3c6df8c9c9df7313477d8c7a9e233c1448d8ef913622db47888f01135a06e42868ec518d23664782891f1e223c0477c89ad19022edc0dc850d1d8a366c747891b16da26c46348b2f166e039460989ab1c8e300c5ce4d998ff63aca4d5c9f513ee27cc4d589e313be36626cdcf0512363be44d88b6d042231a2762cd1918063b124d6c5bb06aa283c62c8ead17e6246448d891f166e31344d88b6d1a3a31745db89d513f627f451a8a3b1bc2305c68c8c6904223c0c759815b0122394a781c909165e27e40cf8e531a7e2d1c5478d15179e2e9a780cf111e0a246c48f8ef9165e2cdc4fa89b1141a27dc5b68bc51a4e295462e8655024234740dc850d18062e746f38e471a323c344f189df18d2259448482111d1e3bfc3828b651a22304c4048d089dff31e44fa89f319d6339c4508b3f1dfd3c467828a0d180e2f1452a8ef91e2228240ad80911ca63b0c68c89291bcd394e44a89651212394c7004f11980e3c147888c07173629fc1aa8bab141a2f1452a8f0512323be45978b37189a23444fc89f31a3a31747808b9b14fe0d545d58a0d178a29540908c771e0a246448d8ef9165e2cdc62689f5136226bc4f98b6d0f62) (q (ReplayFast.packedGroup 6 0x35046088cd7930a356a668cda91a85398e2a8891115462a847318d4299872aec6fb4b5d96ba37aa528c46b034e1cdc5284b8d88d6259c7008c99034e2942723c1a70e6e304271dcc1d05ae12e471d4a0d92be2ae464c4ee9983a161c28f8ee8990f09646604eb389da339a6c9cb0b1785349e2d88d52941316c44c288c314113b6676c8c1c94132b246a94ed984ca08047744a7194e22e1a77ec9111df9316660e837d08a63ba2507c90b042232fa538cc7f17752cf64ad893181f63422782cf0512622cf45438a71141e31647568bf31db2077c5048d271b263b9475981651cf6321a538c931167a28246c9891f1e0a31647568a71141e28345ce8e47082e2e346618931123e28245ce8e47167a29c46c98b8d150e3c140ef8e7a998729545e28eb317e63b2455d8a87123221dc4888d43194635e46d48cc310b2117a661c07b06761a0c6df8e031986334466b89a5098e2cec4718e0496772cec4b781f2967b24c45048d93167a2e746268c87141e31647568bf31df6349c7598ebb1db2225463b8ee5154238044ac8bbc9d77247c601850d0372347462e8bb7146a3aea504ca09141a301c5e28a5512622d3c5438ee4969f28246038a0d178a29544198a0f183a24c46c98f05167a2e746268a69169e21dc66888951dca2aac5508e011c0625244d28e9d18ad31366268c7b021208947734a09980e28345e28a5503be24c46c98f0514123bec4fc8a87157630f261fc47106463b6a498cc4d18f6364c4988c3f190e23441128de31cea2e745078c591d5a2fcc76b8ed8987f24c463d8e75173a349c61f8eb3141e31647568bf31db222545bc8d931e0a3134468893913aa07046f18abb1c8638044b38bd716a6300a49cca0f18b23ab45f98ed9106622542dd8355175631347208de11272283c62c8ead17e628d451d8ef11dba2dba49ccbb718ba34740dc850d1805390e62c8ead141e0b5c36784b91c852dbe5eb8b6f127214dc66d4ebb94763b7261fcc7b1cea2e7449885bb06aa2eac6c98c591d5a283c0b28417190e390461f89671d762f5a61fc9311b26105c7828c7b1cea2e745078c591d5a2fcc76c81df1df605946438c4d16f2378444a8c3f1266316a75dcef11d753bbe08c8da90b26336c66185750b623042498cc4d11a231ec4988eef1cea2de46f18c07141a3b3c29b8a4c9d9f28346038bc514aa22546c98c4d1412105c4fc8de1192e3b3a6dfc95915763802777c931141a301c5e28a55106622545078c1d1b263c1462688d118f63bbc08484171cea378c5048b9d14d22aec5a78cdb1986380c2d889a518ad3bbe4988a0d180e2f1452a883303be283c60e8d931e0a31344688c7b1dde05945bc8de3141237846df8a6119aa24d462d4eef926228346038bc514aa225462688d118f639d45bc8de3173a37845348c971d9d29866038a0f141a2f1460e85b114c22d442388a4c926328346038bc514aa225463b8d93189a31ec58b854d044a070459e8a0916f22e746f08a69169e3b845de4dbf99b6330c2ba8dbe9b27364c63d8a0d1262247c77789d5176e317468e81b90a1a3b146018ec3173a379c4f186ff09c635ac63c87fb1d662f1452a819f139531e6498891f1b263bbc4ea8bb718ba34740dc850d1d8a3b0c63d8c03173a379c4f184e31ad62a1c37f891118f228346588a55178a3acc43b8d79116a3b444ad8c529963195476889431961278e7778931123e364c4ea8bb718ba34740dc850d18062e746f38ec51d86277c4f189111e0a31ec4fa89f7190e26344b28b2f0ff603941088c131d1e34440a5820f1b3a2f6c6838c5d1a3a06e42868c03122228343d88eb3178a29540908eff1dfa2fb2683cd071ad626ac5438abb069a336454086830d2a35e277eca8f0d2a34fa777c9311232364c6268c591d5a31ec5ad8a0f1bc22f5468c8b9d1d862fcc6938ed91dde24c448c8c7b16b62f545ce8a0f18b23ab45f98ed903be31346f08d191d86364c782898d1dfa08445ce8d270ff63acc5078c591d5a2fcc76c852b1e0606e42868c029dfb3b9c5438e7a9ddf321c77787fb1d66204c773819f13953bbe48c8c7b16b62f545ce8a0f18b23ab45f98ed90caa3b444b48b9d123e3bbc68e81b90a1a300a777ca0f18b23ab462e8bb71de22f5a781c91f0b760d5468e8c5d176e27ec4fe8f029263364c62c8ead18f6283c4988ec312163bbc63b8e75173a2fcc6938ed90caa3bf463d8eef1cea2e745078c591d5a2fcc76c8d931a4e24c476185bb06aa2eac7828c4d11a226c43fd82111d661ec46f18abb180614340dc8d1d179a3adc1a68929193926c64b28c7b1cea2e745078c591d5a2fcc76c8655121632fa77ecefd1d661fec65f895b177938de20d8c0e9ddf364c4988ec31216313462c8ead18f6283c77787fb1c6e24c47618c4d18b23ab463d8a0f13622fcc76c8b791d1637824d8cc7b173a39d271bcc871cea2e745f98d271db23acc4098ee71512237c69a4eef92623b0c6268c591d5a31ec5078eef173a2fcc76c865516f231dc71b8de09e1325bc4b68cd49ddf39d463d4c8794e2321c61d81b91a3a3bbc62e4d279a4e3c246014931989a234462a4d939b2624c44d88c07141a2f1452a8c4d18f63b8c76187fb141229fc37f88131dce067c4e54a7f9b2626c44988ee31d861fec5048211180e2e6c53f8355175628345e28a5514e2) (ReplayFast.packedGroup 6 0x2c645be8a6315122afc5f68f3919522afc68e8c5d13fe27ec4e38b190b760d545d589f113de05944f98c93193a29b45e6843504a231b411080971b4a2fac5778af119f532a661d8ac51c36325a643cb1104e630142638259190e20842d88ca902262f8279cc90f12aa3034187840718a129b64268a6c99bb329c66e4c159576257c6fd4c939512324c61386829e17302453c8e82989338ac0334e8192fe14dc20384b2962b0b5c25c8be09ddf25fc29b80d2996b04642638cb51dde2c547404c87898e321a648cc9111dd3cc64f68b8b16d23cac00a89bb194932d60468259196932465108c909e5f14dc2594e0b8c622da47058d6294f3281c53c4c2b940a29e275bc14f15ee3ada78fcbef1cad386e5448a9511fa0aa42178dd31e06386a796cf2d0b760d545d58baf1e3e30ac68e8c5d0b760d545d58baf0a1a3aac5bd8b1912b6301a615c50d180624646298c229e3f27d47964f2198ba16ec1aa8bab175e14347558b7b18062e74733895b0afa301a507c48f141e37440264c07951a24446038cbf116a35dc3638d789e6f35dc08f4c07951a24440cf88df180d3cb679685bb06aa2eac7204f2d9e5a16ec1aa8bab175e14345328c03173a2f5479b8d1d18ba2edc2dd835517562ebc2868c03146a305c5ac8c531a3a31745db85bb06aa2eac5d7850d1d562dec4878b7d12b63c8468e8c5d0b760d545d58baf0a1a3aac5bd8bb7180627644eb893514d62d645cb89ff13f6243c5be85eb0c9222d40268da9184e327478f88b5184e19246d3895b0a1a30ac63f8c3b170e31ec7974f1f97763c7c62e8bb713b216ec1aa8bab175e143475589d7126a29ac6e68b7b1e623a3c2478c490d86204c4f94c49842227ac3ef8b03147e317462f8d1f1bb628f45f98b59172e16ec6248c5f147e347c785873118293c2e4f587df160616ec5b8881317d227cc3948f0a98932e1c0a78b7110262fa44f987291236332c07a8c0c9e3f30ec78f8aa1061e35da790cf21189230ec40989f29e6f347462e8bb714ca14346018b9d17aa2d647338c531a3a31742868eab16f62a244878929116a0c3c6bb4d17921e2a44542856b15a6345a4d5ccb113553cd663f89aa9e670b5c25c8c109837347464e8bab18362f32798c9eb0fbe2c0c56d8b59172e28fc51e85bb0f6e3c9c3948cf31632204c2e689f31e162e1a797c5cd15fe347464e8adb17562f3409987b719e6050c5af8ba69e5b2fbc72b4f2b876a33a45fe8f29804634ba793cbe9186e26d40118dc498f7123c487898318f5254608c82a91c3e2542792cb771721309e4878011152235da657c95b01ca32ba675cc2719d53c8e61b8a789e430f944984f1f92b61e2c78ec3e51bed30ae55c895b0f160f946fb8c2b12613c6e2478a849e332fbc4c64f17927a382a78ac655122234fc3a68cbe971f242c108892c926f342449b8df698eb31d45cd8bb718ba34745f78b77172e2e3c7618a8d121e34d43638b191a7d3c4e0108eda9b370f9475a4d999512243c2be8d350d8e34fa4d6cafd13693c0654486551216256c69a88df197e15f47614b4b92ba305c3ae8c3f08ce25ec2594bc9956a2f22769c1c11c812f264088c4e9e2307ec12e8e88993f0f941b98e889deb1b0c3338d7c9e172b6c07d86d71e1633cc09f8ddd03120f7465a4f0b962a226c65a83dd1bb930b663b8c2c98b7256c597846318b52a965528d7694f71b0c3338e889cdf03440328e6e98672b0c645ccd9107a343a4f9ca3b146a305c5b6cc5f181228fc51e8bf3178d3b161958ec51c5d246e59b8c5d06aa0b5425b8ddd193a226c56d8cf29677303460285eb1b0e2cea68dc4e31d2d3aae5ad8ef9123e24646018bb7173a27545ea4f0792ae37f26efcdf91b66385a5eccbe117b12fde235898b13122fdc5178dde9df3300c5ce8e3294db2a244ab8abf19b2200c6d385a11bf93b5674b89d313a224d45354a7f92b217ac3248d831b5238bc4894ee3944a34aa4a6cabf12ae2a2454a88fd11f2077c0908d0f19b237f463f883d12261f5432d8a991e0625e4556894d1a693a2e6918d211dff282c77f4b7d94c22edc5be8b589253256c48380fb09623422498c95b120e24c25aec9c7086a17445ae8ca493632bf44d84e1b9c362ab25c7c46b171d26c64d88e349d6f37ac4d8c28f122d2a0e1a68a829e0725dc6fe49ab99b2343c41e891297db2afc63f848b1b4e200c6874eff940e305468f4c619572255c63f8c611c5d341e5a68021187127de4fb8d6893eb24645f789f49caf395c7614c1396fa3b0a4c6cb5b13ef395c6f24b718fbe2dc24facb7d1845250e54882f71a6928865108a1b1ac53b460a98bf899632acc7174bd9988e2f6263cc1211a6a37f45928b3f19d9278e0a98b509d8737945324ec58c6a37e249ac8fd16ad33565f78b7b16b62ddc5cb8de496f723f45bd4a6196fa392a767cbef16ed38e671c88d1123e378a499cb191e09397e0088e5e98b73014657c6f3195d2dbe3758b539306384a721c2951a7d24e65af8ba29daf27a4714c93d1c5130f638e8bb893f3260c7304ebb8732200c75d8dab01a5294e529899d170131ee2d08c509d3b2afc4b1839d1bf9315e4b180871bf92d3e546848f180f2a146a24ebb88e20c8c6084efb88e231361a980d29c0b0df42298c1696771bcc3218ca8934b24444ac8e011bfe2a8c55080e31946))) (q (ReplayFast.packedGroup 6 0x4245ca8b77172e379453081c1091e2a344878d691d262aec78d8b4f1ba20aa42a88c991a9d26ae47c8d691d262aec4d54cd199a237da6bccd791d2607ec5818f229af337dc44a842f182e35e443b8c2b98563c2a60acb09144a32426a3cab9151a25ac4878a95108a31fc6e48df71a8e21243638d4b1a6e225c6d38c1493573c6c285853d055226aa78bcc2b178e30226c6cbef1d862ddc5cb4c439596385a769cbef1da63c9266aca891a693b4e7698cd4941f243c5074ed397de3b4c7618b77172d3b4e4ad8b19180d3cd66f28ec30afa35a258acc071d863b3c5cb4f1f921e3c7a63cc9831a913cc63f181391ac53cb64ac8cb09c83390479685bb06aa2eac5d78f309e5310d47944f318a1a3cc45db8b591806314a798c50d1c96300c6294e419c823cc45818c7913da2b7479685bb06aa2eac5d7850d1d562c545be8f35112a2c64112854d1da630ec5db8959196227ec4ff8a3d147e2d645cb8b87029e310c318830117162da45f48c211b1a0ed430b87291e2d3c4e7758abd1c0232647894bbf918e20146b34f17802a2d7c2e68663138e3c5c6f68bbf1a022b945708ae31ac633cc3f18a230baa32946b38cfb1376284c36d838f19b93cc67208f2d0b760d545d58baf18f23cd463a8b7d18be143448788950b760d545d58b19044a15347698c3b176e28d451f8b5918062eec5068f3116a238bc5468ee51a7e3c2c2a88b4c9e63255c55c878b1bed31e679685bb06aa2eac79a8baf0a1a3aac5bd8c03173a195458c89309c5f29945cf8bd49263256c4988a79980e3a22795c40111ff2e946794b118266243c32a8c750b760d5472f8d09197e327458887fb0f6e23fc6158a791e553a164ad8895024219547428ab91a12166c6fb4f21970e2e5a720cf2d0b760d545d58e411e6a3cb479085bb06aa2eac5d7850d18062e747338b190b760d545d58f2d16fa2fbc79a8a5d179a10d44e38baf0a1a3aac58a85131512300c5ce8b59172e28fc51e8a3513fe27ec68e88951c5e2eac52e8bcd1512243c0ef8957157e397c66c8b37174e2d8463c4e2f97763a044f68c3b1576256464b8e2f19322f545c38b5114ca3adc7728c1f1dfa3cc45a68c9d069a2db2720ce41176d3a0656e8435138e144c4f889ef1d0232944dd89b91c6a0c045c58b69076a3c5c6958a230baa30bc643c155194d27ce1418cee996725fc4ae8cb2925313b45878cf49e432df45f78d1d0b760d545d58baf0a1a3aac32a8b7b1e4229946018b9d1cce24a45ea4f2d98ba34744fa8bef1cad3c7e1088cbe9e6b3cd478f8919184616ec1aa8bab175e14346018c529e6b3cd478f891918462e5c54685bb06aa2eac5d7890f1e5a27d45bb8d1d13e63172799c95d18f527ce48f8bb70a9a27cc43b891f163208946bc8d41187610bc79989a49e6b3c7c2dd835517562ebc286891918463cb479a8c03173a399c629891f176e16ec1aa8bab175e2df46438a8d121e019443b8ca91a89321e4f98a3d147e247c6468d1f1bb6311c51a8c17151a243c58c81651876321c6064f359e3e317468e89f49b93318c6e58dc911f22afc79a4c8792b2247c4bf8c8702320aa42178e471baa35e42a8819f189a2f82643c959157632646438dbe94db25fc33e8eb0990f069c5f04d178022345a5f6c1f70a262eec5f68bcc9b4b04dc6d24bed92ae31ea78fcf1f1a3a31742dd835517562ebc2868eab162a2fb4643850d1c96300c6294c87976e2d646018c52962b16ec1aa8bab1c822edc4eb89d915df24d45354e1b8b62335a794cca5002a2d8c5b48b8902aa3ca278dca89121e3c6a63fc2a91ba631fc70d4a859512243c29e830f15092fb62dd83551756390479689c716323c7c68e8c5d16fa317c68f85bb06aa2eac5d7850d176e27f45008a35147a28fc5ac8a65182e300c5ce8ddb17aa311c5f68bbb15ba27b40fb8aef044a15345818c3b13e625643c58b151dc204641548da91b0e37542c98c8714da3294313801516ca29f45b48c43137e1cc46888dbb180a280c5758cb495df347462e85bb06aa2eac5d7850d176e300c5ac8bed17762e746f38a35182e2df45318aef1a3a31745db8a3f18be347c6ed8a3d163205944f98ebb12ba303275dcd1d18ba271c5db8a3d147e27b40fb8e8113e22b7462f8d1f1bb62d645cb85bb06aa2eac5d7850d1d762a8c55b8b87029e38d43188b8b16d20ed478b8d6312aa1f8c2ea8ca5181a26ec139830f0a6e30143218c49167e03d479c4c4998920f9a75dcd1d18ba271c5db8a3d147e27b40fb8e811d7632944dd89b91c6a18c41808b8b16ce0ed45448c5d176e243c2dd8355192632746368c3095df30ec64b8ca905512f666918eff1316262468f8a0514662f626d2c95915762b1468e8c5d18be348c77f8e3118c2386c6df86cf181929b659785f3180a30344bf8cb299532a24487830f15093ce66538bcc98633a3c247884d150a14f466c4c6d947e28f41288c6d194e288c6184e8195fa27c456e8627002a280c5b48c2f0e6237aa75dca8918ba2edc51f8c5f1a3e376c51e85bb06aa2cbc21a85f31d1e3014606884d12fe190c75d8cd897db347462e8bb7147a317c51f8d1f1bb6311c51a8c1716322df42dd835517562ebc4ab8bed044a153461d89f315721e2c58a8df7055237547408c0c97db255c68e8c5d0a1a300c5ce8de7147e317c68f8ddb147a) (q (ReplayFast.packedGroup 6 0xdcc78a493792ca0f9449b4f159e2a34d2720c5bb06aa2eac7208a3b1d562edc7258baf0a1a300c6298e2f1e1e390451d8eab176e16ec1aa8bab175e14346018b9d123e3be476a8d1f16f6392c53a8bbb038239441fa8b7d17de317c51b8a391d7a3ca45e64ebd9512243c75e8f1b1d1614f473d4a759c8229d451d8eab176e16ec1aa8bab175e14346018b9d1c5e247c77c8d1f16f63c3c4918921163207045428e509e1f3aac72085bb06aa2eac51d8bb7123e2ebc2868ef91a3e2dec5be8f0f1875347e7208a3b1d562edc2dd835517562ebc2868c031c96314c4ad8e2f0b760d545d58e4114763aac5db8baf0a1a300c5ce8b7d121e392c51c8c5f1a3e376c4908a3718ea2c6468d8b1912b6243c4b9896d1242353c61d8dcb1d0a394469187b11e2e1fec53f88b5182a35c44808983089d346e5dd8d1b1876372c72887b114de25b44b78ed3197e19546d78d231c6201ec78b8c0d0d9e330268dce2f13c22c642dd83551756390451d8eab176e2ebc2868c03173a247c77c8ed516fa2fbc4878a3714de25b44b78c5f147231d468d8afd0dfe27ac7288a89141e2f34793800d1da637c46048cbe9a9f256c4908d1b0dfe39445448d4f1b0d3b165598ec49c5f3aac2dd83551756390451d8bb7175e1434490891f1c5d2a1655d8959158a2a2454a8a8518c2343c64589130faa360c6d38a991e063532604cb470caa36bc691807b19823c5a755cc5d1a3a2fbc7558f249cf72c6420b8e7b109a3022755cc5d1a3a3c647558c0716f6070462e8d1d190a2e147208f19126a29ac7558c0716f60fd45f78a61124e28dc51c89f715122c545ca895916ee2e5c6f28ec313563a3c6a38bd91e5327b428989c7086a3ca4652873111de25d47224d4792b2351a58acc5d1a3a3c646038b7b02123aaa603cc5d1a3a256c6038c5d1a3a2fbc7558b1509c627da603cb95180e3b0c7678b96980f0dcc6034bd996ee37a258ac95b18ba347458b8b151e6a3b3c5cb4c7f87622cc2755cc5d1a3a27d45f78e569da71fec0a68bd71e2d39062dd835518ea39045d58baf1da6347462e8b7d13aa2edc4e989d10a1a3aac49a8a6b18fe2dec5ec8c031c962e744c58b511312247c62f890f1cbe327477f850d18062e7462384350a2622544e383f50a1a300c6298b97129a2eec4f681091922329461d8b4d0c4e23bc00a89591576363c5af8b6917b62a0c75b8c2b1d8a2e1a623c1c11d0d3bfe5e68ebd03823a1a4a6c927163225325ecc98b1312347462e8c5f1a3e348c5ec8eff1bb6311c5f08d1d18ba317c68f8ddb1a463bfc718850d18062e7448f8bab1b5214346018b9d123e32c4725850d18060fd4289843519222eec6298d231a3a317462f841702123c5c6d28c3a996307047434da9979a36a4247890f151237444548c6b181936a60e08e869923289458489c715ba27b46488ca498ff39042dd835517562ebc28689d51da6347462e8bb71806392c6298b9d123e2df44938c7518fe2f346d485bb06aa2eac7698c7f179a39045d7850d13aa347462e8bb71806392c6298b9d123e32c44ad8a891632283a658c4e31d0d36a661d8dcb1d0e123c108895b1c962e5c4c5898912e625b44b78c5d18be347c487835516321ec478f86550c9222d46d78d2317b236a46b88c2700f63bfc78b8ddb1962113c64e8e4f1982311c5c3895505aa16145a38be117ee2be46ee82791ce131fe72089d313a216ec1aa8bab175e14347698d1d18ba3aac49a8a6b13aa2edc6018b9d124e247c7258c5316fa31fc61d8dcb1d0e111463a89711776243c4b789731956256c5cb8c5f16321ec46848655112a316c6588b11029e2e1a684c98b131225b44b78c5d18be347c4878d2317b23bfc78b8ddb188e1fec53f8be1116a36bc613807b193a33045a38a589b972b144ad890f152a23e45448abb0a2e372c6848cbf11be12d46e8870d1a9613446fb4c7f9c8216ec1aa8bab175e14347698d1d18ba27545db8c03173a247c63f8e4113aa3b4c68e8c5d176e392c2dd835517562ebc2868c0318ea2df44e989d11d5624d453589711776314c4ad8c5f121e2c644f086ff1986195466a88df197d330e57e89eb12da25bc6918bd91dfe3c5c79387fb001a32fc6f88daf168e01ec6604c7f89c63a1a4b8c90f12de25cc2868c031c96314c6558b9d123e25c44ad890f152a249c5448abf1a9e305463f8c5d18be2a2437f8d8698ff30ec562851718fe32fc6848cc31b9212d42688d4a92e33a1c222813309c630ec4b8896d1a2e327412887b715b6392c5cb897312de317462f8d1f121e2c643d88e8518c2348c7188bd9170e3bfc78b8ddb15f21fec6798b3b19d532ae59380f31956301259dcc5b08c62cea60ac90f116a0c3c6bb4a7f8ff6113465f4d87921e3c5c691830f1a6932ae07286f3195e32ac6c385ea9b972aec0268dcb191629fc6874d4f9512243c3f087fb1b92013465f4ed397de3b4c7924d8d964237da769ce411da636344ac8109172936367698e4117de36345bb8b7d18ba31d46a78ed31c822fbc6c68b77172e37944938c151da604247204c15972a351c0e08d689a9f37a46a789d313a23c6449a8a6b03ee27b456e89c717de2ddc5cb8a8d07ea2984646890f086a329431388ef002a30546c78b5f16d22f6c75b8b9302122e54559832b1af22a0c540869519a21ec47494d4f97ca) (ReplayFast.packedGroup 6 0x28d461f8a53178e28f47788bd7146a28ec5f98c3f1bb6300c2868baf17563a2c59b89ff13f613b408787eb161e32245da846714022fac67d8ae7178e275c4ec8db916d228d451d8a3d17e630fc51f897512f636ec75889ed100a26d2500cd1f0eba02d450089fd041e05b407a8b81197a2d0459381eb165a2922529ceeb0a6e28245a687a114a62d42765cdd70c7e0d347758c891a3e05b47324ddb978e28f45cd8e411de22f5c601850d175e2eac7458b3717e6347c419851d147628d45928129191225ec73280f51dd6384c31f810f0fd62b3c6eb8bb5169a30fc2338b510196376c66d4be3861e2a4420d8ad3181d2cd668f8c8113aa399c72f8a5d16c72f445e64d5f96062ee2566ca9100222b3271bcd1f147628d44008a091db52b36566877f1c6d3a2e5e38a3d173639047788bd71d162fcc28e8c811abe2d8c59782b10be6375c59a8bc7146a28ec51e8bf3187e347c3ae8c811a3a03d45c08f1b15a62b3c5f18b4d00922d4259acbcd191229242868c0316692d8e5e38d5f147a3bc45eb897b1d162fcc68f889516b22e5c6408a3b146a27545b18bc7147a3bc45eb897b1d16347c5e88ecb178e357c4e38e7b147a39047788bd71a3e1d745ac89d913ae101c07a8c890a1a300c5ce8bbb14ea27b458288fd16ae29ac68d81f717d22da427e80151ca232941398c5319662922765c8eb1cc12d8e5d78bcd0a1a03d46018b9d186a384c5518b191caa3c3c1128cfe966b28d451d8c3f1a3e1d745ac8cb318a5357e5e38c77173639045fd8dd9147a3bc45eb897b1cf63a2c68f89d913ae14fc6af8bc7173639045fd8dd9086a39ec29f8b3509fa28f47788bd712f63a2c5f98d1f16b22e5c4fe89fb0a260a0c67483b517163af45b18bff163215347658b7d080e3c3c5e881911cc12d8e5e38e7b173639045fd8dd90a7e144c21a828319d20ed45c58ebd0e0a029c5b1811b07d12d8e5b18a3d1de22f5c59a84fd1ca20a5c31789c71d16147451d8a351bae33145cd8e4117f637644bd8d1f0eba2d641fd8935048e2eac5e88bb515a6064454887ff0836303a49acbaf0a1a300c5dd8963080e14dc2594cc595d233144f78ca504e626e46ca8b41143a186a6afcd5f14d618c449a8a75173a300c2868baf17a22b4c4758e13080e2e844f68b050ba22ee275ecb05186d39465e38a3d17362fcc28e8a3b146a27f44fd8b47187e394259ac9d913ae2f2c56a8513050633a273dcbc7147628d451e8bf31dd63bc45eb8d1f061e39926a7c53b06a61b12728cd151bad3a2e5e38a3d17e63bc468f8a3b146a3a2c7758bd7061e3992745cbc7161e3a2c5cd8e4117f637647288a3d1de227fc4fe89fb17ae353c5738b0515f62c1c67a8e7b06660fec1cd8bc11669353e6a78b5f13fe2c3c4fd8cf515262e8c5928d1f121e34d26a7cbc7147a2e6c7208ef117ae2c3c5fd8dd91ca228ec51a8495083a353c4f789ed150a331458c854d1d79353e5e384950c9e28f45cd8e411de22f5c4bd8b0f17f637647288bf31a3e048428e89fd13f6353c59f8a13100a31f45a38923083a28ec51a8bb09247248c601850d1912188c7588e131bae2a8c1588bff142e2c647654d4f978e107424a8631147a2e6c7208ef117ae2c3c7458bfb1bb2394451d8a35136a33e467083fb0db62ec473d4d1b96b22cfc20380f5191214346018bbb18eb27b44da4ddb978e31dc51e8bf3147628d44ea8ddb1a3e275403280d114ca2f545ce8c030a1a29746444ddb9cce2e74601850d191203d45a58bbc950b31f45098ce09247347c0908b5913aa2e745dd8e67157e285a758cc771a3e1d744ea84671d622e8467fca5d1ccd2ec6112854d198939ee4bd8d1f1cf61434644862301ea2ec45558e12976325ec68f812116b203d47098aa3142e2eec5d88c771a3e077c5ac89d517762e8467f8a769763300c5da8bb10a1939ee68f812116b22e5c6018b8717762ad44b184071bf9285e4b18dfc99ff399c471831f19fd3a2e6168bc718ee2e6c7208bfb1bb2394451e8bf31de2347c0908a3b146a27fc4fd89d913ae27546af8a6b15aa18c424a89350f3629d45d18b9d164a300c2868c891d163bac5878cf515ce2b6c7738bd71d3a2e844f68805122e285c67c4e8b9a3e2b2c3758b529e3705b45a94e8980ca3a22794c1371b7d3af65e38a3d17e6347c0908b9913aa3b2c5be8c3b14d232245ce8e9d1ccd2df668f8895147628d455c8e549d9731dc68f889516b228ec51a89d517762e845348e6715763952728c43513fe27ec4ec89d71ca2144c1288eca9ca32b543cd8251174529d65ad89d51dd9347e5e38a3d147628d460b8bf29ccb25ec5658e649df32f1c51e8ef1147628d459f853f1dd62f5c565897b1c253b2e7208bfb17363b2c1418dd899671e3c6594ecb93fe27ec7658ba29c932d6c7878b971bc93ab66478bc50a39317e6eb8a07149d27d64fa8bef1cad2f1e1a38bc7140a317c7568e411bb22fea5e3cc5f1d5a39045e38bfa991b27546168e6898bb30b44684c5f98be317468e8c8d14c339245304ef38506112c4d881551de527a656f8a2313d13c3e5bb8baf187538be67787d719d1392e4888a8d1d5d3bde4c28ef6976f26144c98e1c9da311ac6838c39145e3b424efc435138e277c6524e5592ce326472a8e009d2b2acc74a4eab914a358a4e7c1bd139d3c564b2890f151a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec5d581df0a3a27545f5834d0f6e148c6eb8ee7176a39bc5448c3297d730b45f589d9191a275c59a8ef111fa31a45358baf1a3e397c5e8890f16f627fc4fd89d5061e34d45448ee716062dc45f58a3f147a2fa461b89751b892dc63cd825117453abe644848f1d5e2aac5b74961985a2ebc68f8b351de2397c5e8890f13b232344eb88fd18d229ac5bd8beb13aa25845b88c2d160a243c56e8d1f13fe27ec4eb89d514ba3abc7738a9315361f7c0878ba519e92dc66448b710f0e13b42258b0513fe27ec56d8f2b125226f4679879a96e33b9c544830f1a6933ce5f48c24974b1e6c2008be9174a33cc4de85cd16e2388c4f28af29df3241c1688cbe94f7275453d4ef1978e28f47788bd7163205344b489071a3e195465f4beb98ee2f1c59a8a3d1c823bc45ac8beb17762e846018a750a1a2dec5eb89691df225245e38c77166a2fac5d08a7516f628f47788bd71a3e19544ea8b7f17aa392c532494999122cbc4838d1f0caa2e6c28e89d5197e24b45ea8a650cce1f2c6eb4ef998ee2f1c51e8ef117ae2fac5d08a75166a2dec4838b591776300c2868d1f0caa275477c8c77178e28ec51a8a3d1c822fcc4a48eeb16b22fac5dd8c030a1a2ebc5d08a75166a2dec7448b569df332242478b7f1a6a2f545468a6496af2f1c4ec8a7511fa275c5ab890712c229ac51e8b9b17e62fec4ff89fb1bb214fc77c8b25032226dc5e8893905413be64838d1f1a6a3be45b08c8092932f1c51e8ef11a3e0c3c7328bd69df3276453a88fd13ae2d5c5358283120e347c4ea8ef919aa33a40998e6697d70c3c5f54c3595960a141878e129e572c1c4ff89fb15b63cac4944beb9a3e04845f58bc7147a3bc42038bd697d72fac5518c35024234d45558aa11c2625246fe4c35928e37f25e4c95717912fae5a98d1e9883243c7578aab1e3532064ff89fb15262a4467a8bd092c3347c5878bd11522064469a4e5d8db614fc5744e89978e28f45f98a3b146a3a247758e5d12c230b455089d5157e32045ce8c030a1a2ebc6208ee7021e2fac5e84c41975e2cd468f8b7b120e34d40c88bd109da188c6444c81966a390468f8c8113aa29d46208e6716f6043c4838c351a6925865e38c77147628d451e8bf31d123bac5ac8bbb1742300c2868baf1a3e27544b08e6719163afc68f4c8b97a213b452e8c8892c32ebc68f810f1cbe2f425f5ce5f1a3d39765e38a3b146a28f45f98e891dd639745f58c2d166a258453a8b9d180614345d78d1f13aa397c5e884ed021e322452e8ee697d72f1c63b8e5d147628d451e8b9b1c822fcc7448eeb166e2cd468f80b50a3a2d645dd8ba1180629d42868b7b175e2fac6eb87fb191632242768a5292c3347c0908b7b12c237f2645c48f1995397663b8e5d178e28ec51a8a3d173639045f98e891dd614746458dd7083e1684644850d18062e7467f4e5d974233fa645cbc718ee30b451d8a35147a2fcc7448eeb166a347c0ef89d5191633fc5e38c77147628d451e8bf31d123bac68f8b9d1742300c2868baf12f2168464484ed17a2241c72e4c8b96f629d45ce8ba1180614345d78bab0b42322427685b30bbe2f447738bb5152239bc6454cff978e28ec51a8a3d1c822fcc7448eeb1a3e2d644ea8cff12f216847454cff9776300c2868baf1cbe2f44276810f19fe3222744cc77166e2cd47208d1f048e2e6c28e89d51d12300c2868baf1c6e2a845608ac31742399c53a8b7b120e250c6eb8acd17a21edc7578c889c6f31dc59b8e891806143471b8bc7166e28f44ca8bf29c6f2e845658bc7166a29d45bd890717362ebc5d58b37147a39045f98d1f0606091c28e8a3b146a27545f58dd7159a282471b8bd1169a33f46668b5112f216b466a8bb5027e399a4a1c907175e347c38081c71912250c5e84e6192b6241c68f8655197d390e3338e4297d72ebc68f8beb1a3e275452e8e5f1cce071c5e84beb99120d34529cebf17a13a265e38a3d17e62d644ca8bba966b2f1c51e8ef1166a2f5a4cacac11a3e0c0c51d8a3515960a1467e8ccf13322d445a68995061e384a620cb371a3e077c5cd851d13aa107c2d98dd71cce2a2455f8cd918823a22745c90f1a3e32044ea8e8b166e347c1238b9b0a3a27544878ecb1cce0a6c0878dd717c62f42745cecb179a16cc7334ecb951234d259acbc71c822e6c28e8b351bae3b2c7458a3d17e6347c3ae897f14a625745f583e70cfa25fc68f8c81147628d41878e651cc23bac20f863f16c5294e5298c5316b12fae5e3897f147a2fcc68f8a3b146a0d4c5a8830f169a2b3c7094b35978e294c7658a3d17e62d6451d8a35187e14dc629895d1a3e1d744bd84b29d97294c5cd8e410a3a3b2c5e38a3b146a28f45f987a11dd6294c5ce8e8b083e18fc14d8b349d97375c5e38a3d17e6347c3ae8b59147628d4629897f0a6e257477d8b5112ee2d342d88e5a94a72f1c5cd8c030a1a2ebc5298ecb17a228f47208ef117ae3a2c59b8bf31a3e091c28e8a3b146a280464488eb1cca3bac20f8be31bad2806569897b0ea6376e07a8e1294a72f1c51e8b9b1c823bc45eb8c030a1a2ebc5f98d1f0eba147451d8a35165e17cc15884351492375c6448c3f01ea2e040248f1b16a22b3c5a64ecb978e28f45cd8e411de22f5c601850d1d162fcc28e8a3b146a3b2c5e38a3d1de22f5c7458b3717e6347c181875d1476) (q (ReplayFast.packedGroup 6 0x38145f94bb58a7e2f12614ca5517e6294455e87a11bf230a43624beb8c5e33e2790cf211ad13bc65cb8eaf949a39aa4b0cabf12ae37f24e6ca5517e6161c28f8c169acb3a0c52a8805178927264e489cd1ac9377e4998d3906aa2eac5d7850d18062e746f38e671ad629324c0c981159e2ae452a8bf314a2101c6ef4a35972e39aa730c373171929ee4998da31a720d545d58baf0a1a300c5ce8eec947705545e249378992305a4a5c9331a720d545d58baf0a1a300c5ce8de71a322dec7768a9f1d83274c7608a6a95df09747704b859c3a194a642c933190a2e1478c8aee99af25ec2594da39266274c4e88da29a733a0c69c497d951a07ec7724dad940e282c6ec4d3994aa348c7344d999bca2f4c5ad8d691b322dea482c7c9023e2ece70f8c649adb2eec6b68ec29d2f24cc5d08a331d2e31dc7348bb30a1935060b284171a862e5c4c78a69173a3a5c6a08bab17ce0d526a0c9331e1d24765a38a31145e28cc29f85ff178a30745a88471123a39626a1c4171cd524764998b0b146228cc51283df1b8a383272cce591c813bb67768b7a931724cc4bf8f0f1bd2258c1f3814d1c922dea537c60f149e347c5378a31146e28f2716cbd7173629bc68f4a9f93a22e7e5cf8eec941b26444a8ca55182e2fca4c3cdff13462b144c388950552295447d8dd517ae25fc0698779152a25424c3ce4113460fcc4c38ac5141a32645518a9f15422aec55e8e2d1316247477289111a8634fc5eb86c71092352c6a48b9b1c4e375c6a0850d1806385c6ec8b3f140e2d5449e8a4a9317243c4c58c79120a389447e8d389c5b2a7c4c58a5511f62f5c4bf8d4311fa249469d8d390a3638b406987791b592ab647e88fb131609740fd8d3894f32f5c6a58b9a9adb2eec6b68de513a627445ad8aee971b38cc5328bd5149b274c4e88aee9a832f5c6a08d4b930e28cc5058b549a8324cc4c58b9b1a3e0d545d58bae9a8725fc55089111a86387c2bf8d4b1a81350e488897f15422a7c6d68db71a86146c6a5c19f01a538467088d4a9ba72b14090811f18c629543868bf311f6374c5268e1116322f5c4b38a5112fe2e346ff8a9f07e631944888a78922b21dc6a1493d927a2c2c512820107be364c24a8ce1053635a46298de4949b048452a8bf3149a29445eb4a4d9ba6318c38680e312b22c646ff4dd38242348c3e48c111ba6293448a8c630e1a048469187c91822374c4cb8b191dc129362a88a789ba724544ac812114aa348c3e48c1117e6318c3868dd3149a29e43c58aad17ae29444be8d569c432d6c5bd4a4d8242295469187c9182229340908a5517e6388466b8a5117ad29365eb812114aa2fcc631870d1b6229444be8a4d17193c867908de499af318c38681211a461f24608891512b22ab46d88cd6955b2a8c4c98df89c4304844958d23122a1f246088ac50bde0b341958e21159e36c408f8aad1296356a53cc1211a4623ec3e488fd1b112456487812114aa24545eb4a4d9546356a48ac1211a461f24608898518c623ec708811f158a259c54b8c64927b2c1c5828d6917763792721c20116162c1c14d8a849d0729545f98a331472305a5f9ce8317e5280e5178a3117f22fca741ca0b140e2f1276dc0651dc925ce4b68973089d28f651e89899312262c76d4cd392de25b46694bc7978e28145038e83149638fc7344a8f8d2a2a3c6074eb384a23aca5bcc91f12422de2638cb2318e131fe4c48c7e9de71cc44f58ef295bf2b7c5014b3193122cc2639c95d18e529fe4b2890b14fd2dbe565816d16dd24264848e429d8b25647624c3d960627b461e4e19927a3862710c9151c4137665e38a4d1bb12f165e38bc51bb12e6e526851c97332f1428e4e71944a39c25aec9ed16b92d3e4878b4e9df7257477d4e43951e390a53ac39d142d3be64b48ef896b3145c5ac4caf921632ba731c9851cc5394e1b98e529cb725f472d4e9592b23a52620c5a1188126c64f589b099ab241c66a4e7992be39e259ac6671a7d3bb67768b5a9d33347c28e8e99149e2d545028bc498ef35b47618c03177535b648c8c031776308a5e3cbfb1c8324cc7204ea3957a054c5a44d0d84de334a6afc8a11abd31e654b8c789d5b106c6694c8f829a12ca5bccde116f1240e48289031a9130d64c18c34947b28f46478e99149e28146868eac9cd328f47564c2d985a39a2773cc2d1dcd295e51e85bb14ae3a8c6eb4bd797ae2f1a691cd23178d317662e8d6c93b728f44ed4d25947a34926f0cc2d1bc12e8663b8ba09a6328f46984d33947a34ca520ca3d148134a651e8d2898ab317462a4d61947a358268fca3d191d378e62e8de2983331dc60c4bbd98ee2ef25f9cbf3178d275655c895f1bf93c165e38bd71dd2292a62bcac118ad28f651e8b191e0927e647589f8947b28f42868c03173a275468f8b3514ea2dec5cc8b9b1876327c4b289070caa32fc53c8aa111be34d253ccb35147a14346018b9d14ea2dec5cc8b9b187625944ea8c9f120e347c44a8655126e29e25acc965120e195466a88df197d2e6e51e850d18062e7453a8b3516f62e6c720851d16b228ec4098dd714f61fec7308c52947728f42868c03173a29d459a8b7b120e347c4ea8e67061e335251ecbc7121e28f45f98d1f147628d44b08eeb1d5e2f1c6168a3b146a28f45cd8e4117e625847758baf1a3e2cd47788e5f17a2) (ReplayFast.packedGroup 6 0x211c52a8bf317ae2944659897f18ce23f4217895911f6348c57785371df624942598d51121e18e42dc89790b622cac2274bed9bae26645f68b3f176a35943628bcd06a62fbc5018bd9061e2d3455c8c4f10ce26025f6c42f14aa2fcc5eb8a5117da2c647704bed885e29545f98bd714a23a54423891519663b4469c835517562ebc2868c03173a319c7418b991c662f4c5c68b9716ee2e1c5f78d1d179a30140798bed108e29545eb89151a720d545d58c6717a62e5c5bb8bef179a2ebc2868c03173a2e345f98a511966347460280f3085e3a545c38ed1026616cc67e4bed9d0e3ca46df8dd70a2e107c5bd8bed19f9266652a8bf304ca080460b4e439d0629547218bc499fb3a0c52a846319d22f140538dc71cb93b4652a842f12b22fcc2358c391da22af458c8e009e4334e41aa8bab175e14345838afb1e4124de2a68eec98cf319c52a8bf314a22f5a721c29b14aa2fcc721893715d1319e2178b191c07256452a8bf308d638046ff8e6301c6280c5a64ca19a4621dc0fd89a4922b256452a8bf30cfa03d45288cd698f7255c63d498588d629545f9899f14062d3456489850dd6230c2d88cb91aad267e375899f122a194a4cfca551d062e644cf8acb0dd616144c1816d1c3a0b24650499f9bae267c70186eb1596319c67e4e039a720d545d58baf06f634dc61d8f0f13ee2e5c3d88e6a933f2b2c52a86eb168a2fcc7688abd19ca267c4c1816d1c3a10bc58c8e0298df19f429d897f0dd62b2c0b68e1d1c2e194c42384b31702251c4ce8c6f1b69353e4ae8d4e98cf123c48786eb1306319a48ac9831229276669c835517563c3c72489d899fb33f44cc8cce9a6f34e41aa8bab175e14346018b9d1a6d2bfe69c835517562ebc2868aff15ea3c824faca55140625fc1a9846b17e631c461c853b0d8a211c565830f1c3934de40986ff1ccd24565658c8382da38725c7c8fd091e2e3a6d5cacb1a830c3c70e498b92fe2954501835308d62fcc6388c390a761b144238acb061e3872638ca55140625fc63883531a720d545d58baf1d062e644c58d41168e273410086c51e1e30ec6eb857f1b562e5c4fb88fd1512243c64189151d8535066a08a0312fe31c44f9898b1a6e3504501897f18e2262c1878bb5161625fc52a8a03145e3a0c5cc89f5160a368c670841f1a1a375c68e85371df62fbc42389f7121e2a246bb49f59616280c69c835517562ebc2868c03177637a46f28f0f1ad229546f48b7717de347469c835517562ebc2868c031ada0d4c4bf8e8317322f1414189f5166e107c2768dd7193a14dc77d8be31aea211a69bcddf19dd320e47d8d2301a2320a6efcb0b1aca279c6708b371406377c69b8a0312fe34e41aa8bab179a19f42478c7300ce37346654d37972a27ac4da8be9001a37c44f089329bbf25fc69c8355175632145e6867d091e31cc0338dcd1995279e69c83551756279c6ef8c85091e2f326efc97f140634e41aa8bab121e279c6428bcd1bbe19f45448d3693cf18bc5f484951aca2c2c69c8355175626d44f389eb13da2f0c5ca8f0f1c922dec59c8bcd172e3cd45a78ec299df25fc69c835517562ebc2868c03177637a46f28b77121e35a45f78a89179a19f42478d3798e636ac69b49f39a720d545d58b01160a3c3c6f44c8380ca36226d1cb051a720d545d58a551d0618bc003849517d2302c6d089411b46320c5cb8f0f13d626c46f88def08d22f124a0c62f17d23a0c52a8ebd17892c860038c0b0c5e2fa474189eb13623c9c6f88bb916362c6459085d1003e252c4a08cbe9a1b25fc69c83551d0629545cc8b37083e13b42ef8dd7193a325423885371df6106c0658dd51a1927d669c835517562ebc2868c031ada2a245808bbb1bca2d6c4878bb512fe33843178bcb1b6a146c1f38b2f029a33a42898b7a976b3a0c52a8bb49317280c4bf8c711a8234e41aa8bab131635946f48ef91e1d262e6a0898b061e2c1c5858a0312fe31c469c8355175627d45128b07161616cc670862f17962fa424a8bc314aa3a0c5e282c11a720d545d58baf0a1a300c4f988a1184a286467749f39ada04cc4f949f593ea25fc52a8a031a720d545d58e8317322ddc5f78d1d179a19f463988471baa09bc62f8b370536010c0878dd7192a327423880cb1d5927d65cb8de91bca2d6c47e8c45172a2f3433e8c730afe019c28d8dcd171e2dec61e8be90c5e27d46704ef99a720d545d58baf0a1a300c5dd8c4493eb2cdc4fa4b8f9b5e243c47d8d23171e3be46c4892b1b6931162718c4493eb34e41aa8bab19962f3262fc30f160e2c2c69c835519c212546198579193a2b4c70e4c7181c631c2720cc5f1c8124ce49989f49c9324cc7244f0f92663c3a5dfc933177d3c664998f189d0324cc7404f2792663c9a753c9331d4d375e6eb8e40975f24cc5d74d2f926634ba617c933185d359e4998d669b8b24cc6e24a119266284256ac93315a932264998c8897df24cc5f74b9592662e524c5ca0306a625fc5a386c500ce146c487830f1c562aac6da4d419a82019c6318dfc9a83390458e8a5514060d4c4bf8e8317322fcc23583e70d8a14dc0a688df0ef229446eb8d411026262a6a0cd41126634e41aa8bab175e14346018b9d1bce2dec6b58a891e6e25824c5cd3906aa2eac2a6898a93b32e5c5268e6a986728945e14e6f96ee2e5c5e94e0594aa))) (q (ReplayFast.packedGroup 6 0x1b1c70e4c719d0629545cc8ec91bae380c5fc895d12fe2fcc2358c711d0629545cc8ec91bae380c4ae8bf308d627d4564897f0d8e38724facb4d13ea2b0c69b4c719a822d344fa8ac31a6d35065648d7a9c073b4469c8355175611ac52a8bf31c0630e43d08f0f172e2ebc61d8e8317323b246eb895d12fe35045618c7113ed35064fa8b4d159235026b9c95d12fe067c2594c718f6239aa6d1c14f1849380e7688b951a3a34e41aa8bab14aa3c3c7418b991d92375c5f989991c06368c7688b951a720d545d58c711ae631c452a8a0306a63a0c5cc8ec91bae26647688d3906aa2eac7878b97172a2ebc61d8bf912ba25fc4fa86c50afe146c6ba8bcd12822afc4c889f69b47305c6d18a551da234e41aa8bab1e1e2e5c4ec8b95175e30ec5fc8e8317323b246eb862f179633bc7998ed119de18bc5f489d91a720d545d58e491e1e257433e8cd70afe146c5c78b7b18f627cc6f48d6518e93cce5e6841f176a2504799890f17f225744bf89611512318c6bb8067164a12cc59789b69e6726444fb4da39b463a0c52a8b991d92375c4cc841f176a2ba42648bc49b472f3463d89f31bd2359467184c9178933be5ca8d3906aa2eac6b9c40701ea35ca4c8c7b11cd531c65578a5514060d4c7688b951a3a380c7418b991d92375c4cc8bf912ba25fc69c835517562ea4362857f0a3635d45e6841f176a33825d4c9991a720d545d58b3f01ea2ea46704aaf92ba3b4455789f3080e31c25fcce8314aa2e647648dd71da234e41aa8bab17e611ac5a38bf91322283429d8c39161633bc59f840701ea27cc6138f0f172a37a45e6841f1b463382677c46b14aa2fcc5fc853b1872266c5068b471d062e647648dd712ba25fc6778b290cfa0f9c2bf80670a36318c6ba8b171c863ccc77c4cef97f228344ae89f508d629545f9853b187226445a38e8317323b246eb8ed11a720d545d58d7d176e3a5c6b98b94984f3b444f98b0b1a720d5474b8ce1184e39fa77ccef919dd390e594895d13ea2abc7688d651c86377a58bcb29141a25744fa8aaf1da234dc58b8e9d13ce33ba6bacb2912ba27d45578ed11a720d545d58f0f1c922e3c7998b7b1bd2377c6b28c3d17e2390a6b9c94117992ede48a8a0d12ba27d45578b0b1da2390c670841f1bbe33ba74bced11a720d545d58a550dfe24cc74b8da3179935f655f8a359a720d545d58baf1a6e30ec4fb8d3906aa2eac69b87b11e1e28d25fccb471d0629545cc8ec91bae3b445f98d2308d62fe46bf89970bfa30e46be8bb71d0629545e284c91ae635d459f840712f2302c4f98d3906aa2fbc6428b9516ee2f645cb89eb188a26d44fb8be9151218bc5988e7f15d12ede1878bb6981727cc7418a55178a132469c835517562ebc2868c03179a107c3e58ae90c5e001c6e38be91796302c3e289410dfe26c44d389a913b526c66b689b113d628646f88ce7148e3a7a4a0cd3906aa2eac4ec8f0f128237a248acd3906aa2eac48a4e7f883e18fc73f4d7d9a4635fc07a816d176d3b266918ec908e20c8c6bf4ec992ba25fc52a8bf308d63b242d88b4d1afa03d44fa8aa3190535f64ae85371d92348c52a85b11afe23ec47e88771afa0d4c4bf8efb0aea375442e8cad168609bc2358bf3169a106c7688d3906aa2eac6d780d119b62cdc03788c118722c2c4c58d230a6e16c46bf897f1df601a428d8aa10d8e36d24c5c98b167e101c4f98cf9124e327464a8e71139a3c3c5cb8ec2924f34745f28bef190a25045ec4daf92ba14dc47d88fd1a463b2443b8d7d12fe16c46bf8efb0a3636bc034892711fa23ec6918ef5196d249e4938ed11a720d545d58baf0a1a300c5ce8eed1a720d545d58baf1cae34e41aa8bab175e14346018b9d1bce08945314e579876395a764cb190a6e25fc6918a551d9235fc77d8dd504de146c2358bf3169a35c46b7895d11fa23ec66085750d7e35f45958911089e328c4bc8aa113e93b264bf8acf1af524565da8d65179a37a45f78b76948733845218cf89da329545f98d2312b23b4448a8ec915de0aa46d98dd517ae25fc29b8efb096635fc4bb8e1a95df29545f989151d923b4447e88fb1a462bbc6508d7c922b3a0c52a8b991bae2f5c52a8bf314a22452701cd731aea34e41aa8a5517e611ac5878b0b193a2d340088a9118fd245648a851b1b663b4447d8d2311fa2c647708e031af9245648a897f12b2295469c835517562ebc2868c0317e611ac5f68a0d01c60d4c61486c501a630e459f8407029a2c2c4928bbb1bca2d6c6a18b7a97db0c3c7688d231afe2454659895917da29545f98d231afe2fe44bf8e83178a25dc6bd8b39076226042358a5517e61e8461c84c91332101c59f8d3906aa2eac5a08eb31b7a266469c8355083e1f2c57484951b8e25046ae8b5f0f8a32145d389cf1a2936f65e68be5190a301464e87310e5a1eac042863f1b7a075c68a4eb3933234e41aa8bab175e14346018d6d17b22fbc68e8bcd180a327420f87cb05061eac7548bf51d6526060cf80d29ba7374c55c84071c0d249669c8355175629ec5e68bef1e322ddc5bd8b971a8529ee5828999083e3384317800712822fa453d85d113da2ee2633cd3906aa2eac5d7850d18062eec6f28b5b1a862dea5f6c97f1da22b3c70e4ed192b2374c69c8355175629547418b9917e611ac4238ed117ae25fc528891517da) (q (ReplayFast.packedGroup 6 0x20cc7098acf169a2d444d08b1919b535565ec8e41166e35526accbd91c822b443ef8b031452289c5dc8be90c5e33e459b8d5501ea36b26aac48f071a28c451b8951016a332a568c38d146228dc4a8875d12a636b44bf8c3f01ea12ca730ca31146e397c4a84a6b960e28a45138cf90c5e2fa456a8a6a9be728c451b8eeb12a222544f18abd12ca37cc4978e609e3f29b46d64bd997b2282c1aa8bab175e14346018b9d146228dc4a886551d862e5c49b8b1910263c7c4b28f0e926f1ec449b4bd9946228dc7258950975328c451b89510eba25fc4b38c4b0966266c683c1a71469278e5188a371dd6278c6834cef970e3c3c1b98f2c9d2f28cc51c8a3596a22d32619c2c1186525867648895183a292c7518b5092830c3c5a94be7975e1432690ca2f146e2d52766cec90eba3b324c4cbcd17dd2fce4c48bf2947b28f45f94bfb97f63a641e3897297f728dc2dd8bfb08d634845f34d079a0e2fca72ace5517e53c4e7898bf296972d2c5f94eeb9dd62fca4a7c94f17e53b7676e8bf2987f30fc5f94c0198022fca5a6cb4d17e538f671e8bf2987330e45f94bc793062f1a4d7c065135d35de5858a2507be38326f9cabd12ca380273ec5751cfa1c8466d4a4f8aa23b7e5648ede978f14dc77d4e3f97e638fc5e38a4f1a3d2fce3078bf291f3243c47c8df310c20c3c6bb491d8fbe1cc4612492f925e380257fcb07021e3382535cc3d1dd924be4978df898d331a45354c73888233da492c97d18752abe4f08df09d5f37945ad8eae9da315e461949c1899209945744c979d92225464b4a71972e3b240908c0314e137ee764812112ae2b046fd49979d9222544ac8abb108a34fc4cb8e0095f72bec0738ce295ab274c4e88ad4938b27144e08d629a9f269c4d48d249417282c5038d4394de2f12710cde51a863882752cd1f17ce3a945a84f1d8a7e29bc5f98bc5146628e451e4f2d9d9222547964ab3956606bc78e4ec994aa3b245eb4d859512243c2478d769d9329545f9846b12fe3b244238d851406353c52a8d8514060d4c7648847023e25744bf8ed11a720d545d58e8317322c2c557892518e61b1429b867d168e375c57f8bcd123a107c670894112c228d24a0ca2f1da23a5c4a04aff9d0629545cc8d85140625fc7648847124a31cc29b8dd7029a3b4457f4d4f98721e846a749259b0a2abc5858a5514063b2445a895d1da23a0c5cc892508e20c6c6eb890f19de2ea45ca8f1902ca2dec58c8cbe924b03d42038b3f1b0a2abc5858a5514060d4c764884712ba25fc7418b9901a63bbc0a68dd719de2ea45f7892517b133be4cc80f5080e36145178ed11d2e33ba6c2c97f14aa3a0c5cc8bf308d62d346c283b115a235542fe87a11ab1355661c8d551d9222d44ae8ed11706385469c835517562f343e58d3906aa2eac70a8bcd176a107c68e899914aa2fcc60b8a371d9222d4423878112ba25fc7688baf0a1a2cc469c8355175638545e68bb5083e266452a8bf3182e3a0c5908a5517e6305c3d58bb5083e2664741862f1b8e2f2c3e28e9f178a1e7c6734b2195d213245e24b31980a1e3c32183e7080e27cc5988cef0dfe2c8463b4b83972a2fbc5bb8b97121e3c6437f816518462dec0a6892c9aab375c1918d591aaa2e0c6c0883712f22a4463f4b3193323a0c52a8e0315d138562358a5517e62d346c28ad1076225fc07a88271c2a32e46c0856b15222cc26c2c46b14aa2fcc5a68c171d92211c4ae897f1d062e6447d8d85168e0c8c4c989970bfa375c61c8be5168e34e41aa8e8314aa2cfc07a831b103e39fc5fc8d3906aa03d473f8ed1080e27cc59f8a371d9222d43c0895d17562ebc2868c030c5e33bc5e58b171a3a2f3464e87cb164209444db8d6c97cb2f9433e83e70c8605b471588a9084a2cac487844e97cb3b24423895d12fe3b445f283e7029a24544ae8ec9108e25fc5f283e70f1e053469c83551cfe047c7688bab12c22f247908aff1a3a2f3464e8c05176a2c3c3d58ce11b8e1f147544915922a319c5428d3906aa2eac68e8bcd193a2c3c53d4a85962e2e526c2c46b14aa2fcc5a68d5901ea3b244238cb308d629545f98b4d182e25fc7688e83173223ec6c2840708d629545f987a1187227cc69c83551cfe2a142358a5517e61e8461c89991a720d5458b8d1d193a301458787ab1752371c3e28ea8950b2e546778d1d17522c3c64e4d859bae14dc2d88acf12f235545c18d85068a2cac487844e95ff2e5478c816516f52f9669c83551cfe3b2408f8ed11d0629543218bc509922f946e387c515fe347464e8c050f563aa257fcb1717292f967688d3906aa2eac5748bb5122a2f945e68961179232745ca8aff161e2a125fccae91c0713245e24d599d92211c4ae897f09662b3c6b98d5911be38aa764ced114aa3a0c5cc8bf308d63b246eb8e0317f22cfc20380f50f4230e46058e05145e309a605cc17162e11ac52a8bf30f4230e407a8407167e38146054bf99d0629545cc8ec91bae380c5fc895d12fe348c70e8d7f06a61b140338c631652258469b4b29965211ac52a8bf31c3a2d345178d231afe31c461c8e8317323b246eb8e031c0a2eda58bc6ff12652ede74b8bb696532fe44bf895d1a46295470e8d7f06a61b140338c6308d62fcc5a68c7118723a0c5cc8ec91bae380c7028b29162e390c63d8ef89c3b2b3c5fc897f1af6) (ReplayFast.packedGroup 6 0x26160b68984954b3b2425a88df121e2a5447d811f154a24124c2c46b130a30e2505cec919aa3a1a703ce0714160d545d58baf0a1a300c5158a311ad2314c6f24a31946228dc4a88ab3150e244469a86c71632272a515cab31456399c4928e409ccf2acc7338a2b12322c4c50583551756244451a8f0f1c922e5c5bd8417184528d65438a31146e254444a8a349ccf2acc5158b131c0e282c1aa8bab175e14346018b9d1bce35ac4fb8e6716f630ec73084171c8128d64228abb12b2265c64c8a34924b381c505835517562ebc5188a3712a226bc49289f694572c4c505835517562ebc2868c03173a28ac7768b2514160d545598a2b17562ebc2868c03173a381c7338a87146228dc76d8950964b05947204a2b8dfe39045598b131c0e282c1aa8bab175e14346018b9d1bce28c451b8951135e35ac0848b7a9567381c505835517562ebc2868c03173a379c5318a31146e2544544890f061e34d2589ce0714160d545d58baf0a1a300c5898d691bca314c505835517562ebc2868c03173a381c5898e871566241c5188a3712a22a3469a4ab392b6381c58989f717de3474505835517562ebc2868c03173a241c6b48ab3146228dc4a8865514562c9448088df167a32bc7868cbf1d0e2f546028bcd0cce0dcc2318e41187612b41a6810317462f3c5ff4b3d920e28c451b89510caa2c6459e4b13946228dc4a8830f19a92ace5598d1d17de381c5bb8b97162628c451b8d9912a12ace5058355193a2a444838a31146e25440c88d3492cb25945594e61946228dc4be8950991f25a44bf8c8e9c0f381c5188a3712a23b0c546890d061e34d2703ca0b06aa2eac5d7850d1806314c5cb8e07146228dc7308a0b06aa2eac5bb8bef179a2ebc2868bc7170e341c5f88dad1dd5381e505835517562e5c5d7850d18062eec7038a0b06aa2eac5d7850d18062eec4ab8e61172e2ddc5f78bcd173a28c451b8951112a04845168a29144e04cc15e86fb14e22be44ea8af91cc2282c1aa8bab16ee2fbc5e686fb0266255c68e8a31146e25440908f2f12ae28c451b8951024228a45138a07163637d47048dfb1b862cfc5f58eea9e5f260c7978af914160d545188a3712a228b45148007092a365c5af8d031cbe1cec6398c9c9e5f3cbc7758ac1050a3c1a4eacf0f1cf22ae44ea8b1b167e0a147758cf90c5e001c56a8d971dda29cc64f8d8c9c0f29c45bb8bef1c0e2dd458d8af91cc2282c1aa8bab179a367c0038b1e96eb381c505835517563c3c5188a37163625440908e789b5b36b45ba8a31146e25443ae895d12fe1e845658b5311be12ca683ca0b06aa2eac5188a3712a222544f58f0f1b5a341c74a4bc79cc2282c1aa8bab16ee2fbc5e688a116062b7468e8baf0a1a300c5ce8a31146e254444a8a2d1452289c5e385b30f0e2fc467c89e513d618bc0038f0f1b5a2fa45798d07184a2b6c0a78c9d14d62b5464f8ee11dfa2e325e3ca31146e3bac5e38a31146e3bac5058355175625443ae889513d63c3c6d689e31d462d445a68edf0f4235ca5e3cbc71cc2282c1aa8bab16ee2fbc5e68eb70f623c4c5d7850d18062e747768df310263c3a5e3ce41146228dc4a88a09169a2d445188a3712a21d745e38dac9d6f2c0c0a78eb716e63562789ce6114160d545d58b7717de2f345188a3712a222544f68bf1044a3c3c4ac8b191e252fc64508b031452289c2d9878719f22fc45dc4b1f92ae28c451b8951024228a45138e091bf62cfc77585b319f1367e57c8a2d1452281c6cb8d9f1bea269c4d485cd163e14c44ed4e0792ae28c451b89510242381c57c89571cc2282c1aa8bab16ee2fbc5e68a29144e16cc63e8af916ee2fbc5168a290c5e001c24a8bcb1b2e36845af8a731ab22b546f6822514160d545d58baf0a1a300c5ce8e61179a34745188a3712a21954776890b18b6306c551894115422cfc6768b251a69306e5188a3712a2195450583551a3a39845d58bcd1216316c0908a2b1e0e2cfc72f8ced0582306a6f6cad5146e37b263ecc7d19f22d1c59f8dad1bf2313c7874e079dd62b041428e06989f36b44bf8f2e9bf3255c5188a3712a21d7444a8121157237e4627886713061b12797ca31146e25443ae8a29144e31f467c8b470bb62cfc7208f2f1b5935665168a290b9a340a683ca3714621cdc6834b75946e28c429d85fd146931ce5138a2b18e62dd2730ca0b06aa28dc5188e611ab23bac5688ef117de2f6468e8b3f16952f665688a31146e2f647208d591dd62c1c730838d14160d545d58baf0a1a300c5ce89510eba28b45148a2717de347464e8adb021e35b45188a371ab23bac58389510eba28a45138adb021e33dc63e8b471e3d35b667b8c7d1ada2d1c56e8dad12fe2ea42598c3b12d227c46968ad5044a3bb2778c98d16ee3bc267bca27145612545af8b75058233da6b6ca0b06aa2eac5d7850d180635b2568ca31146e35647758ad114160d545d58baf0a1a300c4a88d551776392c5e94b4b993a2b6c5838a29144e28ac0878cf9169612526aaca31146e31044a84b4b96be2dd41608cf69ab328c451b8b6f12a12b465ec8e4115a21f7c5818a31146e282c5148a2b1ab22cfc6d68b4b1aaa30fc16a8b811a3a325448d889b0e521fc45f48bc11bd626fc6784b8197de3c9261fcbd91c82356459f8a31146e36b461f89510eba25fc1c68b81091e)))) (q (q (ReplayFast.packedGroup 6 0x2fbc73489f706aa297473f8ad3151e39ba607cbd11522303a52acd39131a27dc66a8b7a98d734e46218d1d179a28046358c9d1cd20d52607cc3917562f441aa8ad31a3e25b46074e838eba34e2533c8331a7130e61238d3898870f1c69c4953912a34e26b2c1211a7139de0ef8d389d93195469ccd391d920d545d58e771aca254c2358c431872299c69c835517562ebc2868c031d923a0c52a841f13322fa45e28ebd18a63aba6b2cbcd17de3c924ccc46b188630e44a9899914ce35947418a550c5e36ac5748e0312a1254e4a98a5517ae3c644b48e1f17a625ac54a4e1f921e3a0c52a8b991bae387c5eb853712fe23ec69186390a3616e46ad8d5101a60124595830f089e21dc5e94f1994ce39dc69c835517563c64642894b0ba22f3278cca671cee34e41aa8bab089607dc5e68f1916f5254e7418a551732375c70f8bd70a6e25fc47d846b12a6243c5638b4d140627644a98a9512d62f4a4ecc6390a3616e4069804916560c3c227887717a52b1e4a98e1f158e2a546ad495388d6310c61c8a671aca2c144a989d9177227345f4800d1cd5276652a8bd712ce299c69c835517563c3c4ec8b9716b52f4e69c835517562ebc2868c031d92314c5e94a6794aa2f5c4bf8e831732299c4b184071d0229545eb8a67080e258c49d897f1d9223ec235890f17222414501899b14aa2f5c2038963142e374c6be4a17942e318c5528067189524165a68ac7120a37f47048aa1156a23e25c8ca5517ae299c2038b91154e2a7470b8db1142d385e52a8bd7080e258c4bf851b0966237c70b4b9194aa2f5c533840712c625fc54a851b0966237c4878a5517ae299c203896312fe3142740cdd70a6e387c25980670a36318c7408a9d142d3a0652a8bd712c62a526e9ca5517ae258c6e94a679a720d545d58baf0a1a300c7648a669ab729545eb897f0b622b3c6ad4dab88d6310c61c89991aed310e52a8bd71a720d545d58baf0a1a300c7648c4312c6299c6218d3906aa2eac5d7850d18063b246d58c5316b536ae69c835517562ebc2868c031d92314c7574c4394aa2f5c3d0897f188636ac4234c4398862a5454e8aa71d022e4452a8bd70f4225fc25986c511be26745c28ce498872e4452a8bd70f4225fc28d84b311be310a740c46b14062d347408ac9158e2a52564ce8108d6280c5a68ac9172229545eb87a112fe146c6ad819f09652a564878a9514aa2f5c4bf8ec911f6389c6db4e819d02315c69c835517562ebc2868c031d92314c5ad4e819a720d545d58baf0a1a300c7648c531d5d2d6e52a8bd712ce25a469c835517562ebc7648b5b18763c925adce071bca2d6c5bd8e771a720d545d58ec91d063c94740898898af11ac5018b4d18ae34e41aa8bab175e14346018ec914cd315e5648b9114aa2f5c62b8a5517ae258c49d8ac712fe3b2447d87c91af6047a5c8ca5517ae11ac5c84e7794aa2f5c2358e771c4230e45c8c53b0bfa2e42710cd3906aa2eac5d7850d18063b246298b451cee387c52a8bd70cfa03d44bf8ec911fa23ec6918a95121e123c71089691b9938867418a55173239dc70f8e211bad37366e6804d1c222dfc4b58d3c9b9b37346e78dd1199632ec5488a890dde342a70fca5517ae11ac23883231723280c5a64e779a720d545d58ec91cee2e4473b8a5517ae387c4b1846b1972267c61c89f31d92254c4c28d3906aa2eac5d7850d1806355c6928c531d5d2e467878b909a4b35944d389a91cda2fa40068d25182327846f84d579d9234e41aa8bab175e14346018a669973387c2358a03169a29545eb896901ea25fc69c835517562ebc2868c031d923a0c5cc816d159e32e46ab85b11bae314c7104e6b92a634e41aa8bab175e14346018ec91be227846298e6a9c3f29545eb867d01ea25fc76488fb1a4612cc2bf88471c3e304452a8bd712fe03d433e84b3108e3614235899f187229545eb897f01ea19f42598a751d92283469c835517562ebc2868c031d062e6449e846b133e30e452a8bd712fe03d433e84b31b6a34e41aa8bab175e14346018dd51aca2eec6f28c451ad13756235899f187229545eb897f01ea19f42598db516023b245068a251baa09bc47d857f1c3e146c4c288fd1a462c6473e8d8912d6244443b8ca3155236da49ecdd7127a35945334c1198222b1c6324e7d961615d473e8cc1166e2ce47634c6594aa2f5c4bf8a95121e319273bca5517ae19f407a897f1646259c6da84b29af739dc6bd498594aa2f5c33e80f512fe3a0c5cc88fd11f6348c2358b47130a375c4cc8c3918de280c5a68e0512ce2af425988470a3637546a08db30aa224bc69d4e059a720d547418a55173226146eb8e0517563c3c7648b90930b2d1c52a8bd70cfa03d44bf8d3906aa2eac2358985141a267c5848a25187227346da8a6d0966323c49f894512a6259c6f48e4913b22b746b28b7b1cda271c7054985968e11ac5018b4d130a27342d88a5517ae25fc5d98847159e35ea5d9ca5517ae19f407a897f1a720d545d58baf1d9212cc4b38c3b1e4936d652a8bd71a720d545d58ec91b6a259c7878b909b6b23ec764857f1c3e211c52a8bd712fe34e41aa8bab152a243c6328ac51e1e2e4253ac06718c6146c52a8bd7121e123c53a8aa11b6937a652a8bd70cfa03d44bf8d3906aa2eac76488fb1bd23c3c54a890f12ce12cc2bf8bb3108d) (q (ReplayFast.packedGroup 6 0x25b458c8cc098ab2ddc5cb4c2d985a315248cc90f1516349c716830f18862fec29b820114ad2a2e71f8d271c5a1e844dd4a4d92fe14dc7804e399c72298c5268de09cef2a2c73b4f0d92fe259c06d8f009bb7349c7168ddb15563c326b4cde714c635ac6b48919149a2f52762cec514ed2d2639b8b48933318fc6074a15977228546f54d29934e26a46944a1197ce379a616cc2d1422266468c8de7173a1bfc534499993322eac1aa8d27123e39a45088c2d12222d5449f87b118b924fe4228c1e922324444cc8bab06aa349c48f8e69183a28bc5a88a11185a24fc4d287b118b9244654b899917560d5469389111ce638b24d2cabb108a32624cccd1913322e746f3499998062ebc2864a119a3228446f3899906aa295c693891f1cd238ec0fd8877134a2ef24cccd191bce2e74601850d17562eba508cd19142229a4601850d175e2eac1aa8a57185a26bc2718c5c94232e746f34be797ce2e725efcbdf1c5d2e5e5cb8ec297cf2f9c6014a9180222a4256fcbd11799316662c8bd698d7375c7328c6a938311c44e04aa7880e258c5534efb92fe14dc77d4c8793062b3c2d88d5298d32eac1aa8b37083e13b463449b9951a3b92483c90716f526ee5658d3896bb10d44f681f715ba2d744dd89b91bd618c41808b8b1c3228841da8d63144617546438c2e96bb10d44f681f715ba32945ae88ef032a2b7c3988a21142139be29b894f19b325fc7804ec39d862a344868d350d8e2c6469f4e4d9a92375a766c95d1d9935466938e6893a31e3c7664cc79bae381c5cd4a0997362f5c6eb8a4b14122d52664ccc9145e331a634ca5717c62f42773c8131dcd274e77689d313a231a268ec90b126539e65dd850d180527061918d489a67119c4a78f0097e7161c28f8bf29e372b3c78d4b33829a24ca548ca9107622cca607cbe90c5e2e2c6938c0f1a6627046a1490794ae1fec483895b163224ca72dc5b11cb52a3e1418e2e9a730c3c5a94de58d863ad2748cd2702aa350a544ca89121e3a4469a4a89889632242868c030fbe243c69a8a891ad2314c6f24a0b8fbe34d45448a8d1d0d3a462258c890a1a300c5ce8de70fbe23f45448a8d14163a426cdcde70fbe23f44878d3515122a345058e9098272b1461d8c1294ab295466a8c3a9a43237c78049619c7e25840108d209c0f069c39b8d4899ab38cc5bd8cd51c0e2a347434e339bce35ac6df88451c65381e4838d349d0738cc5bd496592a62592647ce83191d25867038960925f254c4974ec99d92366a4d7c9af1a713a564a98e949c5b381c7164c3998722a3a4c3c953130d334e5338cd292fb25f469c4c7998f234e2481c9031a713bde77b8d389d973b2c69c4be398722f8a566cc39159931066208d3896a72d4c69c4c35986a34e24fcc9f91a712dbe5b78d389ccb399469c4eef9d063bba500ca011a7124264848d389e0b381c7824f1b9e3634e278acf151a712d665ac8d38977f381c5df4cb39d0632ca762c9531d893c9e7038f2694ff3b2453f49319d9224c266accd51a7138ee7038e3a9e1b3c3469c49a592a6269252eca5d1a713bee7418efa9db3381c76c4ee99c0e3ba262cce0718b13b864a98ee09d6b3b2475a4a09941234e2772cee51a71394e7298d389dfb3bf469c4cbf9d9232fa784ca671e1136fe4a98dbe983f307c69c4d659aca39e25aace0716a934d669a8d389cbf397c69c4e5b9cb634e269fcd3f1a71327664e8d1c9693254c5a44c9992a63262698ce071a6134ce7038d329483381c5204d2f9c0e34ba617ce07185d359e7038d669b8b381c6e24a119c0e2842602cc051a392f365e68d50983b381c60e4c43988639326a9cd531a71292e7038a4a925b3b244964b3398722cca700c9531c0137fe4a98dfe9bef254c6fb4e779cee3362792ce8301a53c0674184b29983299c66049339d9232fa794c95315a63ca276aca611da927de741895d06a61cdc3624973861e243c4b94a4f9c0e34e45a289611a420084527498d9a7204cc69a8a89151a3a1a5f7cbab14920d542638a569d5738647554e8d9a7235446eb8a5718d60d545b78e8c9bc72a245468de293373a0c259899b07cd2e5678a8d389a3b34746a8cd51172a2fbc4c689f716f624cc2718f009aa32fbc4c689f716f635447618b77172d27de4fb8bef1e4a105c49949f7972a04244994f259e4a2aec4fb81c112653c964a98d391e4a25644878b19193239bc546897d1a7e375c2a88d4895a7381c71d86cf17ad354678a8d389e0334e47928bef13ee3c045bb8b969e4b2fbc7924e739a722b144b38e7294f32e6c6eb4d499c0e3a5c6a48b9897372e6c51c8e0717ae29e45a88c1c931f254c6fb8dff157a31ac6eb82d7097238f2635ce07149631ac7038a4b131e35447754c6b980228cc5cc4a61923e38ca693ca33147228f25fdce071a72260c5a38a3d147209947168a570a6e2fec5678d26966b34e44838877151a2cd26a8ca391731389e7648969029a24b2725ce4b1a71352660e896b9a422d42609c96b18252a9e69c89830a6e25cc54b8b53154e2b3c69c8e830a6e35242598e2708e235424b9cc4312e539fe73f863f166e28145cc8bd718d6298273fce070c5e27045028e7f040234c273fce070c5e27045028d771a61376e69c897b0c46376a607cb0b04023382635c30f181e31aa530cc391a720c3c14d8b3714c2) (ReplayFast.packedGroup 6 0x295a786cec31a4e38b45918e911e1a2eec5348b0117e62b7c6ed8c030a1a322478e8ee902ca18bc5e58dc11b8e350c5d78ba110262c6437f8d291dda2b644b48e2f0f3e29240408d1c9e1b349c716897b861e258c203897b121e314256fcddb1cbe18fc20f8ade9647349c5918e2c9c0f325c48c8dbe949f0f945274b23921e2c8c7038d1f061e3c3418d8b53155634d2591cec312fe2c8c7488ea112f22a8c55c8c191ce61de42c080691e4a3c346a983531d4939ce7618e9112f22c8c7508e731d222ae45d08abb15420b3454b819f0a6e053469f8a57126e3a1a739cb191bfd25e67618b231d223a8458c8e00952f3b0c54b897f16463a447508f011e4a101c4bc89771346306478687991a3e39cc6a480691aa53a467618ddb1d2232242868c0318a62b2c6a84bdd97ba34a2565cb971a4e38b45658b771bb63a446448c3b179a39b44a3830f1a86399454487311c7e2c144968c2517d226646bb8e7f17a23bdc5aa4d519aa224b44b04d51972e35445f48ddb1d2232242868acb16ee30ec6938e2d18062e7476a8d1f1c0e3a545c38af7179a39b44a38961133235dc5454d51972e376c7488c890a1a2b2c5bb8c3b1a4e38b46018b9d1daa347c7038e95170e35444b38de71a3223f44b08a6f08d23a6c4f689d3121605347648933149f0dcc5c64961972e2b2c5bb8ddb1d22322461d8e3f157a25642868c03173a3b546a88961149e24bc5c64e919cda1f2c7488acb1a4e251c6f88b05083e303c7748d430c5e001c75e8bcb15aa367467488a10ba23412674cc25143233a2794c4b1171937c671f8d271c5a1e844dd4c0f9d2239b45828c0e9cdb349c7168a571cda37c45658f2914d2295c7368df11e5214dc4bf86cf12ce37bc7808979130e1b3c4b38eef1682349c5658e6d1a86376c601850d19122ebc6b18b050a6e251c77d8ec51966347c23486db1492334c3cf8b371b2a05dc7744987977a3c3468f8d49130e07ec2268e829e1b243c6214f299d86295c5ce8c53120f241c77d8d1e9cdb2b2c693892d1ac638b26f8cd271c5a2e5c7618df1187a27b45658b771bb6358c5828e6d17721744644850d1876300c5ce8c531e5235a26b1cec30a6e358a6f8cec31596349c3188df1172e2b2c5bb8ddb1a4e2cfc7488bbf1e1937c648b8df11c5a2c146b14df19d862b2c69389171c5a25fc6f88ec31a4e251c716891717d218bc6ed8ee9166e299458c8f0894cb347c77d8c53180614345d78c691911358e4bf8df09e1b38b46448e3f0a6e3c3461d4df19c7e253c3d08f011e1a25745348c52922f349c29b8e2c95972b7469389f117e627ac57e8acb125a245c3188be91c3218bc58c8df1138e05946b18a57144a3ba47168def166e14dc7848e989be32fcc57e89eb122e2fa40068df113c218bc0748acb125a29945308ee90b66337a530cec313d62bf4565892d122e299452b8ddb1a4e32242868c03173a314c4838d1f1df638b2483ca61120d3bee77d8d5e94cb3b0c5f98be9001a37c44f08b191bb6349c6078999179a32247168bd10a1a3bf46018b9f14ca2e746298b7b17aa242c0a68eb4922f2b2c4968afd13d62fcc4f88add1bb6349c7368917177238e45578e2702ca28bc00688e51b822eb4774829b083e2b5a517cdf1102628bc6988d271b822f2c76b8ad70272229420f8ce71432350a698c62f1a6229146718ae9161e2cdc20f8d43179a39fc5e88a9116a9389e7138d1f14ae2fcc4f58afd159624b47368aaf1c72245c4f88add1a4e321c565892d13d639b457e8bf31c4e295c5578e3913e22b7469389c515622c2c74c8e5b1c59321e30f8df11c5a28bc4e08c871d31357e4e08c871a91389e52b8bf313d62bf4565892d1cda2abc7138bb91bb63b545ce8c030a1a32246af85d11242295c3fd8b7916f52486490895b16f22dea490c921123e37845318ac512161f8465f4ac596f22dea557cea70c3e2aba71cce27159624b44f58e6d1bb6349c5128e2d12ba38e47138d271c5a2574565892d13d628947368ac515fa2b2c49689eb122e349c6a184691432289451e85d50fc62fcc6ed8c0314ee143455b8baf191239dc5e58c6919cd39de3178ee91cee2c3c2768a429cef2c6459b8e7717a12b165ce8ed5158a3a645678e5b02ca295a71cce391a4e38b437f816516323b9c5bd890b166538e652b8def1d32247c4908ed5173a300c2868c891abe38e26f7cacf1cb52b1647e8de71a322b12713cec3159624b457e89eb177239b46ed8d2718a62ef460188fd1bce143468c8c891abe17446b489d3121638b47138969029a2e342be8932945f28bc58589c50e1612546f7889d19c527164e289c91ac124b669388051a852b2e71f8acb1a4e38b43d08d38981f107c6074ac593a605344858933125a2b12774cd271a862ba467084c9161628f248cc84517193b167628a6895172f4474c8ef7834e3bda562c57d1719251e4a38a571d86349c7168b4712fe14dc5628f0112ba259c54589191aa23ba45348c52928f2a2c100826514792fce5458ee917e63542562cec31a4e38b45458979158a251c4ae896717f6147c5348c52958b3b0c6938e2d168e321c29b897f15163c94562896f1aa2347c7748d4914d20d4c6294ac5968e349c716853712fe3c946438a97158a240c48789191ce6347c6a48353130e3894556496f9a4e38b429b8b4712de))) (q (q (ReplayFast.packedGroup 6 0x2e2459f8d39159e2f5a5c4c98303ee27b44d489a7171218c45b48d61002a277c20b8bd7179a3a3407a8d3293bb300c6294c219352269c5d7850d0c620c046b08d6718422c644ee89e11e5a34045c34b6b93da2c145b5878707ea2f744da4b379e1a2ebc2868b37175e143448e898312ea3c347688f0f14ba2ebc2868f0d1e1e300c5ce830f12ea3b44582844b0f0e29546a589bf1d2a33545c385b3029e2f7c6978c2494ab3c347688b051e1e112c3c38d4f175e143452a878708962c143178bcb19c1295652a85b31d7a1e1c2258b05160e3b7467087289d7b2f7c5e24a559e1a3c3c7688baf0f0e14346018b9d061e2c1452a8bcb1dba2f1475e863117162b4c1da8bfc94bb2f3452e8b3f100a27e469c8f1b16462ac447f8b551a9628942bc8c2f1c1d29764878a1114ba0c3c5d7850d18062e745058b051a9e111456d8e5f164524766018c52966f292c6018eeb1776314c7878de713062f1459b8bcd123a2cfc78d8bd713ee38f248eca4b1dd62f1459b8bcd160624743188c0101ea2f5a600c9f91a723c6c6008b22966f0c3c581815517be2f5c59b87010f6e31ac5f18b229bcf28447868f0f1bce2dec5ac8b9514c523fe5e28bd713ee3a5a56dcaff021e2b6c47f8006937f352c3c3844b1c7626fc75e828317160ed4717841f198d26fe3c3844b160a359c72c86310542107c61289bf1c5d353e5d7850d18062e746a78eed193e2fa47968da299c33a545f48da39b462e1a76eca3314723b74502841f19c22c3c72f8b2294b71cdc52d4bcb8c5e12545e58ad317f934be5c58d2e97bf112c48e828317bd2ff64ba8bd7140a1cdc0d3841f0f963a5c5fe8d66960f1f7c2228b069c97069c71e4acf93ee2b3c71e4a5d94ba392c5314de792b22ebc2868c03173a379c6f18d6b1cea269448689971c793b465d7850d18062eea52dc1a71d2d2c1e58385b30f0e296a600cab11da23002786cf0d1d9635a41128c2d1e1a3b2c6b48baf0a1a300c2718b9d13a62c644984ca7975e14346018c529d97243c7654d8b9a962f5a765c30f1d953aae4e38add0ba210d450a863106022e2c5b48eab1b160ed400a8ca713863292737c95d1cdd2ee63c38bb894232eac5084be797562f9c73a49d391fa274a5cbcb97175633ba787cbab1e1e2e5a591cb2319392ebe5d58bae97772eec7614c05964630125e6cbab17992e1e5c38b9698a7314c7614f29973a3ca4498cec318a62e744984bb995ba17444e3843516d62ee4318830117163aac4ba8a211b160ed46538d6713871e7c4e149ef97563b0c5d7850d18062eea5cccbd71a963762794c57d1e51281672c8dd7140a2e62775ca3314723baa6b4cbab175e14346b48c0317393c3678689ef1e0a2d4478689ef1e0a34a45d58c51167e25d4620830f12ee101c5e68bab121e3b2c58e8baf0a1a300c5088b9d131a30e45eb8d4b151e2c0471f4a8f9bb20a845474d299496101c5eb4b5196a22eac5918d291b8e2ebc2868eb9121e2cfc5808c41061e25dc5e68ecb187233845878e5f19392d46525840717ad31465d58ec3175e14346284d4b983a28e46a58b5098732c8c59b85b309da30e45314e3f9ace38fc3178ce115d22c2c2648a409c7f3b0c4ba8d6705062c045e58e3f1c5e001c4d98d9714e214c46804f05880e3c1257fcb0f15fd38fe6708ae916162c3452084c91b8927be5d58ec3175e14344f78b2317563c3459f89f11c7e2b744f58afd136a18c45f48b8b1a4e0ed45a38f0519663014755895701ea2f324f7cc0318a5255e22580f308c6329a755c5d51d553c365d58ec3175e143462889571e1931466018c5292af255c487830f13063142680c6db00ae340261ccc3919393c364f88f0d138e27bc7168add15fa07dc0848d4f17d238a476b8a1513d2286a786cec31756243c5d7850d1c7e3c345a38f051806323c4bf8b9d18a62dec4ae8e751e022a340cf8b191a7d3c365d58baf0a1a300c7618d27173a314c7868ec31646314c5ce895d13a2301452b8ec31756314c5ce8afd13d63044006861f17d226b47938ec31822003464d8be90c3e19e46298b9d15fa27ac56e89f1143a287c510830f0272366c68989bf1bd53c9e7938bbf179a292c2478bc51b36285252bceed163224c2786c9751a720c3c5678d9b15fa27ac5f48a151b8a2f5c6a58e969437286c6e24e2d9d862eac5d7850d18062eea693c00d1a9e304657e89eb182138fe5d58ec3175e14346018bba97572eac591c355164638fc6938e2d0f4226ea706c5791c192c8e6938b231e1a295c6ed8a691c5a3b0c7488bbb12c6101c29b897f149a27044b98d1e9bb7376c78e8c890a1a300c7868a571a4e38b4761898318a63bec29b89731a3d3c767868a571a4e3c747168efb0a6e347c487830f18853c766938e2d1e3a3b0c7868a571d2223ec487830f18d22a9c5d78e789e3b3c745808bf31e1a295c6938ee90c5e12545e58d43183238bc1418ba11daa38b46f78e99144a2c2c6c98c330a3233b25d0cd271e3a2fcc5808ee91a8618bc5e58c191c5e1e7c7488b9d17422ef4601850d175e29247868d2717de38b42038ecc98333a446938c19174225ec7164c199e3a2fcc5808f0d14ae349c60c85131daa38b458c8d1f1382245c4dc8def171a3a646a48a2514ce39f260ccc191e1a349c4838e2c98333b0c7488d271c5a25ec60c4907920e) (ReplayFast.packedGroup 5 0x3bac5d7850d1806292c4d489a7168e314c4ac8e951bce2e1c3ef814f0b9a2c0c31883011ac232cc5eb4b038fbe2c0c6128b3f14762f5c5e6897f0cfa3c02582c9a9134e2d1c5d7850d160a3c3c6018a1113da07dc6298e95170e053c6f58631060235844ba8337184232cc6c54a119e1e2d1c5d7850d180628445ce8c531d2a2e1c71987df0b9a3b645d7850d1d2a2e1c0a78959160a3c5461283011966353a76ccbd71db22e6c6eb897d17ce29fc5bd4cb3996630144bf89590cf236440798bcd0cfa03d47804f1592fe2cfc3c38f010cfa2f32719ce3316f63c545ac8a6297772ebc2868c03177527767868baf13ba31544f78c3b172a24645d78f0d18aa30ec5cf8d4b1daa2cfc3c38805179a376460e896712fe19f4780899b17893b566538baf0a1a2e7c6018b9d1e1a315461d8ed5175e14346018b9d13da2b744e38c3d183a2aec7648dbf16922f1261ecd69187a18c45f48b691c3218bc57f8b231dee2d545848ee29dab3b546b48c3d17d218bc2a68aff16462c6477e8b8d1dc238ec53c491994962f5c5d7850d18062e745258967123235a458c854d131e28144a78eef134637bc71e491992ce2aec48c8c991c96380248cc77512313b567648ed4978b069c4b54b9f975e3c3462a8c3b173e2cfc3c38805179a2f145eb867d14b6259c66c4b9f994e2e7c5ce8baf0a1a300a5cfcbaf1e1a315461d8b9f1d9235a461e86311d4e3c442a68a04973f2f5c4ac8b9f1e5a28cc51c8a5b1d2e254c7318ee11719254e4a98e549e5b2ebc2868f2d170e2c144f68add1d3618c45f48ea70c5e2c346b386db19c62bb45878bb9164628045e64e9b975e14347968b8713da3a6c2348bc49dab3b544ac8abb192e36fc64c8b8d183e26bc52f8d7f0a493b2664b8918972b2ebc2868b951806292c78689dd1d92329a5cfc0e30e6e37fa5cac9dd172a329a616cc2d175e14345bd8b9f153e3b025cacf0d185a2ebc62a8c3b0a1a2e546a58c03173a274c5cb8a2312162f340a687fb173a37645cd8dd7083e39743178ad5193e24c25cacbaf0a1a300c764cc2d175e315461d8b9d13a6242c0a68bd69217242c7648b951719288e4e9821112163b245ca8b8c961b3a9c5868a2315f627145848a40972f2ebc62a8c3b0a1a274c5c38b9712ca2e324eecbaf0a1a277459b8f0d175e14345c48acf160a27b40fb8b6b179a25d47878a4d1a9630844da8a15167e37144fc8d391e362c8c5588b55144a3832526c95913062dac5e68b05149a2cfc4028f1b11fd29364f689a9134e26d43188d61082e2f5c50280f50d9e2932567cbaf0a1a300c5dd4b899496300c7758bbb1e1e25644c18bc50e62)) (q (ReplayFast.packedGroup 4 0x2ebc06d8c1d17ad2ebe6538baf0a1a25646018c52983b00840a98c1c92b325647868abd16323802653cca713de3c3c78689f113d62bf45b78bcd1a4e2d1c48785d1138e260c5ae8b99142a3aac7538630921f349c5a38f0d175e1434487898318b22b7461687fb1bca300c5ce8b3517192b765b78bcd13d627c456e89bb159a2cfc59189ad04a218c470c8b991e623bca4c1c9830f4239944ae8d209a4f3c345b78bcd15fa27ac4f88d27155e3ca40b28eab1cb22e645a287a11cdd3ca657e89eb1a4e2abc7868b6f179a2d145d7850d121e30b46018b9d1e5235a45048d27163224ca504c8131412375c52c87fb1bca2c8c4848b8c9baf2e6c6eb4d2793d63c3469389bb17d22cfc4d64c5998b22e6c6eb4c1d92d63072755c1551d5524ce4ae8c2d121e05344994f0d994e2ebc7868c5518762774609895f121e31e44af8ab91aca225c58c8df693bb3c344ee89a7149e2ebc62a8c3b168e381c6534a4f975e3c344d38c55187627745a38c2d175e14346018b9d194e293c770890b171a067c7294e07975e14346018b9d1c0e35a44ac8b190a9a38046ff8ee11542038c5c68e631dca39324d3c9dd168e3c345d7850d134e26a45dd8b0518063c3c77589ed03ee314c74a8b8715ee053c6f5863117d2358414b841719913bae7868b051e1e) (ReplayFast.packedGroup 0 0x3c3461a8f0d194e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000002000040040061000000000040460000020040400000400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000002000040040061000000000040460000020040400000400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  exact peel_all [5,8,34,58,66,77,101,102,106,114,156,161,162,174,186,205,240] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b38,b50,b51,b53,b57,b78,b80,b81,b87,b93,b102,b120]) rfl
