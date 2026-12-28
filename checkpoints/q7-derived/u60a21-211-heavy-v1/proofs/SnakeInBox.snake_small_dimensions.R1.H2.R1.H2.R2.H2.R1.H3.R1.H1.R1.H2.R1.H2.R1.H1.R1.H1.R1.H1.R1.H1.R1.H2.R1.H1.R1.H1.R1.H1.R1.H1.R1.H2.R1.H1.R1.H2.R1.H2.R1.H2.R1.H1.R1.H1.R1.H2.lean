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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 101717107974297)) (leaf 99517413531813)) (.fork (leaf 88521357598865) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 72018481422339)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4325697) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 107212249784323)) (leaf 43432789811215)) (.fork (leaf 464852542219) (leaf 4571545))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 57432909)) (leaf 67626341195803)) (.fork (leaf 4342047) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 109411541508227)) (leaf 70926889607285)) (.fork (leaf 469013799703) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4563499) (leaf 138005287166179)) (leaf 4456943)) (.fork (leaf 655) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 140200686117047)) (leaf 629)) (.fork (leaf 45636067449) (leaf 4522489))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 56924943)) (leaf 812149115899509319876720771140)) (.fork (leaf 132507057627309) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4473337)) (leaf 52229017165851)) (.fork (leaf 1044890912811712427400822308902) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4366867)) (leaf 250)) (.fork (leaf 68727597867061) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 114912724066501)) (leaf 4407743)) (.fork (leaf 70926889607261) (leaf 4440565))) (.fork (.fork (.fork (leaf 4538779) (leaf 85218258296859)) (leaf 58384669)) (.fork (leaf 131407143526567) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4522453)) (leaf 4260193)) (.fork (leaf 457201197817) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 137997098901595)) (leaf 74225826193411)) (.fork (leaf 935920755438411884356153589818) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 123708011454617)) (leaf 114912858317001)) (.fork (leaf 31339638497305) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 136905372803241) (leaf 827006209390692394298373619726)) (.fork (leaf 615) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 708149458509379421723259224078)) (leaf 4505993)) (.fork (leaf 1129066605497276867736515969096) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 112707257475149)) (leaf 30238650343447)) (.fork (leaf 70927023825015) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 123709085556937)) (leaf 106114751766673)) (.fork (leaf 4243795) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4407695)) (leaf 14844816416771)) (.fork (leaf 35738356211759) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 45099130993)) (leaf 52822711)) (.fork (leaf 444985893593) (leaf 56711925))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 464584073995)) (leaf 871577492225609516479488393296)) (.fork (leaf 101716972740661) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4342041)) (leaf 66527500640329)) (.fork (leaf 4211071) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 40132468775) (leaf 841863304062557166928214392852)) (leaf 141304358985919)) (.fork (leaf 72019286728707) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 124807791796355)) (leaf 132505178546321)) (.fork (leaf 453979579121) (leaf 4522493))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 693292363247137775041065943048)) (leaf 452368769771)) (.fork (leaf 931005867408065628105368862776) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 469148033815)) (leaf 4522491)) (.fork (leaf 112707257344069) (leaf 466194883345))) (.fork (.fork (.fork (leaf 58384741) (leaf 473711993635)) (leaf 435857973953)) (.fork (leaf 68727329169461) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 970595771292620742025836265480)) (leaf 4538785)) (.fork (leaf 136905641205941) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4325659) (leaf 118207768879239)) (leaf 31339772813337)) (.fork (leaf 4358501) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4522395)) (leaf 136905372803301)) (.fork (leaf 136904298930329) (leaf 4440469))) (.fork (.fork (leaf 53017886822) (leaf 57731139264581)) (.fork (leaf 68726792233005) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 1030033819615609698665949691936)) (leaf 136905372803303)) (.fork (leaf 4325683) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4522401) (leaf 48934106112023)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1104300550529394713165380698174)) (leaf 114912455172233)) (.fork (leaf 48051224604) (leaf 54483429))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1129071441495734758279226654792)) (leaf 1129071441495734758279361364040)) (.fork (leaf 136905372803273) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66526963769429)) (leaf 134702322458677)) (.fork (leaf 812149115309177476872504115208) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 18144022454287)) (leaf 85218258313243)) (.fork (leaf 1030033819615609698666218127392) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 58219437)) (leaf 822024830477183337389646970892)) (.fork (leaf 136905775308983) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 55531042086981)) (leaf 106115691372703)) (.fork (leaf 792339658304644129070137081888) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 841863304062557166928214507588)) (leaf 46732801122309)) (.fork (leaf 4243837) (leaf 4210983))) (.fork (.fork (.fork (leaf 4506097) (leaf 4260135)) (leaf 95115071070253)) (.fork (leaf 18143888236565) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 767577834835439091427274276902)) (leaf 4276521)) (.fork (leaf 53332689936415) (leaf 39192829977))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 657)) (leaf 55433817)) (.fork (leaf 635) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 55630449)) (leaf 443509318355)) (.fork (leaf 4571529) (leaf 42414448713))) (.fork (.fork (.fork (leaf 57285435) (leaf 34637770743847)) (leaf 69827243728959)) (.fork (leaf 130) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4563499)) (leaf 4399639)) (.fork (leaf 57613155) (leaf 4243757))) (.fork (.fork (leaf 35738356211743) (leaf 38655893521)) (.fork (leaf 114912724033613) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 881482221023039860632889884708)) (leaf 138005018599603)) (.fork (leaf 792339658304644129070137147440) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4473303)) (leaf 95111044505643)) (.fork (leaf 631) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4440571)) (leaf 4325661)) (.fork (leaf 44) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 7129)) (leaf 4571535)) (.fork (leaf 65426780905495) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4489633)) (leaf 4309253)) (.fork (leaf 58203051) (leaf 4374825))) (.fork (.fork (.fork (leaf 55450203) (leaf 4374849)) (leaf 53331750412365)) (.fork (leaf 48856629288) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4571575)) (leaf 673482905652376172523805573128)) (.fork (leaf 53823291506) (leaf 4342033))) (.fork (.fork (leaf 4407791) (leaf 55827081)) (.fork (leaf 4210967) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 134702859460661)) (leaf 98)) (.fork (leaf 623) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4456841)) (leaf 123709890928845)) (.fork (leaf 70927023611969) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4292891)) (leaf 51944013910)) (.fork (leaf 141304358969569) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4227381)) (leaf 35737416605713)) (.fork (leaf 123709622493385) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 97318390276241)) (leaf 4587989)) (.fork (leaf 99509896388629) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 437468783299)) (leaf 4456945)) (.fork (leaf 593) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 55040553)) (leaf 653)) (.fork (leaf 120406926319643) (leaf 41743278143))) (.fork (.fork (leaf 31339772813353) (leaf 1247920940039705221737177612408)) (.fork (leaf 54303183) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 441898509007)) (leaf 141304358985975)) (.fork (leaf 67626206978075) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 138005018534011)) (leaf 861672762837928402911926845468)) (.fork (leaf 448207512287) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 87421577420827)) (leaf 639)) (.fork (leaf 141300197695649) (leaf 4227345))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 99517815234611)) (leaf 136903762026697)) (.fork (leaf 48934106505241) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 57072417)) (leaf 98416693764227)) (.fork (leaf 123709622509781) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 54696447) (leaf 53332555702301)) (leaf 53332287332425)) (.fork (leaf 53959077) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 445120127705)) (leaf 110512261111943)) (.fork (leaf 443643552467) (leaf 58384765))) (.fork (.fork (.fork (leaf 4391269) (leaf 4489665)) (leaf 56351433)) (.fork (leaf 4309265) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 26)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1252872095844639916863203786938) (leaf 4342113))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 69823216607263)) (leaf 841863303177095435342177665044)) (.fork (leaf 141303956250817) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 42334217674757)) (leaf 4260161)) (.fork (leaf 50601672770) (leaf 57826173))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 106115288703129)) (leaf 4268551)) (.fork (leaf 455456154355) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53286355050)) (leaf 69823350956063)) (.fork (leaf 647) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4571559)) (leaf 34637770743823)) (.fork (leaf 4424105) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 577)) (leaf 127005875314855)) (.fork (leaf 439213826761) (leaf 4260217))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 123705863905425)) (.fork (leaf 4571527) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 466060649233)) (leaf 29140078370853)) (.fork (leaf 56548065) (leaf 53002939))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 53332287234073)) (leaf 42336097181701)) (.fork (leaf 52212482138) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 141303956299993)) (leaf 136904298930377)) (.fork (leaf 1049843277800734667185862017064) (leaf 55990941))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 732911281978543932467369508872)) (leaf 792339655980340863884071403552)) (.fork (leaf 473846227747) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 443375084243)) (leaf 121509793849421)) (.fork (leaf 70926621024345) (leaf 47245819920))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4571583)) (leaf 69823350956087)) (.fork (leaf 1223161534422098876556561989742) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 457335431929)) (leaf 4473241)) (.fork (leaf 127007083520135) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4473257)) (leaf 136904835915977)) (.fork (leaf 4227373) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4588003)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4571573) (leaf 4235779))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 643)) (leaf 599)) (.fork (leaf 53332287348809) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 62126769446957)) (leaf 4358525)) (.fork (leaf 4374789) (leaf 4243813))) (.fork (.fork (.fork (leaf 4571561) (leaf 4243805)) (leaf 121510062301261)) (.fork (leaf 57449295) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4489713)) (leaf 4440573)) (.fork (leaf 57662313) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 56367819) (leaf 633)) (leaf 970605442699177659059233914888)) (.fork (leaf 4473315) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 46734412161093)) (leaf 4210959)) (.fork (leaf 4374813) (leaf 24740957921293))) (.fork (.fork (leaf 55614063) (leaf 55024167)) (.fork (leaf 139100905971885) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 39058595863)) (leaf 668530540958600925356459376646)) (.fork (leaf 107211712913411) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4424189) (leaf 5021876)) (leaf 4571547)) (.fork (leaf 4588027) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 447939044063)) (leaf 4530727)) (.fork (leaf 4292907) (leaf 478410187567))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 56515293)) (leaf 87421577486363)) (.fork (leaf 871577492225609516479488393248) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 136904835670185)) (leaf 139103322218701)) (.fork (leaf 673482905652448238364382035976) (leaf 4440451))) (.fork (.fork (.fork (leaf 58384681) (leaf 140203907735783)) (leaf 56138415)) (.fork (leaf 99517816021045) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 140204578889967)) (leaf 123709622509769)) (.fork (leaf 4235779) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4538769) (leaf 4456849)) (leaf 4506063)) (.fork (leaf 54532587) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4358523)) (leaf 54876693)) (.fork (leaf 51407077454) (leaf 475322802985))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4268551)) (leaf 4555235)) (.fork (leaf 138004481728715) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53328528744465)) (leaf 58384685)) (.fork (leaf 53330676293663) (leaf 4587993))) (.fork (.fork (.fork (leaf 4424185) (leaf 53975463)) (leaf 41877512257)) (.fork (leaf 437603017411) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 66524279136309)) (leaf 53331750412361)) (.fork (leaf 55528894341157) (leaf 53401953))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 70927023824991)) (leaf 455590388467)) (.fork (leaf 140204713140347) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4407755)) (leaf 140204578889919)) (.fork (leaf 4522497) (leaf 4260119))) (.fork (.fork (leaf 4424097) (leaf 52228882915351)) (.fork (leaf 66526426767385) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 133605898084451)) (leaf 68725718556749)) (.fork (leaf 54663675) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 812149115899509319876720754696)) (leaf 4456953)) (.fork (leaf 437334549187) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4292989)) (leaf 120407194820635)) (.fork (leaf 140204578660475) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571523) (leaf 1262776220732490710621275799678)) (leaf 732911280207620468745741565960)) (.fork (leaf 4424149) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4489645)) (leaf 70926620958785)) (.fork (leaf 4276505) (leaf 4506023))) (.fork (.fork (.fork (leaf 42145980485) (leaf 737863646672391243276268879882)) (leaf 4456865)) (.fork (leaf 123709085196433) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 85221748859011)) (leaf 4358463)) (.fork (leaf 1005271995260933923337441165334) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 85221614641283)) (.fork (leaf 24740152582149) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 4374837)) (leaf 140204578857083)) (.fork (leaf 53205321) (leaf 55777923))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4440525)) (leaf 18144022437905)) (.fork (leaf 132506789388457) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 461630923525)) (leaf 87421443301511)) (.fork (leaf 4407767) (leaf 451160662759))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 109410601984131)) (leaf 4260225)) (.fork (leaf 51129237069845) (leaf 4456895))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4374835)) (leaf 693292364427837485998026178568)) (.fork (leaf 34636696870935) (leaf 4276553))) (.fork (.fork (.fork (leaf 54352341) (leaf 66528305913909)) (leaf 470758843163)) (.fork (leaf 138003407855771) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 1049843277800703140339202981928)) (leaf 53942691)) (.fork (leaf 29138736029701) (leaf 84122371432583))) (.fork (.fork (leaf 53565813) (leaf 4571563)) (.fork (leaf 53331750395977) (leaf 84122774184073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 43891023967)) (leaf 58186665)) (.fork (leaf 57465681) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4342101)) (leaf 103915996995637)) (.fork (leaf 129207986053219) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4243741)) (leaf 1084509830362490931464203714614)) (.fork (leaf 99515801968661) (leaf 56498907))) (.fork (.fork (.fork (leaf 476933612333) (leaf 141303419248833)) (leaf 4358451)) (.fork (leaf 37934560485379) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 35736342749209)) (leaf 124808194449539)) (.fork (leaf 141304224751841) (leaf 53746059))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 57629541)) (leaf 4227333)) (.fork (leaf 112711552868493) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 985462537371051437238592258062)) (leaf 4210999)) (.fork (leaf 113809185431687) (leaf 4456873))) (.fork (.fork (.fork (leaf 4571585) (leaf 47832447000599)) (leaf 123709622067353)) (.fork (leaf 56531679) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(monoC true 26 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 1049828770395719859609753681960)) (leaf 4587977)) (.fork (leaf 58384665) (leaf 460288582399))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 46173003905)) (leaf 1054795642494563965795006758954)) (.fork (leaf 1228113899115946189564484649072) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 454113813233)) (leaf 46843117578)) (.fork (leaf 117111747322053) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 48453926946) (leaf 136904835899561)) (leaf 4309293)) (.fork (leaf 100615985488007) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 127007486189767)) (leaf 45501833335)) (.fork (leaf 4522423) (leaf 4440517))) (.fork (.fork (.fork (leaf 435992208065) (leaf 836910939368709853920291733522)) (leaf 4440493)) (.fork (leaf 4497955) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4571571)) (leaf 931005867666333555936184696888)) (.fork (leaf 128106594902153) (leaf 132506252353743))) (.fork (.fork (leaf 136901614280873) (leaf 136905641074869)) (.fork (leaf 767577834835439090877182820374) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 51132727140421)) (leaf 53778831)) (.fork (leaf 130307497500845) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 88521357615247)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424133) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4325753)) (leaf 53332555767885)) (.fork (leaf 1247920940039705221736103870584) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4407775) (leaf 54499815)) (leaf 125909315919971)) (.fork (leaf 141302345244833) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 35738356146207)) (leaf 35736342749201)) (.fork (leaf 4489679) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4325757) (leaf 29139004465157)) (leaf 671)) (.fork (leaf 4210975) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 136904835915945)) (leaf 138004616012003)) (.fork (leaf 693292364427837485998026178580) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4555257)) (leaf 4325657)) (.fork (leaf 138004481663099) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 50064736314)) (leaf 48934106603603)) (.fork (leaf 42334217707533) (leaf 34637770711055))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4260167)) (leaf 103915996749877)) (.fork (leaf 58399683) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 141304224686305)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57105189) (leaf 4456897))) (.fork (.fork (.fork (leaf 122) (leaf 103916265447477)) (leaf 35736342700049)) (.fork (leaf 1228113899115955198964373258352) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 438945358537)) (leaf 58006419)) (.fork (leaf 106113677861009) (leaf 4243789))) (.fork (.fork (.fork (leaf 4456857) (leaf 135802505322663)) (leaf 123710025162911)) (.fork (leaf 55530505150469) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 56875785)) (leaf 55958169)) (.fork (leaf 4432411) (leaf 55417431))) (.fork (.fork (leaf 135805190037703) (leaf 48185458718)) (.fork (leaf 812149115899509316028228730888) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 57809787)) (leaf 457066963705)) (.fork (leaf 123709622493337) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4506029) (leaf 4440501)) (leaf 52231030431771)) (.fork (leaf 4309329) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 46574649350)) (leaf 439079592649)) (.fork (leaf 127008828317795) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4571543) (leaf 132507057823917)) (leaf 139104127393965)) (.fork (leaf 101716973658265) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1163730740281207899548793618518)) (leaf 53332690001951)) (.fork (leaf 461496689413) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4358521) (leaf 4506057)) (leaf 132506789159081)) (.fork (leaf 473577759523) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53332287348821)) (leaf 469282267927)) (.fork (leaf 58022805) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 4506083) (leaf 4407779)) (leaf 54335955)) (.fork (leaf 4424161) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 139105067032699)) (leaf 129208120270947)) (.fork (leaf 4276503) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 58039191)) (leaf 4596271)) (.fork (leaf 4260169) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 92919001325703)) (leaf 114912724066449)) (.fork (leaf 53008689) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 450892194535) (leaf 33538661785629)) (leaf 24740957888517)) (.fork (leaf 35737953558581) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 1084509830141125496230477217846)) (leaf 1143928535060736335292688089166)) (.fork (leaf 53795217) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 1158785629363652716749034913876)) (leaf 135805190037671)) (.fork (leaf 4555177) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 34636696870927)) (leaf 66526426882133)) (.fork (leaf 132503030833297) (leaf 4227453))) (.fork (.fork (leaf 44535523156041) (leaf 1168690358751333830316596461656)) (.fork (leaf 122606352326811) (leaf 985452865374135659451705769998))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 55531042054213)) (leaf 57645927)) (.fork (leaf 4489697) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 68726792429613)) (leaf 4391251)) (.fork (leaf 110511187435657) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4358445)) (leaf 136904835801289)) (.fork (leaf 4276565) (leaf 44025258081))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 53332287348761)) (leaf 54680061)) (.fork (leaf 61026049810471) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 57990033)) (leaf 66526426865737)) (.fork (leaf 4391295) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 54843921)) (leaf 140204444672231)) (.fork (leaf 46734143692805) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 649)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4473319) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 57056031) (leaf 43488321625)) (.fork (leaf 55401045) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 40266702889)) (leaf 4489643)) (.fork (leaf 92918464454791) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 4243787) (leaf 53762445)) (leaf 91819355463811)) (.fork (leaf 85214097530891) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 53332287299657)) (leaf 131407277777123)) (.fork (leaf 35737416622125) (leaf 4424081))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 138003542139035)) (leaf 119311441764553)) (.fork (leaf 80823433846787) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 67626072694811)) (leaf 69827243532351)) (.fork (leaf 4530727) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 985462537371051437788683649038) (leaf 112713163448397)) (leaf 106113677910169)) (.fork (leaf 4276533) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 1247920940039705221737177874552)) (leaf 111610833232003)) (.fork (leaf 464449839883) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 140202833862871) (leaf 172)) (.fork (leaf 4407759) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1238016210762704572061983604852)) (leaf 54494462076)) (.fork (leaf 1267728283084220674326203465856) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 97318389293101)) (leaf 99513654485013)) (.fork (leaf 4358441) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 14844950634499)) (leaf 35737953542169)) (.fork (leaf 64328477483107) (leaf 133))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 51129505521691)) (leaf 4227357)) (.fork (leaf 4432411) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4243717)) (leaf 55253571)) (.fork (leaf 4210971) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4260137) (leaf 4588033)) (leaf 70926889394241)) (.fork (leaf 4211023) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53331750395921)) (leaf 53330676293649)) (.fork (leaf 1143928535577249675705230868558) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 49796268086) (leaf 49259331630)) (leaf 673482905652448238364382052360)) (.fork (leaf 1104319288879598739917588643902) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4407723)) (leaf 464718308107)) (.fork (leaf 4292909) (leaf 681))) (.fork (.fork (.fork (leaf 53598585) (leaf 443777786579)) (leaf 139105067163771)) (.fork (leaf 76425118900227) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 625)) (leaf 448073278175)) (.fork (leaf 1079557465668652625655670014100) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 871577492225609516479219892256)) (leaf 4325655)) (.fork (leaf 4391263) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 127008828350631)) (leaf 87420906365063)) (.fork (leaf 1183538385630951721292142985310) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 58384705)) (leaf 4473301)) (.fork (leaf 58384761) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 141303956119769)) (leaf 58383297)) (.fork (leaf 4588017) (leaf 58384657))) (.fork (.fork (leaf 44964896879) (leaf 68725718491165)) (.fork (leaf 35736342732817) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 47830836387863)) (leaf 4506061)) (.fork (leaf 4374801) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 141304358904033)) (leaf 55056939)) (.fork (leaf 95117218521101) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 103915728511021)) (leaf 955748349207967563039883952259)) (.fork (leaf 58384725) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 53926305) (leaf 931005867666333557036501762104)) (leaf 4522465)) (.fork (leaf 1059748007188411278803332268172) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140204444672215)) (leaf 57088803)) (.fork (leaf 44535388905489) (leaf 4358465))) (.fork (.fork (.fork (leaf 51809779796) (leaf 47380054034)) (leaf 727958917284696619459446849542)) (.fork (leaf 56908557) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 44535522664463)) (leaf 461765157637)) (.fork (leaf 66527500738601) (leaf 463107498759))) (.fork (.fork (leaf 112706183635021) (leaf 4522391)) (.fork (leaf 940910596906454227163330347068) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 85222151577731)) (leaf 58384717)) (.fork (leaf 866625127531762202371785605150) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4292893) (leaf 66524279119897)) (leaf 4358453)) (.fork (leaf 140204578824383) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 136903762043093)) (leaf 121510330736837)) (.fork (leaf 66526426865689) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 585)) (leaf 57269049)) (.fork (leaf 4243763) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 123705863954585)) (leaf 61026049810447)) (.fork (leaf 575) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 110512261243017)) (leaf 53582199)) (.fork (leaf 101716973494325) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 133606435217507)) (leaf 101717107974313)) (.fork (leaf 4456905) (leaf 69825364353055))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4309291)) (.fork (leaf 5014110) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 762606125262424593148619816980)) (leaf 645)) (.fork (leaf 703197093815532109814848192524) (leaf 5021748))) (.fork (.fork (.fork (leaf 4538837) (leaf 35736342732825)) (leaf 56892171)) (.fork (leaf 1158785629363652716749034520660) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4227369)) (leaf 123705863954577)) (.fork (leaf 137997233119323) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4260113)) (leaf 463241732871)) (.fork (leaf 665) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 56154801)) (leaf 965653078595662189055595044870)) (.fork (leaf 70927023349823) (leaf 4473289))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 120406926254107)) (leaf 136901614280857)) (.fork (leaf 583) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 70927023808609)) (leaf 4342043)) (.fork (leaf 4489725) (leaf 4276531))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 140204577906811)) (leaf 476799378221)) (.fork (leaf 1044890913106887354177939357734) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 688339999733990172990103502854)) (leaf 4210987)) (.fork (leaf 47834058006599) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4555261)) (leaf 4571537)) (.fork (leaf 132505178595533) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 130306155323469)) (leaf 130304007577645)) (.fork (leaf 112713566101581) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1030033818471898054197563752480)) (leaf 110510650499207)) (.fork (leaf 121509793341517) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 140202833862863)) (leaf 136905775440087)) (.fork (leaf 4587981) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 135805726941411)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4243835) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 112706183602251)) (leaf 85214231765019)) (.fork (leaf 99509359501333) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4440533) (leaf 4489627)) (.fork (leaf 35737416605737) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 451026428647)) (leaf 99509627953173)) (.fork (leaf 732911281978543932467369525284) (leaf 4456919))) (.fork (.fork (.fork (leaf 42817151055) (leaf 106115557138605)) (leaf 1049843277800734667185996464168)) (.fork (leaf 121509793800269) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4342039)) (leaf 45631544647683)) (.fork (leaf 95115071037453) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4440523) (leaf 70926889590881)) (leaf 4301323)) (.fork (leaf 807196751205662006868798095366) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1257824460501553204927940493436)) (leaf 56171187)) (.fork (leaf 132506789404841) (leaf 58384695))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 132506252353737)) (leaf 473980461859)) (.fork (leaf 55073325) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 30239724216359)) (leaf 445254361817)) (.fork (leaf 641) (leaf 4456929))) (.fork (.fork (leaf 70926889525313) (leaf 440690401997)) (.fork (leaf 4522421) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 139103322218709)) (leaf 95111849811981)) (.fork (leaf 53330676293661) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4227393) (leaf 69827109511223)) (leaf 112707257376845)) (.fork (leaf 136901614297269) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 673482905652448238364382052364)) (leaf 454248047345)) (.fork (leaf 56187573) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4292987) (leaf 112705378295877)) (leaf 4243739)) (.fork (leaf 1129071441495703231432567619656) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 119311307448473)) (leaf 127008023060679)) (.fork (leaf 4440475) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4587983) (leaf 1228113899115955198962762645616)) (leaf 106114751766697)) (.fork (leaf 91818818592899) (leaf 119307817394313)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 58384737)) (leaf 53332689952847)) (.fork (leaf 4522431) (leaf 53188935))) (.fork (.fork (leaf 4424177) (leaf 4325717)) (.fork (leaf 135805189939383) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f2e3648b5c97930ec45ae4bc780962d725e2c97d16b92f0e3388b5c97830c845ae4bbf96ba00d414c4a4b94962d725decb5d0d3a0a625ddc93716b92ee63208b5c976f0b845ae4bb58f4a2d725d9c48716b92ec60908b5c975f21b45ae4bad8ae22d725d5c1f916b92ea61d58b5c974f2d6c3558b5c974b2d6c1a88b5c9747203c5ae4ba196ba141c5ad4b9f96ba09e45ad4b9d96ba1cec5ad4b9b96b6107c5ae4b9996ba0bbc5ad4b9796ba26145ad4b9596ba09b414c4b9396ba1cbc14c4a25944a2d725c8cb5d05062d6a5c7c42916b92e360628b5c9717254c5ae4b898ca62d725c3c2fd16b92e163dd8b5c97071a1c0ee4b818c7a13cc2a687110496213c0ab87ff10fe102c03a4b7f8f3a0a925bdc36309a92d3e5a7855f05b12df657a88650ca2143c5ba8af70afa106c5be8b4f15ee2bc45b68315084e0b641ab855f08ae09d40968b7a96fb0b2c1ca82d896f7132c0f84b75908a2bc45ba4b7984ca1ca456d8adf10952dde4228b75916207c25b6cb4b133229a4533825903061a345a94b7396ca281c5028a0316e628145018b6d05112dce4ab8aaf051217cc34f80b096e324ec5b7c57712f12db65b2834501621cb434f85770be625e4558823d16d12dae2db857d083600ec1ca827505b204b457784cb03e12da64eb89d91116128c03f845096b32d2c4cc825903061a345ab4a0196ca280427e80b116b227f41444b598c8613f449d8577016220145ac4a0196ca13f40588a0105112d9e3218b6583fa2d8e4ed89d916c60aac37f87d7063a08f44ab807f150e128a5b1c45113ae222c5408a830946255c30a831d0dfd2d86165839508352d7e2f989fd05112d662f98b59156225e4251823d00fd2d6e4868b5a96bb183c5adc71307ed2d665ac89fd05112d662f98aaf051227fc4ab4b5796522cbc5aac40714ca1c8a5a9c407164e1c8a5a8c2d915e621925a7c92b169b23245a5c99906652d263488520968f0cdc2904b4589da14825a1c1850a412d064668520967f17442904b3d8e3e148259dc4050a412ce61128520966f14841e981b2966b148448281b29667148414e81b2966314843ae81b2965f148421e81b2965b148441581b29657148429381b2965314840dc81b2964f14841b681b2964b148420c87569647148405a8756964314844a08756963f14843238756963b162c2fd4b1b842617ea58cc3c10bf52c5e02d85fa962b262c2fd4b138eae19fc2904b118eae0cb42904b0f8eae1f8c2904b0d8eae134c2904b0b90ce1d5a584c56b0ead2c1e0f98756960b0e843ab4b03808a1d5a580c96f0ead2bfe332875695fb1f443ab4afb89761d5a57cc6b90ead2bde3ab881d08712bd63ab81a708712bce3ab88f708712bc63ab828b08712bbe3ab874d08712bb63ab842b08712bae3ab830308712ba63ab87c108712b9e29081d301a12b96290837d01a12b8e290801d01a12b8629089bb01a12b7e3ab876306d12b763ab844306d12b6e3ab80df06d12b663ab883106d12b5e48f85fa95ab0bac2fd4ad38f5e17ea568c4910bf52b3e09785fa959b21e42fd4acb8afe17ea564c3970bf52b1e2fd84af05312b162fd814f05312b0e2fd889705312b061f580d0957f02140684abd9226034255dc61901a12ae621280d0956f03444a78824956b034417c88249567034424e8824956303444428824955f03442c68824955b03443b38368955703442228368955303440708368954f034441b8368954b0d0c2fd4aa386d213ec0684aa186d206540684a9f86d223740684a9d86d217740684a9b81d60da254cc84106d12a5e29d8368952b07541b44a9386fe0da2548c01f06d12a3e4de8368951b1abc1b44a8b86d222040004a8986d208340004a8786d20eec0004a8586d2015c0004a8386d219ec0004a8186d20c9c0004a7f88f606ca53ec569036529ee01f81b294f325b40d94a77862206ca53ac2a1036529ce3b081b294e311040d94a6f8366273c2904a6d83661afc2904a6b86c206ca534c1b3051e1482533c1b312c21482532c1b30f921482531c3f105312986048829894bf246c14c4a5d8efa0a6252dc5f108712966143843894af1d2421c4a558872164c3ab4a53836604c44124a51836621ec4124a4f836616044124a4d836608144124a4b93560a62524c8b50531291e2dc8298948b1c2414c4a4387de0a62520c61d053128fe15d8298947b1dec14c4a3b853201c42fd4a398532241c2fd4a378c020a6251ac299053e17ea519c299087e17ea518c29901ae17ea517c2990a5217ea516c299037617ea515c299001217ea514c2990a3217ea513c299019617ea512c4150531288e2858824944323ac4124a1f8bda209250ec27d1049286e39f8824943310844124a17817a209250ac9491049284e1de88249423261c4124a0f86522092506c8250e1e0342505c825011e0342504c6211049281e41280f701a12816412854901a1280e41289a101a12806412833b01a127fe41287fb01a127f641284ef01a127ee412849f000127e6412813d000127de4128887000127d64128591000127ce14c83170bf527c60ad829893df229414c49ed8b560a624f5c233053127a637a829893cf0f7414c49e5800201e441249e38002182c41249e1870600024efc02300012776000856106d1276e00083d106d12766000806f06d1275e000890106d1) (q (ReplayFast.packedGroup 6 0x357660f83ce9ab7228c3b24d5984b218b26abc1890fe623f26aac45716a22bb40f84d5395b22b6c1084d518312353e17989cb15f135360be892699af0d8c4104b7f862a2d6410a8175057e00b42ec886916fe1c9c5be8cd696c32c9c5978b31080e2d8416c4d4b878a1c0c1804ca5994a20826a4ccef0fc9351e21684a69a8b328c0064d4388d2313c2f94d41805218144c44caf995e299462a4d3f8b3e0a6a68dc1891a3532fe59b8865166a15f465f841a99bf10b466f83589a7b0e1c0554cbf966632fc532872305b2314469dc39504b20b2a69cc87f199934de5e489d0994f329c49e4d3588e6100c2e787f516a934ce36682409a631c4407c4d2f859a002c5354d17908a143a657cb5708360ed42be8943195e219468b82d89a5b30dc4e84d2b8a12070a694c4bf0ec9349e5ba850e99b7336c1524d2598921c62691c5c50f0208b2674cce910c9348641987690a2d347e0518407169618b268ec39300c5346e16a80589a33159c1b180b29a2f26c45988c5d88e61c8c631c7f508052d5e273825905961a941ca847305b2100c2e787f516ad32d62988cb4996706ac6594cb1911a32c25a7cb4f00412d9e1288b6696b32d641404b5196a2132a5a9c4e716a5340e681885a998b250c4d882d8991707d42d48c8b198a1bcc2bb856d054a31f462e8c629a2b000c24686c09a270a94688c56d0de5343e58f8b23061d321e6048b1d1826217c64382cf1a1b0d8c2b34d0b8fca3426246800299a31a5424a8cd094f3310434c8a7903c9336e1e18cda9a0f1ffc2054d0589ae1e02681c7230fea1c72680c0bf02820daa65dcc351975322e6458b6699ff0d8c3274cfd88e62d4e20185cf0fea2d4a67dc981048207c267ccc2f0da933b61b1891898ab315416c8b29195e15f4676840699ef0b1434f4cf582ae01d426b826108be1a5265fcb35197e0b62679c4d708bd33c63c986de991b1a546684c9596ce32545b18c8d0e9533be13d894a99db173c20d84730d4933ae366870499d3106c2be4c89991223e2673cc0910bd32366408c8d06b132065eb8c8099cb0e1c15e4ce3858a0514670c0650b95337e0a28cdd80ca23125aecc2316b92d6e4a8898c96bb0f8c37d8b5d02662d6a5acc9c1169f0acc0b48b5196a209d401d8b4f16b20b2a666c0a70ffe33344274cdb8b8a046422f8cd98d2a1c9a661ccc30b95335e34a83c319ab171422f4cd3994a193a5bbcb77102a010a668c26100e92d361ca8b4d0145333e47487aa999b171445e845f02ae1a546648261054601d2665c5090d0133264b58bf10cc1331e3a787c2998b24ec27e8469118a330e0328833028a1da428b842c998310b40a28064997f2cb459b840716c321945a58b610af9322e6458250997b302456b820699772ab456f8ae5164606f265cc8f9196f1c54064859b13252d46101812d16a2106a65ac5f51967256c10e8cb18d120fe45b34caf95e62192656c15700ea22f42058cab909e1ffa654c5090369329e3c982f6994b0d8c43a4ca3891a04a263fcaa518fd32865eb81ae993f20cc0e38769103d32764eb888b08a2280423487151326166c06488f901c620ca64dca6d07ad326628f8a8d052928560bb8a150499325e62e8956992b24ec27e846919271c54419899301c6166c47c80c899232a042514c8f8aee1cb41444c8d84a2322e4c9859b019223e4644c0e31065319663289d4990f30dc151887f17a6054263dc36b18f606a2642cc7510e9320e055838706c93206601882298ff196c0d44c7d950a2a245b44c7b91d2073263ccaa5163a113418487a898ef2e2c51589f11496168403680fb041e1dcc5c14c7586c62752639c793127931c6094848d0b2d31be1c383fa98db14242974c6b8cb61ea2634c2f718cf1e4c0f74c6586c60052631ca8b13b6255a5b8c9fd13fe17cc4ab869f16e1318649d857698bf2d9427e8469034531764bc823c96cf068c42a819716cd2d464328af316562cc45a88c510e46299462d4b5184b20b2c1ca8b5098b7101c16c8b4b18b30b2c1ca4c5798a21c8a62ac25905960e5420d83b50afa250c43289b11656314e23985cf080d31464cc868c96972d2c0c14b4d969a027a627c80516cd2d960588b6496c721cc5b14c4d8136248a625c627058131263c28462988f03fc4284c458aa6079a621c38f006531064d4869a987f0d044014c3d89f2064261dc8db0bb530e61328728986f103c0574c35926a18fa619c2df0f4530c6242811e985f0ea40244c2d92ea19a2615c3190fa530a6260815c984f229c2d64c2584721be2611c3e100f93086074883a983f14d40e84c1d86f2006260dc9b70d5130661a7880c982f23942f44c1584ee1ce2609c19916b530462f18b5a981f09c45ad4c0d8e662d6a605c6870ddd30265ad83f50bf52b5e56b8b5a980f153c5ad4c0583c62d6a601c38b16b530060178b5a97ff26945ad4bfd8d2e2d6a5fdc33f16b52fe64008b5a97ef13dc5ad4bf5831a2d6a5f9c2a716b52fc65ad876b16b92fbe5ad844916b92fb65ad80e516b92fae5ad883916b92fa65ad853316b92f9e5ad81cf16b92f965ad837716b92f8e5ad801716b92f865ad89b316b92f7e5ad86a716b92f765ad834d16b92f6e5ad850316b92f665ad871b0bf52f5e5ad84010bf52f56343807697a7181c5ad4bd18d0e21c25e7c6870ae92f36343849706d1) (ReplayFast.packedGroup 6 0x16944238b829d8716944da4ec18b4a1d6a75fc5a505213af62d286729d77169409d4eb98e9609ac1724eb78e96104c2454eb58e9624ec5b14d8b92ae19541d681629923255c32a8d8b19213ace3c9889916713ac63c9801315f13abe3c9890b17e53ab63c9856315913aae3c9827f15713aa63c9864d17993a9e3c9819e9d4b1e4c3314ea384b63762750c7cf19353a7e44e8c9a9d3b054c64d4e9b8dd6326a74cc6c519353a5e06d8a6a9d2b06fc5354e9393722e8a748c227146d3a3e1ea8a369d1b12b451b4e8b87023782744c1371b8d3a1e24c8dc69d0b1ed46e34e838b0e371a740c5a11b8d39fe45c8a089cfb05c45044e7b899e282273cc775170539de2a18b829ceb01b45c14e73861a2ce2738c4b1167139be05281169cdb20d457c4e6b87be2fca734c85d1591399e0d08ab89ccb17bc55c4e6391e22ae2730c80b1285397e4c087049cbb076c4794e5b8ffe029a72cc44706bd395e2098126986f1d3c1824b6793262d9a5a9cd8916a536f66108dbc9b2b31046ca4d41985a35026b1cc1b1ac5285660b8a149a3b310468e4d37986e34da72acc370009394e623897e9ca3311c3654e4f988e19d2726cc470765392e62682069c9331040314c3198620b1a723cc3108d5391661887889c87306c4984e41983a1a8a71fcc3300d138f661d816a9847308c08e4e3b982e1f9a71ccc1d0a0138de60e80389c6b308c4354e33984607da718cc230add38be60d87969c5b312c2714e2b986e12ca714cc4b0ea9389e61b87cc9c4b30dc1874e2398360252710cc3901e9387e61683be9c3b30b44c44e1b985a084270ccc2d00b1385e616858893bb27742274e159896265a709cc2302bd384662585f89c1f312c0664e0d983a26ba705cc1d1011382660e83489c0f30ec2f54e059882269a701cc1b0221380660d82d29bff31040f24dfd988215426fdcc41071937e662583309bef312c3454df5985a0fca6f9cc2d123937c661682489bdf2e9c4034ded98821a626f5cc41006137a660b824c9bcf30b42e04de594aa20626f1cc17117d378650588109bbf305c26c4ddd982e171a6edcc1702ed376653787949baf30c42f04dd598621cc26e9cc2d0da53746623804c9b9f305c0d44dcd94de26726dbcbbd1b6d372e54f8c150fd537265718c3f0e5532566138c949b8f292c1074b6d986e2db26b8cc211ae1354e6168d52997b313465e4c8198423202687cc371a1d332661b8cc89acb312c6b24bd5954e2f525c1cb931705326e5df8c9a9afb306c6be4dc5986e20a45d085249acf2b346b34dc3985a0ff40d2891c9b8330dc5268a5106b62e3c2924dbf988e0c8a6deca25176e26526ddc157117a213a6dcc48d0b9936de6138061049e16525b5cbd316d535be6cb85771ade0b140d14ce398461e825b8cc230905367665c86f3106607d42b685a91b3a1da411e851716e210b467181a29b6b214c51f8d609b6712e442786d70e2136c607680f3022136be5e683870f6536b635d89cd070e1e4c413856315922a8451385229b5730c40814d7b9542148a648c615055627646488d7a9a9b1d3c3e183cd1a99368e01682bf169705d46aac21516b32d6406183571aaa0b2c5a584571b4616da65accb5106536a61ab8426997320cc65c8c5e9b4f1a0c6d2c09716ff15346b5c4f30c7a344668883db1ad52dd60ac8da19b422dd46c88b7e9b47364418a4da1997e2dd2688c0470de60e946884c9d993a1bcc2b68a8b054932760d18a83193934465b782a49b3b31f41524d9f9b3e34446ce4d9f95120a926cec1a3150232726cdca3d1842289446f8bab0b39366662582929b2f31f411e8a8b12f2276c4ab4a01950a35ec5008469034531ae56e8ad918d536563b888c700612dae61b8adf15b204d460887cc9aab115c6aa8b6b10c9364e304835e9b2329a45338c5496bf308c4544c4f989a1c325b2cb650511362652a8b93173a362264acbbd020228fc10c4c8b950a0a942b686f31836068c6458c9511560d626b4cd69034611a462785f313fa0a2262fc1a3156611a462f8c4f16bd32ce0718cb29b1f2a9458c8ad50cb606a41918ccf039936365708ae70f51362e4bc85b09b1320645cd81c5170613a415a4d87925a1ba451b4d858b3e12a26c1c4a90b3e1efa6c0c7b9131935fe388884e9ae3289410f4b4d969a0b62655c0a70e2232aa5b9c6510786171422f86950e4e2ccc4ee82a50232068c2d48c9d0de615b405387ff109e1c444c68951062a2dcc6b888329afb11f45cd86369acf30846b34c6b963231aa5bac5b708ae0d5c061821502ea0afc01685d910d21e7439382a50d2a2dd422f850f0b8a19441e14d7b88a2275c4454c5598aa35e65b08c569aef1c0c1e24d758ada08c26b9c9930e292d4e52a8c21172626540a3892d108e1ad45c18ba110312db62398a4d14a2299c5348b6d16a618b414b80a3178a06da6b8c769058a145c660ccc10b952a3e6168989151e16226b7c3450e5a0a225aacadd15b22c7430987a898b32db462c82d898a307d42d44b6f950a32740d14b71956a2acc1a28b710512276c3968b6f12ad2d2e5998b2d04b22d2c6288b549adb305c08d87710fcd32e60718cb89ad732d44194d6996ca13f423481a29acf1f546404d65886a2f9c47d4d61984e2ef46b04d638f2e180c0884d6190862ecc2ca4d5f98360442678ccf103dd))) (q (q (ReplayFast.packedGroup 6 0x3232801c9e7137e2852800ccf716c932b629c88910546386c6648799197533d67a38b649aab35540e486b719e9344668880110a2a32b25c0cb811a213ffe7a48b629ffb2ec47b24ffb998a33aa7fccc3b1c453f5e5e48fd69fef1ec41058dbb1a0d3fd63068dfa9fe72ecc7014ff197623d927f7cf9b0106361a7f6cf49191d3fae28e8d989fd33d0c6474fe19e923f827f3cc0519313f966a18f4713fa2d927f0cb631fc23ad27f1ce57135a3d0c4fe8d749fc327f467b4da79b02369c6bf8e5b1b39326e2f38c9a9fbf2f2c7c64fdd93de3f6e5c78e749a6b139c69a4fd996a23ce27ebce551a6e10cc61a4fd5991232da7e9ce5b1f913f464b384e71e22314c6ac802717823a82730ccd91b2e3eec4d68a031e89397e7d98a6914ce397c6758d3116562cc46814fb39f6629a45338e61198a2ca45978d029f9f3d245018b629f9b29345278dff0d8e37f27e5ca031e8e2d927e4c1f51a2616a47e3ccc31add3f166cb8eb09f7b3ef462d4fc394062d947dd8a051e86323c6cb8cd919ee16a46614fc194d2299c7dfcd591a3e3ef65938c56950f34a46908cc114063ed2648cc91150e19543368162950f2a0c5438b689f77364c6a64fb999863d22575caeb163636b27dbcbfd1e9d35be5018d6e9f6b3d246474fb394d2299c2738cfc9f6316cc60b8a471ac2352c3f34faf977a309c1c885949a3713146168d1a9bcb2e54381800f1bc93eb651387030bee25727d5cb970b3e1b3c33b4ce794da05044978ce69f532c4c24687591af53e9e5cb80c710fa19da7d2cb9512420dc46f24fa3972e24842c186769f432c9429588e3016d3e7e5898387104e35ea7cecb970c6a014c33b4f9b944e18d4217895c9f332e542d286b51bc93e5e5cb85a5076e19da7caca6d0f2611d46734def963e1e4c3508dee9f272c943c98735016d3e46589879301a635ea7c7cb95038a37927c6cb95036237927c5cb97041219da7c4ca27051a25727c3ca6d021a339a7c2ca6d059e339a7c1ca6d0142339a7c0ca6d0c62339a7bfcb13087635ea63dcacd184230145528bd7182e19ac255884d18f60a526abcbd7184213146ab4c8794da184c6434f7d9552306416e4f7b9552306431d4d25964234927bcca2518421b827bbca25184226524f1c9e3182a103267cca5319f13dd65268c3d0a093dce615839e9ee3309404e49f7983227dc4174f6f983227dc06e4f6d977a309c36e4f6b977a309c0304f69977a309c1e44f67944a30844ca4f65944a30842ce4f63977a309c10c4f61977a309c2ca4f5f983e08827aecc1f0aad3d6e6138ad70a253d6661283c69eaf309436d4f55988a2c3c1aa4f53987e2b8c1334f51982a2a7c4614f4f97ae30844114ca1984232827a6cbd7184223f264ccc2117ae32625b3cc2117ae0a5266ecc2117ae147a63fcad5182e31fa617cadd185e2b9c3a04c35986a27ec4b14bd597221e4c3788bd4981730a456c8c0a96eb20cc0e38b750c121af2659c8331966071a6c9c83316ea364a61bc9c706b230dc66e4d47938e0d646a38b6699c3271c61b8ce09ae7271c6a38d729963271c0648cb0998f0d6466383cd09bd3d2e1ac8b670192166a67bc1a319ee17ca6a1cd43034535366a681a29e93068c16283449e8f068c23484fc9e8b0a243a585df09152d8e144874b0e5a2d8a6bac2890bbe049a69dcd3b05b134c616c834b05d1369618a84b91b4a254402e4b4f862a010c5a784269b530c5422b8da896b72d6c18a4da79b4e0bec18a4d0582ae08b46aa8d0496ff2dfc125815699e7055c6aa8cf296972d2c311822c9ad708b46988d6a9b470a9403a8da311aa046265ac2a50eca35d465a4cd9854a336408c4f43806e17ca7a0c4070146173c3c74d039a06101a631c0a30e46318c3c74d599ab2028a5accb590b1e12e279fc6d70971341e03a8d071a2134ce4328d3303e133ae67588649e7b219402780869e7722c40f84b5196a207c279cc04308ae1ac26d0c043108a2052694cda11a5128de38185a3146d2e0e381845917053cde381830a9e6b1c0c3e24ba38b3e0dec5d14f338b3e03c45c14f318b3e19f2797c59f04b93cb62cf822a967305043e58b3895f305042968af89e5705044e94f29891a072c57c4ac9891a042c5644bcd891a1cf45e64f27891a03ba792c48d00813c8e246865c9e4312342084f1f891a105a78ec36305b6045a78dc36306ea2be25f9c36300f62fca78cc36301762f3278bc3630ebd3c56063883d1745282606387e11411371e06382f51b8d3c4e06382b517053c4606389589e1f031c32c4f0d818e085a535c921105a29aa785c9210a6e2e8a784c921113628da64dc921096a326a783c92102953c1649086569e0724841834f018a5608d45f94eff8a561e445644ab98a56143455c49dd8a560f944ee4efd8a5606745e64efb8a56255277cc52b12c93bde295878c9deb14ac0c54ef38a561662778c52b04d13bbe29588d89b9b0e1c0128dcc9ddb0e1c3a28ab89dd70e1c3b789dc9dd30e1c0ec4ee7870e064a772c38701b13b8e1c388ec9dc30e1c2504edf870e26426ecc63505a237626f0c63506a6378276ec635048e282276dc635068d3b6631a83d89daf18d427a4ed58c6a1d4a769c63509853b4631a86289d9f16941b78a6a9d9b169400d8ba29d9716942df8a089d9316941148c9a9d8f16944418dc69d8b) (ReplayFast.packedGroup 6 0x3dac53a89f11d01423657b8af519d234ec5328c571b2635345ab8967197e2df41e18c3b1b2e2a2c56f8a8915b242348478d931a9a26b45be83c316ae259c6cb8a8b1512151c7b58b9b17622ecc83a8cc1198e34842d481f520a2399410090691e89423e57885e5091e3f1c776906b19820e741e58bb31a4233247b585a9189a07d47248e5b03f635fc6dd87f71e7d423657a8ce916ae259c65f8d911b2e2d6c6bf8e5b03ea16a46908cc11e923fb47e382011d6e2ecc5c28f6b14ea27c47404a238bce41f2845cd9319c1416e69d8a6518ae2e9c5e08b4d0ef230140f0900a9cc32bd46748d931a9a2d5c65f8d911b2e151c7308d931a9a259c6cb905b198234842d481f51cb635fc5ad8af1091e41f46478f431b6a338282dcd971fda2e144f88e809cc341d46608d210b5207d472d8d7f16b63ee657890898bca123c83550759b2e3d247e382011d6d414e61d9031204e365c57b8adf15b2349c3288cc5078633548298d270ca20f0c66a907515c2422483a8ae116de365c55d8201158204ac7dc8d270ca20f0c66a8af72062409c6628c3b16de41cc5ad85a91f92398448a899b0112323479f8fc116f2416c0464fb99afe396c0fa85a91ab63ee472d8b6f1f922bdc8189027198a349c61d8bb3122a266c04490051b4a2de40468cef2116396c0fa85a915ee40c48138cc51402259c511908d0cd63dec2a383391f7d423656d8ad90956386a845c4e714463562844cfc31f8e2d6c6608d7f1cb607d42d48d20a0a740cc1ae85e50336123c7e18fc7198241fc6c9900f1a9a41ac6908bb30b5207d472d8d7f16b62b8c5968b331a6a259c8418c5718a6421c7b58c4d004e39246ac85970dbe33bc6338cc91b761ddc802838920a5421e56f8ad9145e42040598c731a1a1b7c6648e491b763134842c41d17923a62841cc3b15be2b645329081016631cc68686df199239246dd87dd056e347a840caa520ad41fe2478fc7198219441e18cd51f862b845ad8d7f1cb607d42d48d20a0fb2e144f88e80a0f7298c74c5079970e27bc1b98e749deb2e6c7404a238712414a7bdcf6b1486348466f505b99de419e1c49052a0eb349c32883c319aa30ec56f8ad920ea07d472d8d7f20ce2acc55d820115822d6c73080f313363f4c82d8f3ea0cf41d40fa8e5b1afe349c32883c319aa2bdc8189027198a3f0c5ad8b2d166634d483a81f51cb635fc6938651078633547e18b5b1b2635345998b2d15c641cc57b9031204e331461d8d9715be2b645429067191e3d0c7bd907503ea396c6bf8d270ca20f0c66a8fc316b6364c6a68d9720ce323c7a18af716662cb47e38cc12062409c6628c3b15be2b64532902304e6403c51180d51b762a946648d1918d53dee62b8c531ef634a4139906b01e6266c0448dbb1e7e3bd46ac4f7b96662cb43248a22a04735fc6938651078633547e18b5b1b2635345968ae315ee40c48138cc51876365c56f8ad9150a41ac079899b011236ec79f8d1f1deb332423c839d1dea33948118b7905923dea833d07503ea396c6bf8d270ca20f0c66a8fc316b6364c6a6907315ee40c48138cc51b2e419c694827320d62e14834506792ce2ccc596906120cd41de8368d3aa0eb349c2d490731afe396c2d48e591a9a349c61d8d9715162b7c5448ad91b3a41d4095827320d603cc7e98cc9157211e283ac5a91a4e365c83a8abb04022b0482e8fb8a0eb36746938b6f1f92310461d8adb15162b7c5448ad91cc63bb467781ed073a390466481251fa6151480284ab1c3541b68368c5a9f8f365c8388c60a0e741cc5598fc716b541ce6cb8c611a423304838ccf713fa3fb2837cd1f1ab241b65328c56a0d726b47a28eb713fa3d0a6deca3d1b7941a64f889451d01419e8338f691eda28b45cd89451d01419e83088ff12ce27c44a28e811bd62e845cd8a7f1ed6315c517901918a5419605c8e81146a3a62831ca3f10a63da2511d06111fe259c6f5860d1446315c7b48f6d18a628bc5ce8e98a0c3151c19c905f98ae314a7dccfb91d6d41765b78fc91b3a30ec56f8ad901e6266c7e98da520b7332482ccb7919ca0e72828ce5b19aa30ec57b8adf15b233fc6868cc91b7615144248c8d20a22d3282bcadd15b2415658c87a8a0a72b6c56c8e1f0912385a828cadb15b219ac4268e1ea09f05346c290490f7e3daa826cc691c353fbe4888feea09734045b3504989ce151c19c8cfca08f316c5a68707181a07847ca851d1c1d3156693854706723152655ccab03e941166608f48a0872a2c63e904193b6362a81fc0111fb940f65c3902aa07722446a950399e9234846604af195e23f626a9ccef1e422b6c56c8a851aa640de70b82e317a131466608e5b18a234827e9cb7d07862dbc5bf8dbb1fa62d6a81aca410236378a819d03115e23cec6d0503196de36046d38d7f1fa540be77f8d7b944e2c4c29585fd1af540b656f8ad9182638aa815c5151ce940a64218bb31712380a813ce5d15e22bd469950259c863cbc3df502395be2b6c71050218a721fb4724501f95622abc754501d96c216da80dcd910b6d3fae6068613116e3e547f550198c92151c74c5017980a337280acaef16a1404e5018a0519ee2d92808c3911ec5403e6948d20a01b2cb4731500b9c1e32946df50099e8e3ad44878b64a00f08ec4558eb7192140166838d7f0ca22d6c1e18d9d19aa)) (q (ReplayFast.packedGroup 6 0x35bc82389fd1cae3d0c5598a031cb635fc5ad8d2719d22df41e18ac1157626b461d8af720b2396c6bf8d6f208e27f472b8f4315662df41e18af72062409c6628f49198241745608abb135a30ec56f8ad910ee3ae43bb83851b763cfc5bc861f18ce283282ccaf1122a151419a861b1d7236ec79f8b4d20b22daa82dcc8d20b62bdc8298d6f208e27f472b8f43156640c48138cc51e92330482e822316fa2b0455d89ad1f7230ec43b8eb9170a2ecc72189091e7e2de481d808ca0b7414c6b7904713fa395c7a18ab314062d6c5be8ac115763d244d68fb9184e30ec5788c551f7638e475c8859133633b482d4a6b95ee40c48138cc51b2e2bd48218a4713d2398437386d9131e2d5c82e8f0519d233047a48fc714d63adc43b903320923dac5cd89451d8d29ae7828a03170a2ecc7638f6b1b6e29d45354fbb95ee40c48138cc5198241744b38fbb1ed628e45218cc7180625dc8254fbb95ee40c48138cc5198241745cd9068941b332461e907ca08f3ee48298d6f15ee40c48138cc51b2e3fb4660905d0dce26b46ba8ddf2085423e7118bf11c1d39966c88cbf16b5377e52389eb1bd135be6c98d4c9f733ee46b78ddf1981339667089eb2069377e0fa85a91a413ee68298c3b1b2e2b7c56c8e5b1afe3ee46b78cc1201e414c57b9031204e3314660905d1bbe410c6c986e719ca39845208ce099cb414c57b9031204e3314660905d1cb6377c8218d27197e2df41e18cd515ea33a43738d97191e33945788e65191a411c8474fb98ca241cc7dc83c31a5228345018d911f7633544d68fc315762b042bd87ad1e8a40cc079891513363f4c6468f3f16f2023430f8d5318ce16d46644fb99cb635fc57b9031204e414c6628d6f198241743738d9716b62acc6c98d4d135a3ee46c98d4d15ee40c48139053198a330482e86e713fa3d0c72b90431cc229046704fb9991e35d47a1904313ce40d4670504b8a96412a847cddd1b2635347a1811b19c1411e6c98d4d135a2df41e18d7f1876365c56f8ad915762b042bd8f4501e6266c6dd8f3f16f2023430f8d5318ce16d46644e659b2635344d68b7d0786365c57b8a8b151224542a2861b1e8a36ec5a6857b16d634347324ce59bba364c6a687ad1e86046c6704ddf9b2635344d68e571aea27f47a1857b0f5a3ae45788b8520d1412e56d8ad92096387a6eecddd145a377a82ed031204e2bd45ab8fb319d2348469385a903ea396c6bf8b5b165a2ccc69a4d6f95ee40c48139053198a30ec5b78d9715ea35bc7a48fed1f8e395c5598abf15762b0482189e920ba3f1c5598b7d0786414c7a48e5720862b0455d8d971fda35bc61d8b6f14022bdc57a8adf15b21b9c7308a2f148a415c834894517422e445c68b851d6e15ec8078d291ab6337c0fa8e5b1afe36ec8398d2719d233945b58cc9169a184c3ed8e9918b541762738b5719d2349c5ad8d7f1cb607d46ad857b0f5a3adc8198b851336022482e8da51ab230f45bc8c011d8e1c2c4c78d2b1cc228e41928f5a99cb396c6bf8c030786335461d8479073a332c6728e2316f225dc823505795662df41e18b6f1b2e2bdc57a8adf15b2415c6938af119d21eb443b8b191ab63adc0fa907d1446396c61e873718b636ec60988b3211d415e5598b6f1b2e2bdc57a8adf15b22d6c6bf8e5b03ea356c2bd87ad1d6e40cc83e8a2319d230f439b8c5b16323f4c609816d211f33246868f849cc327a46f45053a0a62bd46748d931a9a32fc5be83c31b22365c57b8d3b1cc22d8462d8c57211e330469085a903ea396c6bf8b5b20ae414c6c88cbf15ea33a457b8e611a762d8462b908f198234842d481f51cb635fc5ad8d931a9a365c63c8fb920a6364465f8af519d22bdc7308c5b1a762d8462b908f198234842d481f51cb635fc5ad8c5516fa0f0c66a8b5711fe259c61d8b1d16aa36ec2a280d5109232346f58b4d095629fc6068f691eda0e245d28a390e0e402a82bd00f025609cc0cd906b15e203cc6dd8b55954a396c6bf8b7d0786335461d8a8b15be2a2456c86131992218423c839d1e3e2ae46728b5515762b042558b79208f323419a8f3e98f3364465f8af519d22bdc62d8d3b16c2315c8478cc11a4216a40fa8e5b1afe2d6c6c98b5712ce2df41e18c3b176636dc5218cc7163a31e457880f3011236ec5a68613180a411a63cca8b15122b7456c848f18f23c7c731508f95ea33a45ab8967197e30ec6cb8adf15b23fb47e39075170a123c095908f176636dc5168e81187a1cdc55289450cb6415c57880b31fa63434664508f970a2dbc6948d5b03ea396c6bf907320d22bc2730caf520a633a465f8d91211a2d5c6cb906719823fb45119074a0b72de479f50679b2635345be83c319aa30ec6cb8af715162a24690900f0b5204ac139819b03ea398c8358e5b19de35fc5ad8af1122a022464690671699423657a8ce916ae32fc6c88c3b1b2e42345178a39147e290c32d8b1920b6288c8458feca0b7364c6a68b571b2e2bdc83a8cc1198e34842d481f51cb635fc5ad905b20323ee2846caf519d22d5c4b3908d187a39847b58b9d14c63a62846caf519d22d5c4b38cbf1b22365c846835d211e364c6a689ad16ae259c5be83c31b2e2a2c5448e5b1afe2d6c57885471ed62e745cd8bb1176641d466390511cca08048328f44a11f07d42d48d2119823fb483a8b851766) (ReplayFast.packedGroup 6 0x16a472c906514062d546ce8b5b20a641fc8469033031e426c57b9031204e331461985591ad633b4660905d12ce41a45cd8f6b147e3382676cc3b15b62b747e3907515762b0455e899b1c8a36941298ced16f142068328a0316aa414c83f908d206619441e1909b15ee40c48138cc5186630ec72d8d7f16b62b845968b331a6a41a456f8ad9171a42046dd508d96aa426c8468e6518f235fc6289074a0ff2d5432883c321362bdc8189027198a419450190531866123c83f90891f8e330482e8d210b5207d472d8d7f16b62b8c5968b332106315c5118c5296ab426c8328af715ea349c65f8ce9211a2d5c63c8c5b20ea330469085a903ea422457890691cb62df41e18b8d16aa36ea844cd6f2112365a84dd06513fe414c5458c7d213628346dc81f50b5241146c5903720ca280c84d8a0d20a636e46ce8b5b03ea16a48228a87200a27fc63e8a8b1b1630cc61d81051ad62a147e38d21198140de4639032950b2b6c56e8ad9150a2b0455e9036950f41944ff9053151631f412b8d8aa08b395c69090449b7319441e18af72062409c66289fd13fe280c61d8d6f151631f472d8d7f16b62acc5708ae3165a2ccc7a18d351cae362c12b90472066063c0568ef4a08f27a46198adf03ae3bd47408c4d171a39246788ccc941b426c83289ff1406414c6198c3b15b62a2c57a8add18fa33a47328b571afe1b9c0a68e5b03ea16a46908cc11e923f1c72b909515822af46c58a4713d2095c802905b0f6e31bc7228d6b11ae38ea82dca0115b62b6470d8e1712ee310c82d509ba0ca414c57a8d27197e33a45be8b570786335484d8af11176063c0568ef52086395c7a48cc11a4216a4506906515ea349c6748b5720a6426c578818f015a3bd48218e571e92364c6138c3318763eec71c8d530211283664681f49deb259c52389e91dea3daa84dcd2720ca426c6938cbf16fa0f0c66a8af519d22d5c83289fd20a630cc61d8d6f135a2b7c56c8e5b1afe283465f8b7d0786335457a8ce916ae05346c9906513fa27fc8298c33187635bc56d8a8b15122b6463e88771f8e3d0c7318e5719de362c5238257191a386c70b89771886411a506d0951e862aec5608a0d157a2b0455d8e5b1afe349c65f8b7d0786414c6198c3b1ade26b456d8add1b72095c8294db9a0863ae41c28f3f16f202346dc8e4503d6348a506cc8d1aa621840468b791e7e42748218eb90fee28346dd509b83ea16a46908cc11e923f1c43b9094a13b349c65f8b7d0786414c61d904aa12b2bd46748b5712ce2bdc69d89ff1b2e2a2c63e8e571d6e362c5c28bb3148e27a47408f6b1b6e29d46bc5047a08e331a832cd6f135a365c6ba9065212a427469386510786335484d8c6b150d426e8298d6f135a35d48328d971fda330484a909d213635bc4d68d7520ca42540cd8d29210d426e819909b1176427469390050ca20f0c57b9031204e365c6628c3b1ade26b456f8ad920e62d6c6948ab315c22ccc6ce82731cb63d1481180f3011229946dd8c57199235640878c01064a304479583891c1d426e6bf8e5b03ea16a46904c6b82563f0a84ecd971fda330457a8d91197e419c67450959ade26b46ba90651b2e3fb466090532062409c57b8cc520ba259c84a8d270ca20f0c66a909d1f8608042478d931e8a40cc5d9818f1ed628fc670509da13a42546938d971fda33045ad8d7f1cb607d42d48d20a10f365c7f68d211981427684a8d971fda330457b9031204e331482e89671ade323c8298ab31e86364c84e8d9d1cb635bc6cb8af716662cb45718ae1212a349c32883c31fda33048189027198a41744b389ad1aea41948298c33187617947a28bb32106315c5528c53210e3dac626909b18d54276819818f20c6338284dce4918e61b7a84acd6f135a35d48328d971fda33048298c3318762b6c5458a8915b2364465f8d21211a2df42d48c79078607d47a28cd51cb6179409282011afe398c5ad8cef15e2386c45d8c8ca103420484ccd19199141966cb905320ca410c7f69099212a349c61d8e5b1afe41cc6949097118e40ca84cc1f50b52348466050979cb635fc32883c319aa30cc3d688e107263f0c5ad8ae115c639242cb8d5304ae401284acd971fda33046c88cbf1a42403c2d481f51cb635fc5ad9093118e2bc2849cb7d078633546198c3b15162a243d688e11cc6354c12b8c8c9fa733fc70b509195ea33a46c88c3318762bdc56d8adf15b2095c4638af11cca40146a988610d8233245bf82b70fee2d346d28c01064a0e2470b8d651c1e0bdc42b8c0d1d6541966b789ad1aea365c7f68cc120ca2bdc8189027198a365c7f68cc120ba323c82190911fa630ec829903b208542466b78fb91e8541960fa85a91a4141460ef905ea0772af45608e5b1a4e19441e18cd518662b6c56e8ad9150a095c4638105191a40ec8194fd395ee40c48138cc51b2e3fb4660905d191e410c82c8cbf1b22365c7f68cc11a4216a40fa8e5b1afe2d6c5be83c320a630ec825cabd1582396c66a8c3315b62b7456c8a8504ae231c0828c8d15e240ee691903790ee39140bf82531de233fc81b8e1aa0b3410c6b78fb91e85416e66f904797623d9a7dcc9670dce291c4f58e3b14423d848018b9b1ce9414e8298fb9208e29ac6c9904713fa35bc72b8f491e8633045598d2116fa16a41e181f519aa396c6bf905b15ea)))) (q (q (ReplayFast.packedGroup 6 0x40c48138cc520ba23fc7328a0320ca23845ff903320d225145c68ded14f22dac72d81f50b523482839d06b170a41f43b98e7496d7313457b9031204e331432883c31afe36ec5ad8b2d1666315c6c98c53198e267c6ac81e116d604d4608810f1e56383a823ca030ca20f0c72d8d7f16b62b845719046a103334481890271b2e2bdc840904313d641cc6c98fed19823314732905d0dce414c6cb90731fda330457b9031204e331482e8cd11cca42048218651078633548328d6f135a42744638257206621dc7a28bb31a4216a40fa8e5b191a40ec1dc8ddf1b7542765238d971fda330457b9031204e331482e86e713d637a2829d0532066231c6f48a4119c133962498d2ca0e73344840904313d635bc81890271b2e2bdc83988c719ca42048218d6f2062409c6cb8af7213a331482e8c8f1f723d0a84ecd9719823fb2672cd291fda33046628e6520ba40cc470906b170e26fc73a5073a102410c6b79031204e365c57b90731982331482e86e7191e364c6728f4296ab1b9c1118b54a0e73fb46cb4d2996de34a46ad81f51cb641cc6bf4e659cca427469050819ade26b46ba50599c8a348a7ddcd2308da3232668ccd11f7641646938af519d22d5c6b78d972102410c4638af120961eb4470906b03ae41f2825ccd120b23eec8409043118e2bc412b8d27197e2df41e18cd515ea33a45ab8b6f1b2e356c80781f51982396c6468f491f8e412c43b83b91d6e36ec39b907ca10327f457a8d2719d22d5c6b789ad1cae41147a18d290f5a15ec5788eb91cb32e148344cd19f7641646688af51a4e33a45ab86e71b26365c72c908120d22e1482b857b1d6e39847a48a4119c1415e500900f1cc229046b950819cb2349c65f8b7d0786335457a8ce916ae36445b78d9715e21eb443b8d5b201e07d46608e5b1e923adc840907d20ae323439b89fe99a33eec4fe90591a4e35bc4d690431cae41147a18d290f5a15ec5788cd11d7127fe1dc8dba9cb327f46938af519d22d5c3738d931b2e318467b8e6114823382668caf519d22d5c5c290689f7735bc4d68d971f762bc47f68d752086231c6938af519d22d5c6c98cd119c12aee6808dd2a0472e1c833c9ef2055334652086e713ce37a2840c9eb20792d566ee8a1b1af9425624d83251b7d3eee82c8af51a4e33a45ab82230dce364c8328d6f135a365c8298fc7191e35d46608f432086403c470906b1afa286c4f38e3b148233826efc2231712357a829cd970f5a3fb48078cc0a0b3349c65f8b7d07862bd46748b5711fe419456d8add184e41645608abd20a62bc462a8ddf128a37b46fd8ef5186613fc8218e57208a3d242d481f51cb6348c722817f1dee3eec71c4ddfa0a62bc46b789ad1aea410c4638d2715ea33a45ab86e71bbd3eee72d8c551a4e32fc5be83c319aa364c57a8ce916ae41a41fe8b8d191a36ec43f8fbaa0a741646938af519d22d5c4b38af71a7641946b789ad10ee414c84a8f49198234842d481f516aa3ae45359043148e42045a68d27197e2df41e18cd519a1414e82c8d27197e2df41e18cd515ea33a45ab89670dce2bdc69d8d6f135a365c7f68d751982410c6908a470b5242040fa8b4d19a2377a5aacd2715ea33a45ab8223170a3fca668d04b04ae334282ccd27197e2df41e18af519d22d5c4b38af71a7635bc6cb8c6115162a2482c89fd1e8633dc7768e57212a33041ce90431a42291c4f485a9210207d45a68e5b16d636ec5c687371d012d8662b864916c141666938af519d22d5c6b789ad1b2e323c6ba9058a1032ed46db8f6b18ae009c5b0506596de4194501908116aa414c655906716aa420456f506795ee40c48138cc51f8e330482e906720a62d548409065140635bc6cb8e5b1afe41cc5ad8e651a522b8481982732046288c835506783ea16a46904cab956604ac655505396aa42048328a0315ea349c65f8ce920a6419c6605053a0a641948408b551a4e2b7c57880ad15ea33a45ab907d20e92b7e0cd848f201e33047e34b55a0ca280c8298b5515be2aec6608e59198227f44ff8d6f151631f47a18e571b16424c0fa85a91a412aee56f8b55210241945019053186630ec5b78d971e923f1c72b8ab315762b045ad8d7f1cb607d46ad857b1d6e424481988bb133640146d28d53011a2de272ccab316b6348484ecd7f213a16a2849ce5b1afe39944639032a1232e144ff8c7d1516362c4f48af519d22d5c7408c3d21212b7e5aa8af72062409c662908120ca27f44ff8a0320a630cc61d8d6f16de365c5458adf15b231f48498fc71e86330472b905d1b1627a472c8e5b212e35fc69490729cb307d46ce8d5b16b623848358b851d0230f412b90051aa62184664873716fd424e55987ad19572d6c6558d5aa13b396c0fa4b55a10241944fe89ff20a630cc61d8d6f135a2bdc5458af515be2b6463e8d27197e33a45be8b57078633545aa8d27197e420483289fd20a635bc84e8cc11a42403c2d487ad03ea3d0c8498e58a13b420483289ff16de2a2c63e8f491f8e395c3d68d8b1ab642740fa4b5595e222ec0568b551982348480785a903ea396c6468d7f20fe2aec560857b1aa621840468b791e7e1a3c465899b169a36ec75c8c111b16389c4f48b911d0141fe6b78a8b18fa3d0c72b88c71b152d56829906513fe2a2c63e8f491cae231c6c54e599cae410a840d08103ea) (q (ReplayFast.packedGroup 6 0x36f64af8c8c95831e6c59cca611f193ea65648a271f51422e3ea8b6695bb29847ef4adb8c922f044cf8ec896fb24946f05081947a287631c8b52a01b2e2c28a8eed97063a1a56cc1490a9636fa7c3c44d1f0d35166a28dbe95130b9c6df5079990a36fa814c9f1147e3dac7b48b9d173604046e38e831a5e2b7e5318ea09b2f3c147424c9b8bce27c45ce8b9b19363a126bccbb31ec1315639b8b8d1d8d349e48b88b31a6935f648b88b320bd31966328f4e99fb139c0ef87f919f940665319018a1131efc7978e009ee3298c7e84fbd9a760ce42a38fbc9adf290c5d88db6995734ec0b6808b20d93f1e3b68c5695eb0aa46f54fbb99aa3eec72d4d29962e40ce6068f949bc71e7c6f14cd18c92298c4cf8bc11d3139967328d3a95ef2bdc64f4b6b93e22daa732c8b3122e41b2578c2b71712380a82ec8f51a6d40c64f582571bd12bde6cd8cde96df290483ac11b1c7541ce2558dcea0cb41948399075170a2dbc57b9031204e331482e822315e2399466890692066066c7f98d2896df41cc83a8af119a2280c8329031204e2dbc57b8af519823f1c2478cab1ade41cc5018af119823f1c83a8b6f19a232ac5c2906504463fca6b7cb5719d240cc662904917662e144fe894513e23a146e38ec71e0a35bc49084dc9adf02641d3872116c23db46f68dfb1c0229fc2ac8d6f13863dc26b7cc3f149e08da83ad07315e2334483a8cc11ade34a457b9031204e33148448e65206635f482e89671b2641a45cd8f6b147e33826beca031a4216a40fa8e5b1afe2d6c5968d7c95e32bc457a8d2719d22d5c8398c55170a41a262acaf11a4e2bd46748b5711fe2bdc69d907319a2419483a8cc11ade403c62a89451bf6259c8348ba117363dac7b68a2f14fe40646bc4d6f9ade365c095827320d52bc66938af519d22d5c111907319a24194578908915be2e145d98d5ea0e735bc6cb8cd120e640a469489ad04e63d147f68cc115ee40c48138cc520f24172545c08b02da0c9483750299b2e35bc4d68cd1191e40a47a182011e8a3fb46608af72062409c662907920b940a6613902919a22a2c5448ad914163bb48068a3f14394036668812515aa41cc6cb8fed198239948149033143a282c6608af72062409c662905d12ce2a2c544885320c63d8419c845d0a8e2e945d88fbf1b26331c0f08b670d863424755900d1af93bb6720810903da3c7c552865b163236347764a1d9b2e3fb46c98ce09afb2ccc830502999a2365c7f68cc115ee40c48138cc520ba259c8449073033634a46b78c8f091e3d0c5d9822320ca40a46268f6d143a35f2814cd971fda33448449073033634a46b78c8f091e3d0c5528651078633547e1835d20ca330457b9031204e331482e8b19044619441e18ad91a4216a40fa8e5b1afe2d6c5708ae31b1a31cc36f8e49205235f46dd88172101411609f8f050c4a38146f6860d0c9234ba839cd6f135a365c83990451fda323c7a28d27198234842d481f51cb630cc65f8b7d0786335457a8ce916ae259c0a68d9319a22b6c56e908b188215641fe8d23191a2ce45608abd02563914807817f18aa2ecc6368f6b1486331c3358c7e96732b546c98a8b1512398c7338eed194607b47208b19167236f46704b3995ee2bd46e88dbf0e8605b459c508b95ea349c6748b5712ce33446b78af1091e2b7c7a18db5211536f6621854b1b7a331a5b0ca3f17663daa822d07315ea349c6748b5711fe259c57b8d3b19a241946b789ad1b2e4114095848f1fda3d145788cc1201e2ecc62a8e051bda3db43248a7f1af141168398af51a4e33a45ab88ff04462bdc69d8cbf19a241946b789ad1b2e2a2c544904503363fb46478f451cce2bc46608f4316c234842d481f51cb6410c6268af715ea349c6748c3d0c9240b462d8bf1162e339a821cdff143e35f2822d07315ea349c6748b5712ce35bc4d68d971fda323c7a28cc11e86403c6da908aa05b31346938cbf16fa0f0c57b8af519d219242498c5b1b76304c816810f162e339a839caf51a4e33a45ab89671b2633446b78d9718361794139820120ea2bc46478cc11e86403c62a906319c12d867028ded0c1a2d82840c2451e7d33466688d9715ea4204501907315662d6c6bf8e5b03ea16a48228d21208633047a48a6b0f5a15ec75b8a01118e40cc6748b5703ae41f2500d081140633448398ab316b635fc72d81f50b5241148218d971a4233047a48a6b0af63adc5c287ad13e2280457a8d6b16ae33a481989451d8e263c7308a411ae535ae3738e6118ee3772535d0732102280c6688ab316b635fc72d81f50b5234846608f49208a410c55e8ac113e241946cb8adb15ba34a45358a471866231c08282571ad64014722817f04a63bdc67f8e391afe396c0fa85a91a4227c457a8877206633a45ab814d20b62dac5c04e399c723adc5428b8517660ee47018b7f0e421cdc7634b6b971a1cdc7405073a10227f46688d6f2062409c6cb8c6115ee3d0c67b8e571982410c6628e6520ba41cc84089fd1b2e318467b8cc115ee40c48138cc520ba088c6b78f431cae410c668906514d62dac12b8cc11cca231c8198af72062409c662905d0b86411c0fa85a91a412dae8358b851fe541ce6949073118e40cc470906b03ae41f2839c9fd1b2e318467b8cc115ee40c48138cc520ba1b9c6b789f11cc229148398cc115ee) (ReplayFast.packedGroup 6 0x3dfe3618c751efe3ab25bbcaef16ed35865768b769e6306045fb909a9443344c7ea4f97970e2e4c4ed8301094a3cd452c8f96a1eb43d432883c319aa33645108f311cb635fc32883c319aa33642d490a1192230745208eec9e6316a469089fd1ae6350a510d05721e9286e0898e44a1fb35fc32883c319aa33642d490a1192234846608fe11482185c77650318a2a40c4799805e9ddb2e2c4f88eed1bd2263c76287731d8d43ee76281469ddb2e2c4f881d7137e3bb287ad0f50ca20f0c66a8fc2a1eb43d432883c319aa33642d48b651a42330467b90fb1cb635fc5ad86510786335466c85a91a422cb469a8c5f1ae6396c6bf8b5b0ca20f0c66a8cd90b52428464889ef1926290487e8e5b1afe19441e18cd519b216a48508c9116b6348455b8ab51c722da462f8cb715ca2b844f78c930d0a1b644c7805f1e1a3c146a480991b76286c4c78d490db23c0c52085a921ca366c6ad8c9f143a288250dccdf143635fc5ad8ab70ca20f0c66a8cd90b52428455a8e3916d23cc464889ef1ac2401428a8f3317422e6c783877111c242c2783c257159622ac6018f071afe2cd46628c5f196e19447a08d81166e397485e87f31a6542f656588ab1806194464088e11a1242c43f290bc9e83327c33381811e8232044708365195234248588edf05ce1f948538df31be21d1c6218c2b1dd63ee460a8a9f02f53d0656588ab18062f4c59a8d7f1b022cdc72e8f3d1a622cb4273865103023204470836518ea34248588d3d138a1f948538e311eb6388c6248895189a37dc7a08dec9437356c50d8b9b06e63b1287ed0e71ada356c47090b0a1f7396c6bf8b5b16ca16a46908cc119ee317c7f08d731cb635fc2d490a119222e1c4f78ced131e0dcc7624b9f948a27bc5c989d90d0a1b644c78f9b06e63b145cf8a611e113b5e4f78b8f170617fc5e58e5493c727bc4eb8e3b1bd204144df89e31dae39da83fd09d20fd43e66cd907ea1ef0ce42a38d2e9a73396c6dd8cd51a7232326b0cacb1156300c5e98c5f196e2cdc59a865110fe43bc3f28e23183a238433390b1217a327a510c66717fe396c6dd8bd319aa32340b0887f1c4605cc6338ccc942b14f45de8a47142a38ec29f8a2121da358287acd131fa943ce2118e191a3643c60148e6ca1df34246ab8c9900523ca27a0c6491e81287628a89ef14c22872876c13f06023e6c51b50eb991232c26a4c9ef00222e3c7624ddb948204146ed4e1b9a92386a874cd5716ed439e22990749437290442984531ec143965d88a4110a6114c7b08d4b20e93b4628a8b82a00729145db8b8713de14f4801853d148a2edc5c389d70d0a1b6402f8ed11e063cbc8728f64a00738ec8018a1b1706174c72150e5a12e3d72871cd1318f943861588ec4a1bf289c7bf50dd8dce27c474088131bd1436e4f582571429436635d8aeb1a9d32be71d8a211ec136466c88cbf16b635fc72d8d13191232dc6578b81171627bc73a8773183a3a0286bc02720bd43562299034a1a72e1c4f786171cea1dcc7405003948a400a868cbfd1931433e5c386e713d6290473a89bf1bd2185c5c04d71975635c2866c2011f85432e2bc8dbe9afb29a45338d7ca19311348194d7191be35c2863cf110131431611f82ad2001430e22983e7200143066148e74a17f1dc43808ecaa17b2f4c08d8787217a388c0b78f3f0382112c6f050bd983225c46f0844b1e7d35366c98d4ca087290461984e1208542ee3b88701200142e607680811fd142de3688c0a9a8b35147ad50b5977642ce70189091c8542c65998b2d1a6a42be6c08da1166e2cd46628ceaa0b70e4482d8faea15b080480950ab9f66318c6a98d30a15332ec71250a7987635fc1e183350a8a3cfc6dd90a592e22f4c71150a38af6404a850cc61210e280c4fe8d2116b633045598cf6a13f28f47b34cfb9a0633ea631c4e714d2299c6318b271e81421e6908cc11f692a1e5c38a3d176e380c4688f030c723d9a81bd01315622abc71c8b689b732cdc59a8ae515c2319c75880731991283651f86850db23b647828faf13ed35062628d411a363f12841c7ef1bd237fc628cf0d013131e658e8e6894672edc51e8b871726276c4eb8223029a390c7018f671b3624244fb889f0dda3e8c52c8a5b1d9a28cc73a4e5f9f66397c6a9caf31aa5324e6b58b5b1926317a676ca4113ce046c29e8e3aa0eb29044f3907498cb2a94255866b18ca373a846cbfd21193e5e7cb8ecc995f139c657508da11a3eda84dcf4f211b0b8c66e4cad877232b252cca591ecd41fe7018e43121227da84bcbad0a22390a5bccbb71b36144478188d11c8540964218511176640947b04d5395de34cc72e4d83976228f46cd8d831f5d369662980271ab1424643f82a3151d2e5e68989ff93fe3ad282bc9fd1a26415a7c9cb971f252b6658c8ad89fab3f545c0509399262e0263ecc6113ff3f547a34c819156320282bcc931a85412e5c7835b1ce92c4e5898b0d1d593ee658c832f1b7d377e6c2805ea077061c62e509d97523eba67dcd3119f5414e0a68e751ece30a46218e1ca08f2d5c14b86a51a5a34dc5e28d1f16522d32542c18718ad2e067a38b64a0b71b1c7b14e3993b6325a730cd13192231846448cb71e8d32464ed8c909ad7324c7e54a019a263222535cc1d20c93f760088fdca05b290461986e32087348c6edc79f1bb5))) (q (q (ReplayFast.packedGroup 6 0x344c8668b81191232da866ca41183a3bb287ccf471702185c75a4af59dda2e045008cb6a1eb27bc87a4e8d94c23a32634c8af215f059c75650b1947e42727e1cfc3216219441e18cd519b242ba60cc4ab183142be2d490af16b6317c6908d72a15f16a47e58d211ae53f0e7e190af180631a45668bd7216219441e18cd519b216a48508af5192643e44b38c1d04e617948668d5b16b628fc84e8ae115ca2cd459b8c5f196e327c0c08d670d860d946548c751a1234f477084230d5a1f9467150d7a0de2ed47b58db721ad2f6e4d188d31d61338e00a8c670cce1bf455290df1eae338c7188bdf17b62f747568e23115e2c6c3378dcf1d6238ac54a8afd0f160ffc70350af9f8642c432883c319aa336463490f91b22324c6c085a913de259c32883c319aa307413985e5219a356c5ad8b2d166e317c6908cdf1ade414c62b8ccd171641a47408ff90bce314a829ca3d1762214c7b04c69a16219441e18cd521f233642d490a11922348466086e7183a41d2666cb65198633da7d7cb011ba141d6520907516ef3bb480050f388f227766658e22982b05844f786e71b2219441e18fdd1c7637a46dd8c15118e21fc4ee8d6116ee43ca7feca4112ce05343738ffd176238ec3198f60a1fb327c65b4fc3a16219441e18cd51f8643e485890fd0ca20f0c66a8cd90b5234846608fe1183a19441e18cd52162324c68990f9204632342558aa519b216a48508af50b5e2e1c6908cc118be32dc59b8b35165a2b945708e5b12ce3ebc66a9023191a2e1c4f78223147a2edc7ee8e031876333463490529f5f337c5688acd1ab62ecc51f8db51f5e36dc67b8c9f18ae2d94798906914462dac85e8c531b760ee48574fc39f862d6a568cbd709562a942d78ad715a236b46e78a9515263edc1b28ca918ea108c86f8e69163619bc6a790998312374a5f1c4230b5e10c42a590f302aa374a7d5c5851822389287ecc931a26396c32883c319aa33642d490a10dce324487e8b651a4233047f08ced19ed42c66bf8e5b20ae344c7ea50f584ae37a2510cb9b1ec1378e52081051bc543e687c8a2113fa350c32883c319aa33642d48d211ae53dee6108bb11ef543e687c8a2113fa350c65b8b8b0ca20f0c66a8cd913de43d482b8c891cb635fc5018b5b0bca42c44a28a03183a09cc7638e831ab6129487b9028a1f3288432883c319aa33642d489fd1a8643d487c90571a4233047f08d7314062d6c32883c319aa33646498fab171627bc040894517c63a1a7d5d0b106122a9459a8b371406369c72e8f3d1a622cb472d8ae515c22e2c4f78b9313b6335460e819b1ab63eac18084a516323b4462a8c8d1b760a8c1dc90991b1943e65108d7f1cb6415a796cd851e5e3cb44eb8bb721f13eae51f8bb3149636dc5b0909d1a06179c5388e891f562e8a87dd0fb1b353b5e0088ed696f708ec2d78cdf16f23232543c16515aa2a1a5bcca3d143928865108e5b1afe19441e18cd519b216a48508af516f22dec2d48fcb1a4235ca5bdcb5b18be34846b94af58ca20f0c66a8fc316b62ad455b8d0b9c722da2853cd0b214d3a5e74b864915bd30666e790f1802a31b463a8ca1031243c2768cb8713de3b427cbc3011e6a366c7cb50ab970e27bc2e9837317052de632883c319aa3f0c87a8aa5183a288472d8d7f1926360472e86510786335466c85a916b62b8c5738b2d166a2cdc62f8b651a42330479e8cf71a622de466f8bd7159a08ec85582730bca300c6ad90b110a63064831813f1e0a3b6c3128af50cb6373c35d801518de2dec63a8d6715361fcc7228f1b1a462bac5f48f40a157396c6bf86510786335466c85a916b6348462f8b7919be33047a48c9316c642ac72d8d7f16b630740cd90b11cb635fc5528b5b159a08ec56b8bd718be32dc32883c319aa33642d48db1175a327c0c08fb70d8631d486f8b191d5936c672d8d7f154a2d6c59a8b37159a08ec6d6865b1b9e2a545498fb70d860d946548c7308462e1c6bf8b5b13de19441e18db11b76354450d50ab9ab636d45f1830099f73ecc6a98a6914ce39745768b2b19f52a1e51f8bb3177a396c6bf8d81150e360c6468f9716c2313422e90ab1a520e248654be3970e27bc1b98b829437401428a89151706174c7014d51966e2cd41518d8d1ba62c6c6a84dad97fa2b5c5eb86bb002a2bac63a8d4f0fe63d3a5bcce5b1afe2d6c59a8d81166e397479e8d31165a2b9c5718aa5183a324c32883c319aa336451e8b790dfa09cc2f28d5b21622ec44298a1d18323d84646813f1e0a12ac76d862515aa2c6457a8dcf1b5a1aec00a8be117d231bc5bd8f41143536b625586fd1afe2d6c59b8b3515ce2b8c55286510786373c35d80151b5a31bc5bd8bd917c62fb46a78f4105aa41625bcca3d1cb635fc2d48d2119823d2460e8c9316c62e1c5db8b79163237545db8e5b1afe2b945708aa5183a19441e18cd515ae2b440cd90b11b6236ec5438c8d09560a8c6c6826f016640bc6868bed17de38aa6eacd5b177a3e5c6da4a1b9436348a57acc150586348c2ac82a915ea23bc3248dd50272340a543c915150d381e6e98e069a672ecc5218f649b632e1c6d88d490e413fe66d08b771ff5306619c85471a053d0609f85591e82411460c8ff895eb156457a4f079e0e273285ecacd195231d48798015152a373a7a0c0a905523782783cb131b59) (ReplayFast.packedGroup 6 0x421c81b8c931a26396c7e58cb71b0229345028a4f1b2230748518c1d148227bc5298a4d140a3a546ad8a0d1ffa3f3c7d9887719c6231c7fc898f16fe3af44f08a610991428e66f90a31ab628347e788771156300c5678e5d191a095c87a8a210dce3c341c88fb30132327c6718dff0302429a851cc1d0ca20f0c66a8fc3166642845ad8cd90b5234846608a03210e40dc6498d1321462ff47e78b87206239746464e959482281485187ad1f9e2e1c74a8edaa0b72ea482d4ccda14219441e18cd51f862ccc5ad8cd90b5228145018ccc9fe724547f94d83976628fc5de8b87172642ac6c18e43216627dc44f8ed91e063e8c52c8e92a14f429c64050a19afe396c68990a121d5368660e848f1fe624546d04f2d990a3742850cd7f1cb6438c8508f2d192208046bf8e5b1b3e32747e190e31c722da48508f2d1922119c6898d6b14162cbc59889ff170e280465a8a3f191232dc7a38b8120fe401469990f918332b342d78aa5095630646e787f3139a29547e24d33947e34ca500cd7f1cb6438c7968c910256428257acbfd21f13cb66bf8e5b14823cb46bf8e5b1a26428457a857b13fd3cb665a8f2d1702280465b4e5d963205242a58acf193232a41738ad9167a3742796c3e71dd943e66448f4a95eb29046bf8e5b18362bd487c8a01196d3f5e20e8fd6a1b312ac5668bd71832373c3f990d8a14335fc72d90571a263f52730d02f05cd288628a89ef21ea1b644c78f0514423b127e1c651078636447e18cd519b2398472d8d7f19262acc5ad8ab1155e16a48508e3916d23cb46488e5d1a423f2c6608a6918ae299c5018d8113de3f746dd8cfb0b5234846608d53095616bc4b38aa508ce16a46908d73196e28cc66f8acd02562a1c6e78d5b18a61aec4e68015147e2ecc7728c6718ea33fc6568f311ac2416c64f4d5384023ffa67dcc8d207a08047ff4a33941630745194e5d94d2299c72d8d7f1b0239747d98cfb1aa63cf46988d031cb635fc6c08e5d1e7a119c2d48d2119aa2dec2d48d211982280c84e8fcb0b52348423385af09562a1c66f8d731f66396c6bf8d81091e04ac6718ed71ab542761008ffe96f732347e58d7316f62de466f865b150f2c746048aa517ae2b347838dce9daf2c745268a511cb6335476b8a870c2636ea796cfc30ca20f0c66a8cd90b522acc7308e5b1afe2d6c6908fcb1ae633045018c93141636447968c8d213a19441e18cd51cc23cb46468fc319b216a45598e5b1afe2d6c6908fcb1ae633045018fcd14822e1c60e90309f9b15ec7ff509d9ab628347ff851504ae29047e58cb714d2299c5298a4d149e35fc6c08e5d13de0f0c60e887721ea1b9c36c898f1e1a3ecc67d8f051d7a352404c8d5319c63cf484e84c91b763f346f58d31193e28ec19a861b189a340c6318bf91e7e0b247f54f2d9f862ac455786510786335466c85a91cc2396c6bf90a11c722da45598b5b1a4233045058a031f9635cc6498f2d1ab628347ff84bd1b22386c66f89ef149e294c6158a41196e360460e88771bae1b9c4b39043213a30540c08c9e9baf29a45338a4d149e35fc6c08e5d13de3ecc67d8d5319c63cf469888c71ff2340c4c78f0d1a9202646dd8deb189a321a506cbbd148227bc5c989d7170e2ecc2d98a0d1c7637a44df853f1e661efc74885651ec13cb67e186510786335466c85a91cc2396c6bf8ab316b634846608a031e5a3f0c5598e611cb635fc5ad8fcb0ca20f0c66a8cd90b5234846c88c9315622abc8508e3916d2386c66f8d73148236044f78c1d157e1eb46eb86e7219a26fc6f44dd797fa2b2c5268a4f1f6633ec6a98ce321de231c0068de91eb63c3462680991bd53cb62bd8ffe9c3727bc5278a530b5234847e58d73185633045018e1b148227bc5c98a0b170e2edc74a8b7f1e5a35fc6c08b870f5a3b6a796cd5b177a16cc7cb8de91c7635e4796853f0aca3a4270dcfff097a05842bd8d5b14a2293476b8dbb054621fc5e98fcb196e30746c18c9f17f2388c0a48e1a985730ac0898dd71a452dfe4f7898f06e63b12870c9ef1726276487049e3977a27bc5c989d9170e278c870c6850db2263c7cd90e11e113fe646384c71bd1278e5c385b313c538ae3e38dbe9db727bc6718fb306e639d26ebc1050f3e376c6eb8edb0d0928365d9805f1e5e42cc5068e429d2b2e1c4f788ad118e3cb402f8de89cc3344c73090ea9dc330947b04e619f8639847708a3f025632d2770ce611f86344c7708c89192635fc6c88e951cc23f0c6898ee1191232dc7a38a0b1c5639840958fc29c5732d469982011d693a567a58e9515622abc8718e3916d208ec5668bd7154a344c6448cb71716119c6b58da713de12ac6e786bb139a00547158ee518ce31d467f8f31196604ac65a8ba907223fe46568b7f0e6e365c43b90089d2b341c0958cb5191232dc7a38d6b040214545c589ef1d6a40245d98ed1201a3ccc18085e71b6e3a5283fc9d71d6a40245d9907e9b2f365c7b04ff99ff2402411f8c0321d13fe67b08967094a34d476389451ac335847fc4e2b98122c747834d3397622e2c52589ef1726243c7cb8f2d1ec23a2448887731d2239e44b48f031a6541fe76885a70ba60c0483f4bdd810225147444ce39ac233ac6d04ee19a262e046448cb69acf2f8464c4e619a26398487550cd970e39d2730d0cd1cc140c64f79030a19b)) (q (ReplayFast.packedGroup 6 0x16a466c8bed1b421b446798fdd207936866758b351b42331285ed0bd19b22fb481e86d11fba33ca85ecceb16662cb459a8cc520de34842d48cd919aa2fb461d903d06ce0a5c2e1819b201e2ed485e84cd07722d646798b8f178a0044696841d18a6315c0c38f0ca17b364c81e8ab31b46408c6708fe09e1b19146fb503188123cea6d0cc1d033636848074f7b8b523484660903d12ce32e462f8ab3189a2a2c6ad90c51ef52fb632d8ceb17da2cd465f8fc3198a345c81e8d9d16662cb479d8a612062310c39284091e1a41ba818cceb1f8632fc2db90311e72345c79d8ad517da2cd46628b33165a2b945718ab3217a2c0c5828b0101822a9458c8daf1a32397c2eb87e50212098c04686c105da36fc7108f7d0b5e38642118c6d1b9e30745488bf1207a0a5c6ce8e5b16662cb45458ce51b7634145ac868f1f8d2fc67258e41180e388c5f88fae9efb364c81e814d156e2ad45598ea916d20bdc71c8e1918320c6c3358cc1198e33847208f7d1b361d1c1428e3116e936be58c8a5517da2adc55a8daf17da295458c90a70af2367476d8aa515aa273428e855d02e62c645598dbf064a39046038faf17e21bf47118a911b9d36be78c8daf01660c4c6ff50bda17a3f0c65f8d171e762b5472f8b191ba142f658c8a5515aa2fb46e885791d4a31cc6058c929e1b2f0c7c68d8313923c3276dcd5517d1429e7528c731bff302c6494e5f956e2ad472f5031997e3f0c68b8f3b15aa2adc55a90310e4a2c646ff8ceb15c62b8465f8fc31a2e3cec81887251a32165c7248c4d011a2b540cd8c1d16662cb459a8cc5214e41bc5e18a6117da40f41b38d9d1cb62b945818b051602388476d82d717723e3470a8e2d139218bc5ac8dba9db733ac6c98aa515aa2cd46628c5f166e2adc55a8edb201e368467090bd186d3b6e56a8c5f166e2cd455b8ab5198242f466f4dff9ba2397e17388751dfa33fc72f50bd983219ac65089db192e42f45b45031997e3f0c56a8d171e76429c5f68d9d156e2ad48188ceb14c22cd4662903d16662cb45718ae119b2368c67988f51fbe310c3cd8dff20dd40c62d48d21198230644ed8c9716d235545f450a795c62b842048dff8fba39242cb821b1946335c7278b011ac93c366798c8c9443300c5b34ce5971e00446724ce3a07a2ccc59688cf19a2417a672cbc5109233927fecc051aad346655b8ab519de2f3472fc5af1d2b0b5470c4bed97da3a545528e5f15ce2b94570865b16322fa46148cc91a321ea25f4cceb16662cb459a8cc520de2f0c81e8be918862ce25f4cceb1632196c56a8b33165a2cd465f8fc3198a41bc5e18aa51a2e3cec81e8cb918be2fa456a8bc3197e3f0c68b8f3b207a317c1738ca921462ce46d182d70b52348466f87f3047632825f4cdd1160a2ce43cd82d71b4616a46908cdf1ae62f5c11d8ca10d8631d486f8ead183a2b5c6d08d5a97db33ac5528cbf1f86345c79d8b35198a2b945708ab3189630442048ad50cb62c645f68b190cb62b542048ab310c211e40878ca31dee3cac6df8faf050a1f746038e4097db38945f28bed17d22f4c8058a8b0fba3ea40848e4095fb366457e8e0e941b408c7f04e9599d632fc7e18d171e76397c59a8cc516662cb45728ae1156e2ad47548b69179a15e428e8e3910c230646648cc1185234842d48da3214641bc6088e2517ca3ebe2048ad50cb62c647d78e28a14740f45e1879b1671364635b814d147a18e47b38b9d17363e3451a8e749b07069459c4a07810240026d0d03d12ce2ccc5968a3f21ad324e5738ae1154a1ea272fc4ab15ca2b8455b8ab51cbe16bc1518c929cbf2f3443082a3199130666308ab320e140f66758b3516662cb469a8cc499273f0c68b8cbf209a0b5479d504d95ca2b848268cc896e72c5c7294fc98d82383a65dcf171a1a32ec664502798c2293c65b8f469b0336a467485b69fab3ce45778b50a0af415c6898fd499d70ed46758aed1b02409c7e18f3b1a2d33ae6c090271f8633ac68b4da7956635347f14d7f9a9a26b26c0cd811afe396c6d38d6b9f9235aa55dcedd0d09423616a84c5211a062455d4a4f991233646ad4e1f9c3e228470c508797f232ca635c9f1171640aa7f4c2ad047e3fa2842ca63210940ee2738da51ab22c9c81d4ccd9ab22f146298da5083a2b7a5e4cbc915bd3f1e2ac88ff189a3f1c5454fcb865637ca828cc1120153f1e6688e051f8e314a524ca491b6e41447b54b5b9766259c51f8db51e86323c4878a231b6e417a808cba9202142864bd8eac93c71de469a4a15976a36dc7b580271a5d2df63068b7ca1bb291c4f78b8b07ce4372657ca4708a632ba86ed0dd1ce943865de8b8713de2e4c4ec8a4721c228544f14fc38ca20f0c66a8fc3166642845ad8fcb19b216a46908d73199a31ac7e18b3321422d6c32883c319aa33642d48d211982280c8439037149e32447e58b7319be08047e784671926344c6c08b2f166240f460c8c8ca07b2e1c4f7903d1da2397c2e98da096e73f0c5b98b3321422d6c32883c319aa33642d48d21198233345019087149e32446358a07140a30741008d831f9d31ae8508fc30ca20f0c66a8b3316b6280c66c85a9210e293c6488c9318d6356a527cfc3166642845ad86510786335466c85a91a423f2c6b98a41199a19441e18cd51f862ccc8508b5b19b216a46908cc11406) (ReplayFast.packedGroup 6 0x2ad474a8e5116022c0c6b286c119de2f340b08e189d2b2adc55a82e710ea3bf467f81611d293f6e5db903d029a3d9c52d89ef181542f66758b35198a2ccc59690bd20de3f6c8258d4d17362acc5db8a07198234842d48cd91aaa41ac09a905519e5355666c8bed207a32444f38e75039233cc2c286b71b45281e5f68fc3207a36745598c19140e3f84648813513ce355473a504b99d6364c5998b2d166a331485e906f18be337c6638d210b52336481e8ab3214e3f84825903f2079412e67985852046368a853ccd9207a04d47ee8cf2a0ab3f7481e4fdb99d62ccc5968b35198a42f48378fdb20aa35345f68ce31832330469085a919b240f45598fdd19e6161409a8da3204641aa82acceb1b263f6c5998b2d166a32fc7e18cc5217a41bc61d8bed207a033c2db8c5f19be331c6908c190b52324466c8fdf1e72231c82a8da30b0a429a671d03d029a32445228f66a0ab14546f94fdb9b263f6c6758b33165a2cd465f8fc3198a42f483785b720aa3ce424a86391b4616a46908cc119c53f6e6638ce2a0ab33ac6c98d4d16662cb459a8cc5217a41bc5f6903d04462acc82a8ce319d6364c5998b2d166a331485e906f207a33046638d210b52336452d86391b46161467989e71fb541566488c191982331c69085a919b2335431c8da30b0a192c33c8cf320d62d645c790b92165338e6758b33165a2cd47e18cc5217a41bc81e8c5f1566338c52d863920a9338e66f8d210b5233647ee8cf30b0a04d4506ca0d1b4542f66c98c3b17da3f0c81e8297197e16dc55990bd1a4216a466c8ce317362ee45dd8cc71fc2306464889e720963ce46728cf310fe40ac6d14ce39b2630ec85e8d210b52338c6758c3b166a3a946624ce3998e2f0c6758bed183232444f38cbf19b2335461d8b351f86331481e8367052e16dc5998b2d15663f7c79c8ce519a2338c6798c531c5a37dc62b8a5b0c8a43345ac816f1fc12b465998b2d119e267c82f50d9977240f40a682d71ecd412e4f38cd9207a1ec41058da3209633ca5f4ca4113ce40f43738de89fbf336481e8fdf207a2acc8118fdd1fc2082c6794fdf9b460ee4853d03f19e542f66758b35198a317c7528cde97db33ac59a8cc518be2ccc5968bed187642f4853906f1fbe2cd465f8fc3214e2b5455b90bd198230644ed8ab5192e2da45f68b371566324c5f490d91a1232a408482e716322b645688e4b02f2390286ccbe9197e3f0c59a8c93156e42f46608c1913b62ad464b8b6904762b5459b8c9919422f845498aa521b13f7e66f8ea5977240f41b38b33165a2f0c16b8e2d1bf229dc62b8c5314e60dcc7c64e4b886208ec56a8b33165a17945108d0919520bb41738dbf04e6392a5f4ccbf1f862fa4649cd1704be3cea5f4cb19197e3f0c85e8cc1156e30644ed8ab5192e2da411d8ad51a2e3cec3f98ca10d8631cc8538ab7217a330460c89db156a325c5b4865b17d230a46494a07987640f41118cbf0b6e2acc24a864b1e723f845c38bb71c06358c50350a79f8642f46608bed207a429c7528a2d06e62ce482a8ba12055429e6758cbf1f86345c79d8a55166a2adc85e8cc11832276c55a8c9716d22fb46628c5f0cb6429c31c8fdf19bd429e52d8fc3217a330482a8bec9fbf2c642048c4b15aa08ec3f98fdf19421b0c6848ca9214e042417386d1026a364282ac9ef207a36745599055187640f414b8cbf0b6e2acc4f78c0b1fc20bc409a8f391b4233ca82acc0b191a192c7f04c0b970e39d2752cceb197e345c79d8ad5156e330460c89db156a325c5b48b35198a40f46ce8c5f1d4a27bc530837316a53a9666f823b180a1fcc7a786c31a1232a463a8ea518e6042417380151fbe302c6758cbf1a2e3cec2048c4b166a331436881351b21302e6aa8c0b17962ce2605ca55187640f40678d9d1aaa33cc6058c8d20aa30cc6f9505595ce2b8463f814320a93f7e11d8ad50fe630147a78ca905ce34240848409189612543258d9195aa2acc32d8b191b7e2a2c7204a5d9796297440d81151f1942f66758d210b522fb459a8cbf1f8633142db8b33165a2adc55a90bd1e3202cc32d8b191926364479c8fdf0da2428c8374fdf9f8632fc2db8d911e72196c55a8ab7217a3c640598b1919263aa42bc8d210b5233645f6903d19e630a456a8a611fbe310c0bc8dbe9b2333ac55a8ab7217a3c64059865b1632324c5b48e391d5215e456a8d210b5233645f68c3b166a33145998b2d1b2233ac6a68d931632306469085a919b230ec59a8fc3198a345c81e8b33165a2acc62590311b7e3134545900f1fd22dac679813520d62d6c6704d91a0de338c8518cf3183a2daa851cc2917da05548518da296d7353481e88ff16662cb45598493210a2dac6298c8f18ae3fd47a150bd8cb6364c65f8d210b5233645f68c3b1f8640f414b85b7156642f479c8d91194e36846798585026a368c8118ce11fc136466c98fc3197e16dc85e8f3915aa34842d48cd917da30ec68b903d052e2acc5528b19194e40c46d08cf30b0a04d46d190231b223f846638bd7180a32646848c750212437c7208ad71cd136861b98b8f09262f2c6964ca799d62cd4662903d052e2ccc596906f19ca33cc6758b33165a2cd465f8fc3198a41bc58c8d17207a2f0c1b98b391e762fa462182a30b5e0b546498ca71ba540c665f9030a17b34842d490bd1a42))))) (q (q (q (ReplayFast.packedGroup 6 0x42d2671cd4d19c62adc6d38ab517da36744ed8d8b16d2336481e8fdd19e627bc6488ae515c22acc1b98e75170e41ac6018e2519c62cdc59a8d091aae29547944e2590c20a8c6644ac39b4614548158ba115813a966a68cd9207a2fb46ce8fdd19e627bc55b8da7156a276c6c58b691922338c5598ea51586353460289ef17ae40f45728ae1156a2acc811902b20d62e445cc88ab026a3e847124ac39b462b0c4268585098a30145728ae117a643cc7d58a971e022182561d06b170e0dcc73a4f019a123d327d0c86108f234246658e23152e199c6408fa115863c027e4cd091f91367660e8cbf1f8616dc6ce8f39192e40f437389eb118e37a25aacb191c99325e6c98c97148233826cecc971982338c65f8fc31b3a2d5451c8a47201e324c58c87c717fa36fc78c887496ab33ac6ce8c1d192e33046718b35198a40f44b38b33165a2d546718acf1b3a30745fe8f1910ea3f7c56c8da296ab403c86b8c051e32086c5aa8ae315c2257c24a8e4896ab3f7c6d14e2b963238aa7efc257207a1b9c4f58de89e3332fc7e18ce319262b3c55b8ab518ea326478c4d9d99d6307464b8cc1166a331481e896716662cb44c187dd1b3a403a64bcc1d192d42ee55990ba992f33ac65f8ab3192e30ec7e185b71fbe3ce44638b551fc2279c66c8cd5166a331481e88ff0dce2ccc59690a71fba37a46ee906f19e631dc568816f16ca38145ac844b19ed2d5681e8ab321a62d548004c97997e3f0c6718c93159e2adc60c89db156a325c5b4903d156640fc66c903d15ca2b843618c671a820fa46648fdd19e535067e18cbf0b6e35046758ca905ce34242cb8b35197e3f0c58c8ce319262b3c662903d0dce317c55987c71b7e1f746aa90751ae5350679c88c719520b9c21186c3166a2c646718c93159e2adc60c89db156a325c5b48cd9207a1b9c59b8ab31a8237446d18c6b1bba3f745b28cf319ee36e424080c1169540fe64c903f18061314506503f997e3f0c6718c93159e2adc60c89db156a325c4f38b6919b240f45598a2119423f8454d9023219a40fc6d18c2919e605248264ce39b2633ac5998b2d166a3f0c6628ce320de317c86c8cdf1a4216a466c8cc718322fb464889e7217a345c8188e411d2a28e4523900f163230045458ea520153a566c990d9198e306465f8c5f19be34842d48bed19223f0c2db8e951b2633ac7208fc31a2e2ccc5968b35198a338c8378c5f21b2337c69085a919b240c455b8cc71832276c55a8c9717da32444f38b69217a3a948288d83207a1c5c1298c6719fe392c8608a8e9b07360c65f8ae715c6044c61880c11e75360e0828b4a9d2b368c28a90511d2a1fbc79c4e419b2643646638c1917da324461990511b2633ac5998b2d166a3314671906f21b2331c60c8bed1922279c62f8cdf1a4216a466c90bd207a291c807814918022a2c6d1902b1c822e846c1505193ce40f43738c1d1bd1355681e896716662cb45718ae11a3a355274ac9e7207a259c3738ab3219a39d47f08b9b17162d9467b8caf11c2403a671d0d918be337c69085a9207a2f0c67181491b2632fc7e18d171e7643646638c1918be337c69085a919b22fb464890bd15ca2b8474a80b319fe34348288c2903923dea74acd9319d632fc7e18d171e7643646638c1918962fb464889e718be337c69085a919b242f459a8cc5207a0a5c4b385b716662cb455983730e4a43347f08e951b1a0a8c6798ce51e7223846aa4d8d9b262c644f3903d0dce317c6c68ac51ba2030461b8b4b183a378a671cda30f36360a828cab71832276c55a8c9716d20b544f3903d15661c948668e1902c23f826aad00f183a367652390d6a1b333ac59a8cc516662cb486c90bd06e6367286cd06f207a43645178e0997860b5c1b98f8c9ef7332467950f3980e2b945708bd321e63eaa6cecceb1b3a312c59a8cbf1f8633142db83250fba3ce47bd8cd913de2fb481e8ab31cea3a9472584791dee38226b8ca3d1ae141564f7902b1742360a6cecbed197e3f0c68b8d9d20aa32444f38d5520a2301c6718c431c8232348258f3a99c7414460390551aaa2fb464889e7148a3f0c68b903d1b3a2b945708ce317362ec473a8c2903923cac6038fc3207a1b9c65f85b718be32dc6c88b37166a2b945708fda9b2333cc5278c1d11c237a44638f389e5732346798c111992043c79590311c1d3906621903d1d4a383c28e8c671c96296c73a4e4b95ca2b845c88b8f1c4a33ca752d03d182233cc5c781c91ce9414682a905117da32444f3903d176e433452d8ce2a0a335545f68c9113ce40f459b8b3515ca2b845598fe1198234842d48cd91b4641444f3903d1d4a2e6c52d8e749d4b35346218ab31fc233044f3903d12ce1b9c5728ae114b639d45c88b8b171e2d8c6798f4318223eac657810f201e3cac6008e0ea0a3338c5d28b9b1cea30a40e48cf31fb73044664810f1e56383c57e869315f135565f68c9113ce40f431c8ce317361adc73a50559a9a3f0c81e8ab31832330469085a919b241546a68c1919822acc6aa8d210b5233647e18d17207a2e1c7ed8a2d1472290c73a900f002240c458c8149180241446794d559aaa41aa82acda320aa33cc7528c11197e345c5728ae1180e2f4c712810f1e562bf479d4ea5a04641aa6aacfc31a2e32fc818904b1e75281e6078b152015412e0a48b19156e) (q (ReplayFast.packedGroup 6 0x276c76e4ab59f8627e40a68b5719d6223c6978d9d217233146a683c3217627646c284e71e1e2ef47c48a63156a396c55b8fc3156a396c0a68b5719d6223c6978cc51a9a0f0c66a90bb028e3b0476a8ae115ca43dc79c84950da232346dd88f5171e3f5a572ca6b1f8605345ab8ceb111e34bc55a8e5b15c22b9461d89f9198a35341e18cd519b216a46908cc1217636143c18f0f179236ec36885851e7232341fe86491bda08fc7ff4ab7a07635646668bb5178236ec55b8adf1e7230f43b980831aae38942688f8e9c4b3f0c0a68b5719d633146a683c31cb636ec85d8f391aae389466a8f35112601446468e3d11220a8c61c862f1976385443a8c43029a2d5c6ce8d85172a3a4451c8b191a4e36fa6abce25029a2d5c6758cc51a9a0f0c66a8d9d1e6a224c6c28e2d19d2310c3cd8b95191a3a440a482a31632349c51c8dbf10ea2cde67f8cbb08fe385a712c14d16ae33ac6628d4d0786335479a889318760ee4716879b19192b967e1814d198a2d5c85d8ceb1a9a0f0c6ce8f0f05e204d479c8dbb20922f22570ca6b029a2d5c6758cc51a9a0f0c66a8cd90b5234845708c611ae63d1a570ca6b029a2d5c6758cc51a9a0f0c66a8cd90b5234844f7814d19d6223c6978a631b0a27647c48147177a2b8451c8b931b0d2b864fc8ae114d62b940a68b5719c627e47c581e11b3a31743bc8b1919d6223c6978a631b0a27647c48b2f198a2ef45c98e91148e324432d908b140e42d475886c295c33ad46b98f4695cb338c6a34f8b980e30144faceb519be3d1a55aca6b1a2643aa4fcc14d19d6223c69789f9178e0534675888f1a5e361455a8b850bce27c47444ab5829a36143df8bb319d6223c4ec8147177a2ad47b08a2b13ea3b745c3814713ea3cd42e98ecd212e3e2a4fcc14d13b233ac79a8843121e276c73e49f593ea27e47664ab5977a051c5d98da7029a27646758f35111e27e47c581e91db9369e5c98b871d992ade531814d16ae367478790490c923a8285ac409195d2bf61218c0d180e0bc457e5053998a2d5c5748ce8998b2d5c6ce8b2b166234d2671cce313b2290c512814d1b0a33ac4478bbd1f1227bc7488a631a5e2ec45218d850f7e30746db4a5f97163b32671c14d16ae33ac6718d9d2172139c62989db13b23cd46c28a5f14ea33146c287bf183a414a662ce7d171627b460e8e8894bf2f1c52f89db13b22ec45218d850f7e05346758f351ec63a7c42985e71cf936766ce8cc4a1732c9c5948c5d1989338e5d88a431b0a1efc60e8db69b3b2bcc5778ce895871c9426287f3159e2b64752cc8519412cb6040906897d3299c6688b571a99294e5268a5309913cee59a8aa394ce29a482f4ffb962e05b45698dbe98e71b0400682ff18022b4c7ad8e11157e1e2c7ac4ea79d4e31cc58887a897cb29ac5f28aa719323aa268bcd1715da2bbc7fd8b4d1f8235325c6c737171a34b2617cc3719be3ecc8074f91865e030472850a99aca383c2378be52151323e5018a05191d2f666cd8c9ea08b28148224fd794ce3f5a846c7f3159642327cbca3d176e3e5a575cbd915d5363e60b8c471b1d3fe652389eb1ff12b065e181a51581416e51f905a97bb27c45c28bdca117300c566908a944f289c7c84f9d93f23e727c9caab1f252c465888aa3185d30d65288c3499d3345c6748f3aa17733a42db4da98e0e36a2503c4f1140d4256569909498cb2b34632502583d24092840c6b7210140364f7900c9adb29046b64c5f8b66317a6edc9eb1bb5378e4f58de295b32b3c56c4c9b94c6326a77ac3e71de9404651f9010979310745e450558c724152866c9e7219931564f88c549a531c1c6944ff194863fc2599cb1914d6192c5978b31195e2d0452a8d4e96831de40ff81ad1ca22d046b24caf8ef225342ad8e51194a35925bbc7011d0141c68388c60a02b30642db901516a2316c5768ce8997f32e45c08d2119bd32e64fe8d2119be350a68bcd171f8729ac7e14d93979e2d9a6bfc54b1b013ece5da81871929417620e905c9f3f289c7cf5077976a3d8a6c0c97714413a365ca8e8c991f3d0c647506d9a761de4383906c9c1329847044da9981a2c5c8054b35966a36a480a8b5115da41dc6c04d4d966a36027f1cd4d1fc52d3e59a8a05055a2d3a835cd4d20d5406e59a8651169e406c79c4ceb9f6633aa75ccd7f1d712ae659a8ab89cc72cd47314f439a9a3d0a663cd93198d39c659a8e709ce72cd47394eb3966a3aca733cb351ccd35d66bf8d749d572cd47554c19966a36a27a2cd7f1e8930de6c98c3699c3364c6704cc5998a33aa5f6cb3509b540ae4f7902aa07b2ec45218f66956705b469a506599d62a2c6624b35966a30748324add93922b7259acb350b5234846608ab3207a2fb460c8c91197232fc6ad90c3148e279c3738de916ee2e6c4df8e7496ef2fb459a85a91a42330460c8c91197232fc6ad8a471566430c4f3903d12ce1b9c6578b7698bf291c4f386e7219a26fc6f44cbf966a16a46908cc118322fb46488cbf1f8616dc62f8b3311c23ce485d88c717d235ca599cb350b5234846608c1917da32444f3903d15663f841b990cc966b33ac4f78b35198a40f45998b2d1d4a41bc5618ceb1a9a2ccc5968b35197e3f0c6628ea520de336481e8bed1b3a3f746798c9119aa088c2db8ab319c60ee443f85bb1e7241ac5ac90b9170e) (ReplayFast.packedGroup 6 0x29ac80f4efd94d63bf279ccf391f8533665358cd89cdb29ac7364d4f94d6353a758ca6b1d613ca65358f2895f329ac57c4bcd94d62f326d1ca6b1b453aa65358ea89a2729ac6894cb594d632d2571d05f0786192c09a8d109fbf32dc7e48fe49e332c747ca4c93991232dc67a4c979f263aba780c63919752a5e37e8c909f5733145ab872519d143ce3608e28975329ac82f83c319aa33642d48bb3175243f687e8eb493c72d5c4f18d9c9f4329ac82f83c319aa33642d48d2118c2438c7a38c8d0c72337a65dcd2f17623d9a61cc243206538f665b8e259f923f926abc089119e2f0c7164ae5976e28f47b34ae1998a2d5c4698ce8a0132a9c5558eae94bf29ac82f83c319aa33642d48d2119823d247f08eb71f9128ae1f38ce29e3729ac787905f0786335466c85a91a423304534500b84be33a2827cce917bb156c69a4d0b94d6417c1e18cd519b216a46908cc11e92395c6488a6921ee4106558904116d1327615690629b3f29ac6cf8c9d21c6342a787ca6b15622abc77e49e38e0e278a559cb571b3a022c5594f038e0233d255acd2f2079417e662905e9af32e2c11f90689d43185c776505f96ae33ac6a650d39e8e33d46308eb521a632426c2ccdf1b0a2e0266dca6b198e2cac8098cbf1a9a336c2d44c59891e3f927eccfd91f8529a68388c9094cf1a945338a6918b22ca4597905e94f71a945a88c1918b22ca45978f3aa1ef2abc661ccc320e128565378f3596ae34d46ce4b7394d61f1c58c8b2b165222cc2268f8119463ca46df8afb16e5361666f8cb91e8e2ac45578c611a15338e7da8b6519ee3f265588aaf1a15400624790009d2329945958af318b53e267c48e909a5f29ac7e18c1d029a2d5c6ce8d2f14de34d47e48b1d19d633146a683c319aa33642d48d2119c642ec6c287bf111e3cd450a8c4d21ee40ec53d8f39181a113475087c71f2a35e42bc8ab4942b3f0c79a8c1d029a2d5c6ce8d2f14de34d458e8ceb198a42ec6c287bf09ce051c4478bbd142a3f0c79a8c1d1a5e05346628b57217636143df8f031e1e3ce45ee8ba51736413c535814d16ae36745378d350e0e303458e8b29198a28e480585b51a523e142bc851d14aa39347088b011e35402e51c8a2d029a2d5c6ce8a6f1a6a1c1c6068d850f0636fc6d4857918763e5461e8ff51d122ada827cf6908ca2adc4f8904e97bb29ac7e1814d198a2d5c85d8f0f1e7236746978a6f1a6a1c1c6068f35183a2c746758d4d0786335466c85a91a42338c6c287830f7e3dac7b68a3908ca29fc55b8bdd128a3e2c6fd8deb187630cc8054a159ab22ed450a8f6d145628b451c84650aaa2adc7ce8a5f128a2e2c7444a5f9e72113445987c71b7e15e47ca8ba714bd413e4a28e849e1f29ac0a68b571b3a34bc5378d350e0e3cd460e8fc9163a33ac6628d4d0786335466c85a91a42338c6c287bf089a3a843e38d29176615e47b58ab5947236fa79acc1d029a2d5c6ce8d2f1e6a224c6c287bf09ce310c76a903b1ab22ed47b68a7d178638524fccacf1a8d3a867c58c0d163a090c22690330a3a383c1788eb51ae63d1a7e4cfc314d605345ab8ce309ce36746978d850f7e3ecc6ac8ceb198a35341e18cd519b216a46908fc9156e36d47c58cc11d423b5485d888f21ee3ce46268a6f1a6a30347a489f91f8605345ab8d9d1a5e29bc69a8ea1162e331485d888f19d643dc79c8c4d09ce36143df8fb31ab2303428e844d1f2927e670782f116c527a66608f4916c53f267e18a6b029a139c5ab8d9d1a5e36143df8fb31ab23a8476a8a6f1a6a2c5c66290bb111e33ac87b8f39189a30340808a3f1652338c7818c1d1b6e35e45d28b9b1f9227a47428c3d20663e042bc851d141e38445808a551e513f26535814d1daa2d5c6758cc51a9a0f0c66a8cd90b5234846608fc915622abc43b8e3999823d2475b8eb5192238e47a38ad50ea22da466f9079a0f23262750cd2f1b0a1efc0808a3f183a3da27e4ccb920e23f8464882f11f92422a697c14d19d6223c6978ea113f22ad46c287bf029a33ac4478d2f1d4229d460e906293f3179c55b4ea1983a29ac0a68b5719d63a8455b89f9198a35341e18cd519b216a46908cc11e922d8c5358fc3029a33145ab90bb111e33ac6c287bf156a418c87b8f391e1e3b546ce8c5d1416338c4fc8d4d0786335466c85a91a423e2c5a04a079e8e31846484b4194d60bc43bc8b2f16321f1c85a8b41197e353c5678a069d433f0c7878ab5147e27e40a68b5719d6223c6978d9d18ba338c66290bb1b0a3cd47508fc3029a2d5c6628f0f1b3a317485d823f1e720ae4674855b081225348278fc314d605345ab8d9d18ba3c3c66290bb047e3ce415c83e719c627e46758d4d0786335466c85a91a423e2c6608f4905ce15e443a8ca919ae35941788eb71fc24024648901f19be2b5464c504f9632283a750ced51d423ce4824904f173a2e6c74e8a351d113b566628b57081233a2750ca6b029a2d5c6758cc51a9a0f0c66a8cd90b52348458c8a3119d143f687e8f46946329ac15c8f8b1982156c4a68a0f05ce15e443a8ca919ae35941788eb51fc23d1c80f8cdf1d9b2b3c64c4a0f8f8e3942787cab5147e05345ab8ceb111e34bc6ce8d850f7e139c7878147177a40ec6ac9011176a2f0450a8f9d1ec6285c55b8a0f14223b345188ea0956f053467589d9111e))) (q (q (ReplayFast.packedGroup 6 0x33a45ca8bc31cf627bc1b98d871f32310c752884319da369c7ce893f0a222d7401e8de10dee33e471f84c89d4b2c5c604905f0786335466c85a9197e2d5c6ce8d2720be0f0c66a8acf0fe63a946468b971f3e322a73dccc516ae2f0c6748b171b3a349c82f83c319aa33642d48d211b3e361472d8c8d159e097c4af8dbf0af235546dd89c9171e39ea7e8d0b918ba3b3c7e88ccd178229f44f78c3d060235dc8718b571b3a349c82f83c319aa396c6468dbb1f56257c1dc8c3f0152348c3a1886f204231c47274c3f8772214c5da8cfd177a257c7d58b571b3a349c6628ce906e625347cc82d7187e393c16a8875194633fc2cb8e191c922a345a18f1ca1c7344c8718c89196e075c86a8c591921284e83b8cfd13b233ac7658a131e0a3b22727ce4f158e394268dcad919a6346a61fc95f1f5627f4782813f16ae3674693905f0786335466c85a91a4233047a48d85159e2b641738ca31952165c6c08e4916c6307461f8da71d1614447ce4f09976a28fc69782d71ecd3a96567895f098a3a946df4e7b9d7e3b0469684eb186a3952518cb1716ae36746938aab144b2b3c5b94ec993e22e2c60e8e849427284c18089f106e62e0a83bc4e716ae36746ac8bb519fa28fc4ec8ceb20ee3ecc7b588531d9e3b2c5318bc114223b227c1ccfd13b233ac8318f831d952b865708f1515fa1b040038d0921163c6a878d0f114e3417c1e18b571b3a139c5d38c11181a36ec629841d1d9143c66028f15092a383c360800721e2342478d866b159a2d9a78acb571b3a0ae41218d3495fb33145ab8afd19d133f667e89e31daa2d5c78a89db147e34bc5de8d9d13b233ac2738a71144a2ec4518810110a642e473d8c5313de298c78489691ec928c65388bb1094a28fc60e8f6099fb2d5c2528a3f1b3a139c6ac903b176a30747b550fda0be0f0c66a8cd90b52301c5fd90fc94e329c482f83c319aa33642d48d2119823c544ed84a513b233ac67e8db519ea338c73e8cb719be3b446448c9f17ee2b3c64c8d13195232341738ad899fb2d5c82f83c319aa33642d48d2119823c544c78a3f1b3a307467e8a311d2e04044298c5d19ea338c87a8cb719be32246018d131cba323274bca31198a2d5c85d8c1d1d2e3ce478a84a5147e417c1e18cd519b216a46908cc11ec241dc5d290c919ea338c66f8acf1932342467486c115f943261788b571b3a282c864905f0786335466c85a9198a2d02864cd35181a2c5c70790c90a3928c678a905f0786335466c85a91a4233047a48b6299fb33145ab90bb183a3a5c79c8f1519f92ea62f28a6899fb417c1e18cd519b216a46908cc11f6a3ffc2f28c909d2f2d5c78a89db094a28fc6ce89d919d6412464e8f6b1ed228245ce81011d2d41de5ab8d9d09ce356481d907694e3129460e90b09e2b129478a8c1d21613c5678a8a3f14e22d5c6ce8f15207633f48248c4b0b7a129451f8d2f176230746db8f61189e298c2f38f65144a27c451f8bbd12d23c245c58e8494e330745ab8d9d2076331485d90491e7231345388ce9174a2ecc76a8b5720be0f0c66a8cd90b5234846ce8ba9158e2b3c5188f4b1a6a113464f8c0d20661e2c28e8e1097532ecc5d2905f0786335466c85a91a4233045d4905f0786335466c85a915fa1b046848ac9211632647768d0a959321dc65c4ba99752297c7f08eb507461e2c0358f4719be33741b28d091a7a1b0471a8bdf1c2129c65ab8d9d207633f48248c4b13e216f42528bbd1b6e313c2f38a7115912bf61788b571b3a2bf45ee8d6495932e4c5c58e831d123e745d14f15894a30747c14fa795be3e9c78a4a0799be281a7c1ca3f16ae36742738f6b1ed2326c08090b918a536266758945047e40a253ecb570a2a139c6ce8e152172314c5e08a630f36379265dca431975370e2738b571b3a385485c8c531782298c3cd899f0c92379474e4e158f36385481f86e49c2b2d5c66290bb1c2a2f0c3cd861b14c206947cc832b1b85385679c8e1514fa1e6c5e18d8914ed29f682f83c319aa33641f68d411ab6293c4ff8cb710ee3f9270acbc316ae1e6c6258d9d20762ed470a8a7d14c206947cc84a5183a3db2555c33d159e36fa840cd5b13fd42be50a879b16ae417c1e18cd5198a42ec5308bc3034a3e642528fb3215e27bc840861b07da3ce4555879b1f052aae7a58d41149d2fce66e8f9f8d860d9465482e71f3d42be85c879b215e1e6c81f86e4a15f36245e18a769b1314544f7879b14c236227cfc25f159e2f5c6df8f9f215d40fe530903e9fbf417c1e18cd5149e409c7ef4a779c5a29dc6fc4f8396ae331485d861b1e72116c1f690b920be0f0c66a8f831d6a3d1c65b8d41149e3ecc81f84a49f072b3c5eb8b571b3a349c58b8c031f06396c43b90569f07302482f83c31b76304c41f8bd31f023e0c7c28bf3155621dc55c8aa1153a2b226aacc13107e3e526a0d05f0786335466c85a91a4233046a04bf5a0be0f0c66a8cd90b522ffc5fa90fc9a8323843d68fe0a07f2f0c0d28f9895a32f0c1b98f9898ef37b44a28cf4a14f276467580ed214d377682f83c319aa30046028a4f1e95429e0408edca1e31b046848cc516ae3ff46744fd58af635a27e1cfd51f8529ae53590f0a0af29ac82b502794d6409a527ca6b149d2f6e5358bda97c729ac5f150e394d6438a877ca6b21dd2e5e5358b96a03f) (ReplayFast.packedGroup 6 0x293c83c8cb7210d41de6c489ef20be0f0c66a8a4f196e29044638f031bd1411682f83c3210d3c467d5905f0786335466c85a91a4228c466f8fd4a10f10c40338c911a463c0c6f14a3195a6360465482e715b12b9664489ff196e3f526abcbbb1aad2fce5ab8b17181236246628d131b3e32d45698ab317e53b1e0a38b57162e30246c48d9d198a349c7638d131b3e32d45698ae517e6051c51e8bb91ecd2fce87c8ce90fe6097c5f94ae59a2632246c48cb517fa2ffc7a58ae513fd3b1e3728147217242bc6c4905f0786335466c8e5b191a3b1c5188ae51ae22fd46ad908713fd3b1e5ab90b9215e417c1e18cd5191a257c7d58e5b1b3a349c3908b171d8e41e47fd85791aaa2bc46dd4a3197ce2d5c4af8fab1b3a349c58b8d8920be0f0c66a8a31174a2d5c6ce8d27162e42e482f83c319aa33642d48d211ff62ff45ff857919be35547a38dbb1d6a0adc5e28a769463293c7a58a310af211347ca4af19a8230745dd8af0a0f3362482f83c319aa3f7c5278f4b159e41e2763c147147a2ee47b34cfd8f5a415a509c1811e99339e6468f4b1a26322250ccded143237f26c4cd8919ce284c67e89db13b233ac7638f1119ce2d5c6ce8a13209233f4675904514260ab44298a0b0132339c83b89e31daa2d5c6ce904920be0f0c66a8cd90b5234846608a151fea183458b8c3b1bd636546198ea3142630cc83b8a1514de278c76a8c4116ae417c1e18cc5188a393c674857910ea07fc6948cff19ae31bc7738d6508de2c1c6e48455063e30c482b8e171f753a8e7518c491aca1b046518dbf15aa29a2822cecf178e2b7a763cecb13e208fc5c58ec69b132d5c6ce8a13209233f44ed89d919d632746c48eca99cf41dc4f18ed516ae36745099049188233f461389db13b233ac2738c3d0c921f644a28c531d9e3b2c58b8c0d19ce34a4080860d14163274156904508e215e428e813f1876383c6b28c07189237646228e4d15aa382a83bcb571b3a284c8248cfd147e2ef44ed89d919d6139c6ac9077176a04fc7698ed91e2a3b2c42982ad13ae2e4c4f78f2f1b0e19243ec8ecf208a18343478f989b0f284c5ab8d9d2092139c6ac89db20ee2ed41568f2f13de2e4c4eb88531e22026409f8ed91da633f451f8bbd1ee23fd4306868f1f3329845e183731f32361c762862b173237641cd847716be3dbc5be4f7196ae36746758f709e5f3c4404c87bf1e5e2e1c0448e01208a287c3ec8dfa9ee342e47b88ece9e2b284c67e89f1128a08fc5c58ec69427276c5ab8d9d142633145ab90bb1e723c5478089f113fa33f451f905f0786335466c85a91b3a33ac2738ed51a962e2c7d88bb31a66243c7638c3d0bce43946298ecf0dbe15e43f8851d164e2c5c6068db71aca383c507830116022fec6028ed11a4a32e47a58573191239246de8d129f6333145ab90bb1e723ec467e8cc516ae42ec79c8f011a9634bc82f83c319aa33642d48d211f063e2c6cd90fc9f07396c7c18b8b1daa3c544f88e0f0a3a439460e8ec69f63344c82b887713fd284e81d8a12a1cb2d5c6ce84e7187a179c6948c529a971b4424a89f120be0f0c5c58d111d893c066628b5721763ce467e89db20be36744ec8ceb1d96282c7808c4d2076352c4ec89db19fa33ac765811b13d63b54429905f0786335466c85a91a4243947d88f8b219227644ed8cfd19d63b2c82f83c319aa33642d48d2110a627ac08d8fb119823d245b14d4b9a9638e46838b971b6a3b441804e3994162d5c6ce903b1a963b54626905f0786335466c85a91a4233042738e3914162d5c6ce903b1a9629b469a8cbf1d862e5a65fca0b19fa417c1e18cd519b216a46908cc120ae29a465f8e5b0ea230147c18fd09c73314c6068e3914163b0c5cb4e399c7227a46da8bfb180a40924f4ce0f0d82328c5348cbf0ea228c2780c9d913b633f46758ecb10a633145ab90bb1e7228fc82f83c319aa33642d48d211426278c76a8f0121ca114c7b483011aee33b47c590c913d13c0678089d913b633f46758ecb10a6282c51f8bbd20be352c6838c1d1ed22e5c7cb908920ae30145678ed520be0f0c66a8b571b3a139c72d8c8d12be43c46d48a6318a53b0e5de8f971b693e0e75f8ec120be0f0c5ab8d9d09ce30446068dbb18a63f5e0088b8f1fad422682f83c319aa33642d48cbe972f417c1e18cd519b216a46908cc11fc1409651f8bbd20be0f0c66a8cd90b523e5c5c38f4b204a327a683c3c319aa30ec24a86d10fbe32346838dbb1b662e5c5c48817176636d442190889a97417c1e18cd519b216a46908cc10bca29a2780c9d913b633f46758ecb141628fc7808d4b1f063b0c76a89e313b2276c6758ecb14162d5c82f83c319aa33642d48d211b3a139c1808f111da23e2c5708a81150638e46298a63179229c46dd86d11c1e2ae40034ec39cb6415a7c1c9db183a3e0a71ccae115062a0482f83c319aa33642d48d211f163b544f18b171c722bf455c800695c3417c1e18cd519b216a46908d8515c2297a6a5c853147e27ac12b845321aa352c7b44fd19daa278c6628b571c1e1b046518e4f129a33a2509ca6120ee0c0478884e716ae36746ac8cc521763ce467e8ceb14263f444fe8cfd1d8629947848f371eea352467e4f37988e42bc50a885314160c0479b8d77027e3b4c5da8b57198a42ec79c8cfd1d7a3aec51f8bbd13b2)) (q (ReplayFast.packedGroup 6 0x33145ab90bb186637b479c895f191a1e6c28a83ed1be537b65e08a6313b619244cf80891d36429c6f64adf89ce2d5c6ce8d59215e314c5e08a6320be0f0c66a8cc521762b7c7638d8920be0f0c66a902d1e9635045274adf9e7219244cf8e9d15be29f40a48c8c95bf3b1c6c28b571b3a139c6ac90af1a6a362482f83c319aa33642d48d2115be3d1c65b8cdf149e2b3c68d9081156632646848ca9001a0b9c7ad8b471c9d2b7e2738b571b3a35648578c530c922f044cf8adf13de30745b28b8b1b8d37966628b5706e633a46f2894d1886393a763cadb028e139c5ab8d9d1d8e3562816cb571b3a139c6ac90af1a6a36246629081205a2534674502d96ae346c5678d9d1a4e396c56d898f1b0a27bc6c4905f0786335464c8ca905ce350472790272059420682f83c319aa33646018bfd210140b63a8902d1921346e6628b5720152b6e6c284e716ae36746ac90af18a6298c82f83c319aa33642d48d21198a42ec56d8f391a4e346c7eb8ad1170e27bc1b98ec495a33ad44ff8f471a26337c82f83c319aa33145ab8ce915a21e6c5618c8c9faf139c5ab8d9d1ab242bc6298a6305ae2b4275fcebf1d823f5a68dc4e716ae36746ac90af18a6298c68d82d715a1346e5ab84e71b3a356468d8b8f1fee1e6c81f4d1b93de352476285151fef2d5c6ce8cc52176139c6ac90af18a62b6c79c8d271b0a362482f83c319aa3fdc6748d1b1836350268dca4f196a3d2c646895f1a352b6e5318ada9b0b139c5ab8d9d1ab242bc6298a631b12417c1e18cd519b216a46908fdf1b0a2d5c6ce8d3509ce35646ae8ab315b22d5c6628d9d1a6a2acc7d58ae919d22ff45eb8ad315ae0b9c2bc8ca3195234ac77b8f0f0b2e33745b38d811eb613943358d7b16923e4c7068b1902923bfc54e83af17ca347473583b91bdd35766cf905f078633546468bfd15662b4c6628b57217633a44a6825f034a370c79c8b191c9a0b9c6548ef116ce066c6ae4d859b0a0b5c7638ad1028d3b1e16b8bb9147a3d9a6d5cd891fbe2acc5698ad71b3e396c82f83c319aa33642d48d2119823d6c5a48b470fd2307472682e703fe3bcc8178c6f20e2059c55282af1922372c6d58de31a4535764708bce95d32ff45698ae915b20b9c6548d2b1df233747ad88c11ab942be85c90af20be0f0c66a8ec705ae2fcc646905316ae33146748ec705ae31544c78c43162e2ca46048d8920be0f0c66a90bb1b3a29ac66d8b57198a33a462a898f1d8e0b5c6218d8920be0f0c66a8f1b1952304c5598bf49827304c5ab8cc519d22ca46c4905f0786335485d8fdf149e409c16a8f4b17c6289464890771e713c6e78d8ec718862acc5fa4f1b9fbe293c7a58acf098a355a66dd05f07863b1c16b8bf31cb636ec6628b5714b633a462a8cd519b216a46908cdb15662b4c62a87211d8e310c58b8bfd14622b0c52f8bbb056e3e7c66e8b67160a19ac72682e717123c6c82f83c319aa33642d48d211982380c6b18af499b7337c7a38c6119b632446d98fd51d6929ae7ef8a4f204e3d2c5eb8acf098a1fcc6508a6b0d863e7c6938f3920ee324463f8143144e3ab26d9cb8f17760adc6284cdb96ae04ac66d4c5193de1c844c789db13b233ac6768e771c0643be30b8edc95eb185c6714f9f962e30247cf4bf39b12344c65a8af517e5355e3f98ca098ab3b1c16b8c4316ae42e48578b291b12417c1e18cd5198a42ec7608c551e72233c6ab8bf31cb632348778cc516ae42ec7638d57217242bc82f83c319aa0b5c5f98c8d1566396c62a8f391d82310c5fa8ce51b7543be7ef8a4f204e32dc7a58ce51e8e2b3c64c90ef098a36ec65487e519d20b545f18c9118a230ec34780891b66429475a4d5796ae42e466290bb18aa3ce47608ec705ae310c857905f078633546ab8ab317fa3d2c6448d1319ca396c6468bf51b75355e5ab90b9198a42ec62a8f39119e3b0476382d7188642bc6c4905f078633547ef8a4f204e32d465b8f4b1cb632346728f47180636ec75a808918a232442188d5698a3362482f83c319aa293c65b89db13b233ac85f88c720ee314463b4d57898a2b3c58b8b29164e33148438ca106ca32a477482e717c6374416a81131ea9421e5498a8698ab3b1c16b8d8920be0f0c66a8c55210e417c1e18cd519b216a46908bfd17fe337c7a38eb5170e355a843ca4f196e3d2c7a38c03210e3ad262acb571b3a349c76382d7188642e48578b1713b6417c1e18cd519b216a46908cc113b233ac5f98e5b191a257c83c8ad31ff60b9c2bc8d2b1aaa3d6c0cd8dbb157e307462a8af114d23b2c2e989eb1482046c6bb8e3a9d8f29847634bf598262c5c0a486131ff6328c7c04ec795a23b1a843cb871aaf27bc1b98ec49d8f2d5c85c8d8920be0f0c66a8cd9198a42ec0a386e51d8e3ce46ab908717ea293c6ad89ff17f2300c6598d711e95421e5ab90b90dca331485d8ec71e72355c4c78147215e421c51e8bb91ecd2fd682f83c319aa33642d48d2117ea2ff45ff8d7113e9421e6c4905f0786335466c8bf3191a421c5598a4f1ab6409c65b89ff20ee32441008fe4a10f3eac6c4905f0786335466c85a91a4233047a4908718c2409c75b8f471462337a843cfab17e6396c58b8d8920be0f0c66a908716ae3eac58b8c0920be0f0c66a8cd90b5234846628ad31e223ad452f8f4719be32647cf8ce8a10f) (ReplayFast.packedGroup 6 0x28f466290bb15aa32442268b811e721c047764f278b6a36fa50ecd891a8232d46bd8ca320f228f485789e31daa417c1e18cd5143a2d5c662894d19d128767278149143a32326a0cb571b3a350469a8cc516ae42bc5698d7b1946278c76a8ce9129a2c647264d41a15e30046a08f271af535065698d7b194642bc4f18ed5163236fa6bdd079147a35ec5ab90af13c63b5482f83c319aa33642d48d211982331485d8d9d001a1b046a086c120f235ec8578d8920be0f0c66a8cd91866413c360800d16ae42bc4f18ed51b3a2b5c5698c011eb63fec69a8b47168a384458c816717de3984726504f9ab632d44ff8e5b180e413c61d8ae30c9604d46468dbb0c723f2a6a0cafd15ae2b4c6008d411eb63ce460e8abf1ad232dc7fd8d35168e2d144608e4f1c222c641738bef205e27cc5528a6917b2231c6ef8de895fb41e46bd8b57215e278c76a8d8920be0f0c66a8cd9198a42ec6ad8cb513fe396c6038afd209e3ce461d8ae30c9604d46468dbb0c720ff47e5cd491f9541e66bd8d8920be0f0c66a8cd90b5234846608f4920f237748138eb70af641c26eed0af1b122d5c4f1905f078633546628ddd1ff6293c7ef8f4b1f3e33a26eed0af1b1237745ab89e31daa367469a8ecd09ce2d5c6ce8c531af642bc6c4905f0786335466c8cc521763afc61d84e716ae367462981491af6276c82f83c319aa331485d89d919d62b946898e5b191a1f1c32d832f1e723244691864913d629046ed898f217e420c154900d15753afe6ad8cb513fe396c17881351e7236ec75f898f20ee196c6484ecda09e1b040038d09194634ac7ef8ad31d9a3d6a83cd0af13c63b5483c8d0919463f7c5698b191b7d41e68578d891bba278c76a907916ae36740068cb31a6a42bc6c48ddd0d82413c6bd89e31daa417c1e18cd519b216a46908ad31eb61fa45a38d691c9e337c1738ca919322d9c3bf8a5ea0f32c6483c4cb3a15e36246ee89e31daa2c5c7fd90789e4f2b4c8578b1713c63b546518f271c9a43ee6068b270b6a0cbc6948f550a3a2c047084ecd968e2d527efd0af1b12377476a905f078633547ef8a4f1d9a3d2a6bdcb57215e278c76a8d8920be0f0c66a8cd9198a35ec7ef8d5b21f632cc87c8b5721f62edc85789e31daa32cc58b8dbf1b1235ec5c3905f078633545278cb7204e3b1c72d8cc521762de46468b7f208a257c79c50f99bba43e464c8f9f19d143ee6c48d7b20be0f0c66a8a4f196e409c51c8ad519223a8467a4cb396ae367469a8bb716ae42bc4f18ed5198a33a44a68b191c992ede6c48d7b170e27bc82f83c319aa33646ad90af176e2fec6ee8cb306e643ea5dbc87519ae0b9c6548d891af63f7c5c38b5720be0f0c66a8a4f196e33646ad8ec7215e3b5466290bb1932413c87c8c3b176e2de48558c8d1c06125467a80811e7135ee7638e5b16ae42bc4f18ed520be0f0c6ce84e715ae2b4c6008d7b215e30045ab8ad313c63b54662800d138a328c66b8adb162e30347268e11160233a256dd0af001a328c5ab8ad313c63b546628d9d1a6a33a44a68b191c9935ee7ad8abf1ff634d46298b45168e2c6472682e70af221d46518d7b19ae2b6c7088c3b174e2fbc6088ead1b762a7420e8b8913922ae46968a830bfe35dc6d54ffba15e30044f18ed5181a3fec5ab8cc519d242bc6068b17164e2b4c4f18ed5160239346518c729ff73844360851d194634a42da8ffaa09f2d5c85789e31daa3674662904e9d8f2d5c85789e31daa36246ce8cc51a2632d46448c01196e3b1c8578d89196a30045ab8ad31b3e344c4f18ed51b3a2edc5d68bf321f232cc69a8c9911823612763cec7187633f44e28cd7209d33f68578c0115a6278c7ad8abf1fc93b1e5c390ab183a380a827ce0f1aca30348274adba15e30045ab8ad313c63b546ce800d0d823d6c7078d65181a2d1469a4d859a1200347ad50af96ae362466290bb1b3a139c6ac90af1a6a314c5318bc11b0a2b6c2308ec719fa2b6c39086e51726139c5ab8d9d1ab242bc6298bc114c62efc4ed8adf17762e1c73f8649133e022474f8e9b1bee3e9c5d190a70c22380273fcb5709ce36746ac90af18a62b6c1958adf170e2eec49987210dca275c5e08cc521763ce41b98e7f1cee37cc3cd81eb1bf237d471783991ee537ce56d8b571b0a139c6ce8d59215e314c195846115be37cc66290bb1e720dcc5c38bbb1cee3144763872113de2e4c5e08bbf1a6a276c82f83c319aa27646758c8d140e334c20e8d2d120634fc7858e891f4533f66898cb515a62acc87c8d1b17fa32645728cfd19523ce41738649133e37b474e8c331bc9281e82f83c319aa33642d48d21098a16bc5034e7796ae36142738d9d1ab242bc6298adb0656118456f8df306e62e1c763898f13de34d44ed905f0786335466c85a91a42276467582b707da334c64684c50b5e39dc5c18cdf1e8e31846488ced1dba179c30b8e869cff2d5c6c284e71b3a35648578c5315b60cac2308adf1be60dcc5c38ec7131e27bc69a89db20be0f0c66a8cd90b5234844ec8ceb1cfe0adc1f68cd3191a13142d78e7719be3d1c6308c91148233b48778de89cff2d5c6ce84e71ab22b6c56f8bbb0e422e1c60e8e029d1330747008e890a2239fa669d05f078633546468fab16ae36746938e5b198a36ec1dc8ce9129a0b547278cd31c3137ce82f83c319aa)))) (q (q (q (ReplayFast.packedGroup 6 0x335466c85a91a4233044f38eb5150a2ca45978f350dce2c8c61489e1137e2dbc6ed90671bd23ffc67b8d23191a1c041f384e11f86356c29c83b9024633246788d1c96df279c5948b2f1e6a1b9c60e8b6e982f2ca45978f3506e64332542ca851cb6344c71e8c89196e305c5948b2f21a63cd26afcc1d1abd2a1657983c31b762e3c4f38b29165e3cd40e48e749e632ca45978d791e6938f671e8b29165e3cd45c08b8b13da0dcc73a4e3d95e60f0c66a8cd90b5234846b98cb71c7a2bcc1e18cd519b216a47988c9f150a32246898c8d159e34546d28a4f15ae2ca4597906f12ee300c5eb8aef0292152c58c8b6714621b0c1b28ca91306289c7568ee908460b9c7e1897b1ba23d546294e3d95e60f0c66a8cb719b216a46908cdf1c7a2bcc1e18cd519b216a46908cdf147a2a1465b8c891a2632346608b29165e3cd44b3814d164a2c8458f816106361e9c57b8bf91c522fe45428af3078633546448d13191a1e9c0b08e5b16522cbc79a814d151628f45948b2f1e6a05345908b1f15de307c7af8f791eca3c8c62190f320dd2a2e5458bf915e60f0c5948b2f1e6a2c9459080070a3a3bbc6338e351fba1ff46878dba95172a2c8378bb905ae427a714ca4f1fe22ec481e8c1f18860b5c8378e290d82001c5e68eef14d22dc48618ee09c7b2bdc6448d131c7a3abc60f8bf9150a2bcc1e18cd5191a3be40038c229d5f38f457983c319aa293c5948b2f183e3cd40a68ff09eab374c0898f549b4b2ca45978f3512ce36948084f31950a2bcc1e18cd51912344c6468f31159e3452798ca8515e60f0c66a8c891a2632344bb8c0316522cbc8378acf1e623abc5428af3078633546448d13191a3cc443b90d719b216a46908cc114d243d44708a4e9d5f3f0c629cbd715e60f0c66a8b29165e3cd44b38b25163e33446298c571f66293c56b854b16322d9c3618eaf15422a9c7544f31980606047988c831dd9435e5428af3078633546448d13191a2ca45978f3512ce2b3468a8273149e28fc60e90d69a2b25dc6018b21163e192c4268e291a2a2d9a611ca3d16522cbc79a814d16422c7c7bc8f65188641bc3258e289df32fe45928b2115de3bbc77c8f5f15022a0c3338c230b922ae271eca3d16522cbc79a814d1c7a2fe45428af3078633546448d13191a2c8458f864b1b322fe46448d13164a2c8436080070a3a33bc7778efb18ce2dc47768bcd1eae09cc57983c319aa33642d48d2119822a146468e5b16522cbc79a86e714d227ac8218d39173a27cc5cd8c431c3a30a473a4d3996522cbc79a86e715e60f0c72d8a8519aa32344f59043029a2c8c84f8c431fba387418f8d389eaf2f345978f569b3336640498e289c7b41bc5dc82d71eed2a2e5908b1f18962a2c6cc4eed964a2c843338e349a1f2c7c5918eed1a1d2a165428e3d20e22bcc1e18d131cb636ec5948b2f1fbe41bc6038b21163e2f4c09a8ecd1c4e024c6cc4e3d98fa322471e4e27963e2c8c28e8c671a1e0c7c7134a8596522cbc7ef906f150a2bcc1e18cd519b216a46908f351d7e337c6358cf49d9b301c5908b1f164604d47148ecd0a393afe5948b2f20aa3cd2766cc671a1e0c7c7134fdf96522cbc5608f34950b07845428fc3159e22ac601907116522cbc79a8af307862c8458f8b671a121b047148e11026a36ec72d8d13191232dc1928cb51af233d2838cb29165e3f7479a50f596522cbc8378f3512ce3694515cbb5148e3d7450b8a2a97533c3c53490c31eb92a165428af30786335466c85a91a4233045948b2f1e6a1b9c5c08cb71752307447090f5148e293a5d4c87717512a165948b2f18d63cd26d2cb29165e41bc5428da4942338145088dfc9bbb2cac5988d4998ae314a78cc31f1e31377e85789671a762d347d98c5693e70dcc59c4c39a0363f0461c90149ad333642d44fcb964e2cbc62d4d9d9632196c6df4b6d96da3672551caa31b393cee79d8d9c9b4b36946ce503ba0763672524ca491b39435e86b8d9c9afb35f46ce506fa0de3672693cd271b3941268248d9ca0c341846ce4a8b9516367268fcd1f1b39314e6298d9c98bb31746ce4fbf9f7e36726accd591b3939660408e589f03303458e844d1f013d765da8a471ed53fd63068ff50fb2381283dc3ed1c592f062f38bc120f5345e8078cc11f692a5e82f8e75170e2a5c663823b11563d146484a979f6a2a5c7ff4fc19b3a3f0468b8b511831298e6ce89ef172627644b384e718a6298c8764d9d8d4a36724ebc9ef13ae3d7449483731d892b8e4f588c71bd139866548d809ff722ac3f98f4c942f285c7b5504f980e04d47074a17942e3d8a5b4c7070ef23aca6c5cd8b16d13bb625b8e26a0f335e46ad4d89957e3d6a712cf4718c23892793c55b057235926dad0af12ce36d257bccb7215e05346908af69ecb42bc0a68a3d17723d9258bcb0d19d134d68578967147e2ecc4878e8114ea3daa5fdcbfb020e38425e6cab1155e2f32550caa1153a3ab250ed05f04463f8415b8bbb1712357a731ca811506398a579caf315de2bf653d8ce896db2e3c5b64d41a0be2b0468b8a7b16a236747e08c189af7175453d8d9d19d22cac5988f3aa16342bc4b390b0a15f2d5c6ce90af1daa278c6bd8ca31a822bf428e8a1d1a6a2c5c6948f271a822bf428e90af16ae367450e8d351a52362482f83c319aa293c65b902720f2) (ReplayFast.packedGroup 6 0x350c70a8dd1167a3172559cab320be0f0c66a8cd90b5234848578d7295672e4c6978ab313c633145ab90bb1a4e3ce482f83c319aa33642d48d21215e3dc44fc8f13128e0b9c58c8f471c4a31846e18d131ab632347d58dd11a8e2cf45eb84c518ba3cd465e8f0319222a948438c1d194233ac5148f7e9b8742bc8754f039e06291c6754b9389ce34bc4f18d59156631346628b572176349c79c905f078633540a4865b1726052469789e3198a2d5c85d8d271e72417c1e18cd51a26323428a8dc2972731f46448c91196e3c0c5c98fef1a5e278c6628b572176349c79c85151b853fbe6468cb5177a2ed45238fef1ed534be71e8cc516ae42ec6938f3920be0f0c66a8cd90b5234848578f7113f23c4c1738b191a5e32c46628b572176349c79c8f7120be0f0c66a8d1b1a86339a658cdbf1c9a16d46b98cb11a8e38946448d13191a14546e18fe714aa1b0c7368d29129a3cd2693d05f0786335466c85a91a4242bc7b889f91e260b9c58c8d270f8e36fc68d8d469ee33c4c211905f0786335466c85a91a4242bc6628b57217630847b88f391a4e1f1c6b98cb11e8e38946448c611a26396c81e905f0786335466c90af198a2d5c85d8f711e721f1c6588c891a4e3c4c1738b190c722ad46ad8ad31b7e394c57d8ce8a07b32347d58d2f15aa2b4c6488a4f207a43845c78eb5212236ea7b8cf711e260b9c8578b1920be0f0c66a8cd90b5234846b98cb11e8e32246308d131daa417c1e18cd519b216a469090af1ae63d1c6308cb114722b545698c91149e131c5cf4ed59a5e323428a8dc31daa36fc32d8a451921350e76a81a51b8529165228f03173d34be78982e716323eac0a48dbe973f2e7c5714f71a0be0f0c66a90af09ce278c5598d5905ae32c455a8a4e9e27417c1e18cd519b216a469090af1e2635cc7124fef894a3fbc6758f709fdf129409f90af13b23fba789d05f0786335466c85a91a4242bc7898d2f20be0f0c66a8cd90b5234848578d4313f232a46a38d1b18063262697ceb51ae63d1a6a1cf131a8631b46978b9b17163b147998ab91842417c1e18cd5204e417c1e18cd5215e29145cf8fa1191a18e486d8ab71ecd3e866898c89196e2e02813cc91204e3e8465d4ec59716417c1e18cd519b216a46908cc11ffd34be7898d4318da417c1e18cd519b216a469090af1a5e2ae475a8d731e8d34be69789ef20be0f0c66a8cd9215e32d46ad9027191a27fc28a86391d8a051c7998f7895732a0c540857b15713de66488a451ece3de45d589d69e67196c37e8f329e272e1c7898c21207a139c1b989ef170e39e47898f4b14c20b5c5e18fa49e9735645418a811a562acc5698c011eb62afc55c4f139952350c5c389ef06e63c4c82f83c319aa33642d48d21215e27e47a58d4320be0f0c66a90af1f1e42bc870905f0786335466c85a91a4227e46548b8713de0dcc5c188930ba633145ab90bb20763b547f38cdf1e8e31846488c59183a3fcc79c503b9766139c6ac903b17861e6c83d4f8f991a344c8754f4b9e96351c5fe8d1b19313d2e82f83c319aa33642d48d21215e27e41b98a6109ce32d45278c8d1e96346c7f38d5917861e6c7c7503da0be0f0c66a8cd90b5234848578cb11a8e34bc5274d43a15e417c1e18cd519b216a46908d4318c235cc7a34d2f93de2e4c85789d9177a34bc521903d14ae0dcc7c44d4398da350c857814920be0f0c66a8cd90b5234846488aa515aa16bc7f28dce9e67417c1e18cd519b216a469090af154a2b547f28dce9a8742bc0a48fab20be0f0c66a8cd90b5234846628b572176139c6a18d7319623d1c5278bbd21c2291c75a8f331e723c0c8248ceb18ba42e45998a631eba3562799ca83150221dc55c4f899e663e226a1cfab19522b4c8688d2b215e417c1e18cd519b216a46908d471ae629147a38d4317fe3ad47508b809a873d1c5698ab3215e3d6c7ea8abf1d6a400c6a14ceb93de276c4ec8ceb209243b4488853f1d1e2e2c6e38e8501323c147d64e8f9d1e3b7430684651bd6431c7b450eda0922ef44f78b93215e27648768f691ed611945cd8e7d128a3a0c7438f9b146d3a3e09f80fd1f5b37ac53f8f689cfb27bc5c990af13b627646758edd1cfa3eb47474dc389ce370c6ac4af3a15e43347ff4fe588ce35cc7f24e3d9c7a2bcc1e18cd519b216a46908b2316523ad46b98f4696532ca45978f35150a2e144f88e750ee6307483e4b23950a2c8c79890791f853cc65428f31164627f460b8af3078633544f88d49149e409c65b8c91091e350a6a4cb8516522cbc79a89671a913cc65428b23182e38f457983c319aa33642d48d2119823d2475b89ff1fc232446ad8f31091e3f0a6a4c90f176628fc69a8db71a9141e671e8af30786335466c8b29165e3cd472c907913fd2c8e60b8af30786335466c85a91a4233045918a6916de2bcc1e18a851646335466c85a91a42330471e8fe1170a2ca45978b2d1e692dbe0cd8fc296471eb47e18a85182e38f457983c319aa33642d48d2119823d245948b2f1e6a396475b812b19212a1671e8af30786335466c85a91a4233047a48b6316522cbc79a8b8713de0dcc73a4c179c7a2bcc1e18cd519b216a46908c171d6a3d1c6b98af30786335466c85a91a42330471e8c171ffe2a144f38b29165e3cd45c58e74950b290471e8c1713fe344c72d8af30786)) (q (ReplayFast.packedGroup 6 0x356c60c8a3f17663ed469a890f1b6e2f52693cd2713de2bcc73a4d27898a368c2d48d21115627bc73a8b871d6a35cc7a34a77915639d45c38b8b1ffd2bce2628da30b5234846608f491156276c5c38b8b15e6401a849cf491156276c4f78e75170e2e2c5799006977b2ef46ad909295672acc8668d5aa13f18e46634e599f82377c0138fca9c7b389457e8f810ab63cea866caa91922433471e8b8b1ffd2aa67a48eb716c2243c7da4e3d93ce39d2697cfcf1b8643346484d5fa01e40445ba4e239c46357a515cf1314552ea67898ba8942334bc5084ddf9c7a377a7facd2f1fe928666978a18942f3c4c50b50d59552435282fce5920bd3316662909e93c7278c53b4ae395522b8a808cf1320212f666628bd8971b349c5c64c2f9e2630ba7d9cf131f6532767898c9c9af335e482f4e8d9d1a417a836ce3d20d94216842905e9817302c82f4da19a4e3682672cd2719c9415682a905e96732ce482f4e099c12417a56ecadd20bd2b06560905e94bb297482f4c6b98d6417a82ecd2720b9419671e9064a1bb437482f4cab9c7a32aa62fcc5f20bd2f6e71e8bdaa0b73c4c82d502ba056417a7fccaa91ff1439e55490e6a0eb2aa483a50cda19a417a859ce232165378e5548de2a12f388c84b4fbd9c7a3ef2833d06720bd40a67899028a047408c82f4d6f9e2635ba831cf1320c5406680c905ea06b2aa481a4cd199a2417a834d06920bd3bd677a905e9ccb38f47324de9955237a25b0cf1316c1288e511905e9fe333147f84c5b9c7a316a73ace7520bd3f767ee905e9f1b3e3482f4e819d02417a6ddcdbb1cb532567898c949b6f3c4c6db4e719c7a39c2739ce3d1ce53ace71e8eb29cdb38f47364d4f9c7a353a758ce3d1d613ca671e8f2895f338f457c4c8d991a2da269dce3d1a753a6674c905e969b38f45a64d6d955235b269bcd271a6d29e66978a789cab349c72a4f77998a3dda7b6cf131ed93dae7898f6a9ed33c4c7b44e2d93c638b27b1cf131ec53d867898f6093f327e42644b5796ae384a696cd271a5938166978e049c07388c7014dfd9a5e37f26fdcd2f1bf537166938dc49ee32aa46f44de79ee2379a6e0cd2719b2368c6798dc1171e0d6c80a8a751a6d40de6e19036978338f482f8c4b1bbe3f2c0138bc0962b417c0b08e75170e2e2c7ff4b0d9c7a2c3458a8eb0a0af33545a583c30ab2406a850ca27214127fe5c38b8b1e893eae2628faa9a27349c5ce8b9b1a5932d686e905e9cb7396c5b4cb69196a344c63e89ff1922415c2bd90ce96d3344c63e89ff19222da45c08c89196d27fe4ff8d1321d6123c82b49ff996a04ac82b50eba1d62ecc4ff820120ad43ae789905f21d628fc4f78c1d1b6e324c5c58d791d023ce42f38bd49e0f005463a8bd71632402c6b38f0695732b4c58c8dbf15720b9a5b4d0dd20bd433e82f90eb1a2627fc8678c89196d43ae68990ea97ab38f46ee8bd52175317671e8cab1b7d33d671e8b4d19ea38f45a68a6d18ba41ba67acd1f165642ea6e1ca031f69351e71e8e251a9a2b3c12f8d471c4a35346258dc319ea2f8c6488e3d04be38946a68acf16d238f46258fb504be1fcc7128d4d159e30844f78be906e62a5c80a8fcb19423e7c6558d171bbe33825b4cfc120da3f9c3618d0919522da26e1d01b1c7a399412f87f3159e30844f78373152e328465482e71c55351e7e0906d1fce1b0c6848ca916d30b9c7cf8e71129a2da25f1cd271c7a3f0466c825f0fe62b3c712823b194232a46728d4119e6368c16a8be299eb38f4789825f0fe638946a68acf19ea32dc64485a91a4233047da8c91047632841b28ca91a7a351c626906d1956370c6ad8b3d167e2cec63090111cde327c54c8bf71c61351e3f9825f159e16a46908cc11f6a324411d8ca11a121b041b28d3d1c4a353467a8cb71912351c4ed89d915062a040958bec9a8f356c6a38c61180a38f47898a3f1a42330467a8cb7183a4004858901b193e3ef43c58f6916c235947088c251ffe00ac5ef8e329a8f1fcc12f8acf0b5234846608fb5192208ec6508ca905ce38946a68dc3129a196c7274fab99422a6c6e94dc39c7a33d465b8c890b52356c6908ddf18c335cc67a4e2596562cc479d4b77a0be279c4a28b8b16ed3d7678984c71eb9317659890ba9b2731ac82f4bd59a7634467e58c5696d338f458c8b691c99424e52590929ad730646908cc12025294e4fc8a529c2b385457690bb18761b441788d6b159e239c3608d111fce32a41738e2a9a23239c6888c0517ae0bc436888e717aa289c64b8beb163238ac75682e7154a32a47788d929a2315e47154d6ba0be2bb46b58e5b06e634445c98c8d20aa331c7e78d4d07863f746dd4e159c7a1b047938aed1c2a090c7384e159c7a1b047938aed1f0239c26a1cc0d0486383a688d05f06e6408c5c98c8c9ad7417c6b58d131a9a27fc1e18d1113de302a64bce3d180a2f5c5768e110ab61e2c7598c09192d2e4e6798b8f17252ace82f8c7d13fe43346484b939a4e335467983c3179630645268d2c93c70d9c82f4d2f91fe417a693c29720bd27e621b905e9ee3033c82f4f1392ce417a5abc65f20bd33160a6905e9c47088c82f4aa98dce417a553caa71552388a857cabf1eb5417e82f83c319aa33642d48d21215e33145ab90bb09ce2c6478982e71ee227e46938f391a5e278c6ac8b931566) (ReplayFast.packedGroup 6 0x399480a8b1d18122d54644900f1ab635cc6d18af302923ddc66f8bd7159e2bf44fe8b09186725dc6bf86c31952108c1738dd1160642846e94b099e92406c75a8eb713ce3bce5f18c9093fb306480d8ff520be338c4f38d469eef2ee451e82d71eed39966608ce11f66403a6becd7d1cca2f6a5aacb5507fa406c4fe8d7d1de527f64fe8e73161127f64fe8d210b5233645aa81eb169630cc7128a9d1632328c2cb85791e8e27f469085a919b22d540f58b4b07fa406c7128d551ce221bc81086d11a812a7672780c115f93d1e4fe8d210b5233647ee8cf296ab27f45aa8f47201e34842d48cd9153a30646168b5117aa3e1c6898a9d16122d4480a8c0d1f0e30645ea8c2d1c4a39cc7798b1913fa2d547a3900f1a4216a466c8cd51f0a14743098f949f0b413c3098d291f0a15e478b8d0d15fa06947c890a9169630ec45b876d16b23814508822f02ca3ffc84f8de69a2733cc47a85450926344c6e28a791bfa28644fd823f14fe039c7b18c35145e28b428d89f913ca28225a8cc2d16a227f469085a919b230b48428cf3153a29b459a8e25161239cc7798b190da22bf44a68f27194a283a5a8cd4f203530b654e8bdb13fa2d547a3900f1f7a3e1c5368b3517b627f45aa8f47201e3ef480d8b091ce63bcc58c8c191a4216a46168b51129a283c43a8cd71e4e30ec6e04f87a0362a7460c901516a229545848c0d1ce63bcc58c8c2d0f8e3e1c2268b731f023b8c5628f1f19463c947c88a0f16222c043d490b7195d2c265608fc09b17061c6c54ef397b641b45608fc0953b27bc28a8a6114a52d566a08e2515fa2b3c7b88b551a823dc45678c051c4a2bf44698a9d17ae30b46548ef11de63bec7f3901715fe3c3c2728b0516162c2458c8c6f184a2222637ce4d10ea07fc66b8c6f1dce38446b28beb181a40bc79d8aa502ce0abc6e68dcb179e391c17880551ea52d561738b5516d21b0a5aacacf11a6405c5828b5493fb2e044fe905519be2b3c7128afd1ee233dc3618ca905ce2da267bcb81196e27f47b88e2515fa33dc82a8cdf159e401c8118f8b13b643ec6608f491cae3f9c5b38c6b159e33745828b191fba419c7268cf3172215e443a8c1119ae325a635ceb50faa293c6358ab121ce338a67bcd73170127f65608fc09d6b3d245b18eb71d6a27f47e48cf6a053416c5ba4dc18da2370264ac7f919292f2e5c781c9179634b257fcb6715fe3d3a5ecc8c117b12fd66b48f489fc73f8c5fa90291cae3d2466087ad201d40a68148cd5078638945018d4d17ea3f8c4f88c5b145221dc75c4a29921e288a4f8c9f1205233541e18e251406353469d8b2718ae2fd47f18a29146a21dc75c49f197ea11348148cd507862c745368e571e92330469085a91c4a280c6a68c411fc639944f882e70af23c3c61c903314f635047048da31586331a4f8cbf5205233541e18e25140635347328e571e92330469085a913e2292c5c5902b1c5628e47464a359766243c6db502b95e640ac6d150299cae40a46608f48a053348466c85a89d0333642d48d2119823d225face5717ea3d2474083c3203638945018d4d1f7a08fc4a2902919c13a0672b8f49198234842d48cd519b12e767b58f69173a2e6c0808bd501723a0451a8e9897eb395c5fa900f1a4216a466c8cd50786406c7f1905f0af63ae25faccc11e9129d666a83c31c4a29d45f48ce5152a40546798c4317e92a7687d8d409ad335a46604a9f953e2a748394e67954e399a680cd011c3d2be67398e251c1e1b0428e8ca316d22bf265bccb7170135a66b48d209a6f004469b4aeb99e632327fac0ed1fe9353e5308bc70c923a627face2517d202245ea88cf1fe9368666a83c3187612542c28da0a133279c6484a9597862ce2632c4ab159a08ec5eb8c65152a2a4c7a786c306ca32a45138b1308463ab458d866f2132353a632c4ab159a08ec5eb8dcf18ca27340e68aeb0fe62c4c57c4b8197022e2c4f68e750ee630747404d8b804e2f52557cbd51e712f6e7128d4ca1f73d1c8038fb5185a389457e905d97fa2b4c58c905d16322ff45eb8ad315ae0b9c2bc90fb19523bc48178bdb16ce2a943bf8bcea0bb2da472686c3160a33725c9cad315ae0ebc2da8dbf05ce31cc5f7902e9e8f3d1c6008ac11f813d1e7da8ad31c4a2bf46a08e7316323d1c61d90fb1c9a2da4580851d1ac943ee43a8ca318e6335c6068d650ab639c27a3cd411ce6389457e8f4720aa337c69085a919b23ed45698b1921f635047128afd0d6e3ed46518c73182230346798b931ce22e3c82e901ca1f739346df8b69129a150487d8f3a9b43406c6d08cf2956329a45588aaf1b152f6e5ed90d09e8f3d1c8118fd51d6929d67128cab1a9934de5c7841d1a6d32be3e38b190fba39cc6578d651e7614742268d289ce738942048afc9a8734243608ca91c4a350c7398f2715f93dc638387791e7532767128a051a9a3ef464e49e7a036231c4f38a41183a3dc2709d0fb16692da62048b191b7e39342da894d1a523aca639cc01081221d46518cd718e6156c7084e5b93ce22b47b850079c4a401a579ce250e4a2bf27dace25195605b40458aa31a992ce61b98b3898fb2ee416b8cc4944338944558a21200f097c57e50358ee240d24efce2503122bf24f0cd2713c2277c2628da30b52323466a83c31a4233047a4823b13b6401c6488c7d1b86))) (q (q (ReplayFast.packedGroup 6 0x12546a18a5115fa1b040038ffd19de2f3477b8b0b12ee19ac71b4ead93be3ab45024b0b9e9a2c2c70c4a059fce28145ed8f4514822b3c4ef8f7118ce38ac43a8d7f14f62b746148a5b1f822f0c7329085083a09545e54e65959e3dc46338e2b05ce35d478789db163230647f38bd717aa40547328c091d6a40bc15b8ab1143a2e347e44c2999e60a8c59b4add996e2f6c53d8fc11786298456789df1ee2319c71588751fce2b747c68c290ee62cdc6798a4f1cb2377c74c8fca948332dc7e08cd9149e16a451f8e59176a285c5e08d211982338a7e4c53d19c52cde44883b90a722cda7a2cacf140713144ef8e25140528164ef8e25140a13145678a02940b277c5028acf1b01280e65087f315f9281681b8cc1140a280c7a28d210b5233647e08fc918ce22444ef8e2505460ee429c8a41166e2bf2520c87514813f2667982b716d93d165b18f451f91357e8078e591abd350e4ef8c67180a350a520cf7115b1319e65b8b8120363f9c5eb8c8916aa3dc48038c6716322b3c5208acf200e319c7b88fe716aa3894690900f0b52368c56c82e7195236046ba8d6b19c240a45fb909b09ca2bf2520ccc11ae63ab45208cb71e92395c4ed8acf16aa416c7d58f491cae2b3c7b88ad91ad639841734fab9b4616a464f8bf719323fe45584a419ab6368c56c81491b0215e443a8cff148232647d58be1214129067a48e5713b62ac475a8a41118e396a756cacf16323dc45eb8e250d8632a451382e71c9a36fc0b38ead15fa30244a68eb29ad735ac71290bb1f7a3dc44ed8d4f14f62f545618ab11d6a291c2638bb31b6d35ae60c83731a5d319e65b8b8118ce2b347b88fe717ae32245aa8e2521162c646ce902f05ce2f8464c8b671e1e19ac6d185a91ab634846b58cc11ae642ec75a90c51f7a2d82633cacd1ee232a417390071b393f9e5eb8ad715963f9c3618a2718ce2a9458c8eac98cf3dc45fe8acb1fce34240068f5b157e1b040848c67163a337482e8a510c96383282ecc67163a3dc4712905d15f942666e1909899bb3dc465482e71c553f9e6338b1d17fa2b2c7b88ad717ae2d547128fe719ba2d9c58c8d892072066c593800d138a3c8466b8a5105e212545e74b279eb623845938e711c4a3c846778fa9179e059c4bd84951c2e2c2c57e4e718d8239c45a28e111aca304461d849515fa323470a8cf31a6e316a81ccb1918ce2c745658f7115ae2f5c81790391ee22b2c5fe8c67163a3f9c5b38c8f18ce2c745658fe720722ff47b88d8916322b5c5eb8a271d5a059c6df82e71dee383281cd0391632319c58e8acb1ee22b5c5eb8e25205e307c6bf905d15f9307e7128c1f14823d0c80d8f7115962ff46338b1d1fce362458c8b6715ae2f5c6488c8f144e2a847568cc320d62e9c6068c1102ce16a479d901515fa42d466c8649187634b46795039a0362b2c5fe8c67163a3f9c60f8b6716aa25dc84589db1b4616a469090391982395c55889eb15c635b43808ce2a05f2a9432d902f1511323e49c857915b22f3a7a1d01b1ee22b2c5fe8c67163a3f9c6c48c1f16ce2d5481b8cc11a4216a46d18d810cd63d0c80d88c7191e32427a1cf431482323c6484f43940a280c7a18b63184a27ac4568de8984b323c6484d89a03e1acc6c44c1f96322e046338b1d15963f9c6708b551ae634842d48da31b023ad45fe8cd919ba3dc45eb8c1f138a335c6d08a50983f40dc60f8f7115ae3d6c6128c1d157e2c9c59a90151182288c5ba8ce3175a144484b8b9916ad2c9e5938c0d15421ef428e8f5912e63842550caa120123aaa58ece2511a62bf2633cc67163a2c9c7128afd17fa2b2c7b890071f3e337464c84e5160a39341738d2b1df63c3c7ac8f5a98cf389457e8bfd15963dc456b8bd71e76319c58c9007129a39341738579195240245508c991df9319e52a8f3b1c4a2bf45fe8acb1ee22b5c5eb8b19200e253472682e70af232a47788ef7205e319c55090a11bde2bfc64c83af154a3c3c77e8aad19921dfc70683b9179d350e24a8d4294a3389457e8d651c1e156c6068f3a949b29345288b8f00223952727c90f19c53c665aa8d271cea2e1c75a4d2d93922e246964b079c4a2bf46bd8f711632052485a8f3b181a2c1c0a486c10a3a328c6778f191c9e2c0c70b4b079aca2c1c5808e4f0af221d478c8fd295f33dc47128acf180a2bf458c8af915b2052485a8c0d194639c2814d029201d3ed60ef90849fc7322465b4d759fc635d27b8cf711f823ed46268a67201e2ed46be8a3f183a3daa7e4cfc91e8535f66708b8114ce34842d48d7d203631347da900f1eba312c5f48e25206e370c6488afd1c122f8c61b4a67970235cc5c08be91982370c81b8a671afa3ed45aa89e71922331466f89e115462f5c56a8be9206e302458e865b154a2a1c7d484671cc52a8e5518b3d200e2b547128b190cb62a946e88f0705ce31fc6548a93194133165dc82d719893fd67fa905f19c53ece5c08fb31eee403c66f4be9970230647128bdb20da3f046be901b17d22f547da89fd16122e045ed8e2520da3f046be901b17d23f2c4fe8ddf1ae634842d48c4d1eba3ed460c8bd51cca405458e8c0915fa3bcc7fa905f1a8e338a779cb551b462bcc7a48ef3159e2f5c0a48c329de73ad475b8ef2961330bc60e8d6e93fb32dc5c08fb517b641b47e08c191c4a35f480d8be917aa) (ReplayFast.packedGroup 6 0x33625c0ccdf1701323666a8c8c993f327c65b4d739ae62e027e4ccc11f9241d65c08d73198241d263dcbd70cd62a942558c7b16ce1b0c1b28ca9214229545898edf0846374c7588f5190c63d4285dccd5170233642d48d2119bd3f2630b8fc895db3f6479c8aed2175282e5958b3120dd3ad666a8cd90b523ad46908cc094c333545308a0b13de41946218cd90b5234846608f4920aa0dcc55c4e919a762cc47488c5695733234605814915722d8c5c58e74a09f30448274a0b94c2310c5058acb17fa32646849065215d428633790a094c333545c08cd90b52298451e8b3894c334846b94a3d947a27bc1b98a6116a52f1e7f68c909673282c8328cd519b216a46908b81215e33046b98a5516720dcc5e3909317fa2b2c68490d115fe3ca459581e11a3d42be0068e6317fa2b2c8574a0b99aa2e0466c85a91a42337a66accd516ab0f0c5c08b551416368c2d48d21200e3ddc66f4a0b9702282c8038a4d198e337c61d8c8920262f6c69d8f7105ce333c6658c6d186e2db456a8c1904e60c6c6af8a9f17f2399a60ccb8116da2a945269007186e282c663901317b634ec7b88ca31cc6306466f8d210b523364579814919123f0475a8ff52036385c1518ba496db2e045269007186e282c663901317b634ec7b88ca31cc6337c5b6900f19fe2384668901a99ff2e045269007186e282c663901317b634ec7b88ca31cc621d467f82e71de2337c69085a919b23d2472b8e2515fa30ec5798bd11695385e5c08d3b1ee221d467f8579200e293466f8d210b5233647128afd18762bcc0a48b1919123f0470b8b3710c633cc75389c9056e2e2461e90469ee32e045268e2515fa2bcc0a48b1919123dc47e090071b7e3944569894d185e315a505cb81200e29346638cdf15e6052458c8c891ee23f045058c3717822e045269007186e337c69085a919b2331c7128afd18762bcc0a48b1919123dc416a89ef06e62c5470f80bf199e36fc7288ad315aa25348078f3b1bbe2f145ed8cf3190e34ba5e0d0371e1e338c5ed82e7178236fc569900e974b2e9415b8cf2949b32247048fc09eef2e046448fc11eee35ca5e2cc891f822f145268bdb1832377c72c908520392db67a48e5713b632247e0903715622f6c72c8a2a98772e048038c3b186e32247048fc098772e0461d8af3029232247e0900716da32247e09007188238246634c41970229846208af319123dc47e090071eee337c69085a919b227bc1b98cd1206e426452985af1b1e0b0c82b4b6da0361ec41dc8ba518322db46798cd90b52348463e8cde974b389485d8ba51fc232247e08bc305ae278c7168bd514e60dcc7c64fe19702389485d8c89200e337c6638d210b5233646798fe1201e377c72c90851f953f8671290bb174a1eb47f08b891c452e965c08b1919123dc47e09007174a2ed45d78bb91776337c6638eb5201e2dd45698c5d1a8a328c2e48e6299a32e048038c891f823ddc66f8d210b5233646688c1914ea3ecc5ea4c89996e32245aa8c9d15d6406c7398d5b149e368c583858519e6124c61d8bca9ce739cc5c08cb71c4a2bf45aa90951b4616a46908d73200e337c6008f7116322b4c5c98e1316d234a41738f3b1a562f647ad4e1397022b4c58c8b55212a368c2d48d211ae633046008f7115d61acc2a085791eb636fc6ce8e4d21322d1c7095095960e3dc47128b190292425457e8c7318022b4c7b88b071632052484a82e71a563d6c55f8ef70c9635ec56b8aeb17de40bc7064b4b93b6387c16a886315622d2c60e8de295d732dc5758c9d19122d547128caf1b46356c6008afd163239cc3e390b515a636a479d4caf9af62bac7128afd1ee22c646574aeb96aa3f745754d4596322b4c3e38d44993b32745aa8e3d1fba2baa71ecc9d1c4a39cc58c8f7115fa32be6578e3d1602328c5074aeb8da212545754c9d96aa32746608d210b52368c66c8da1160d327680d8e251ce63dc45aa8c9d169e3ef43638bdb1ffe370c56a8d9d215a21d47e78cd7170e380c7de8bdb157a404a701cd8f0b5e380c8598c8d187633546b28b5908de2bf26e1d01b169e3ef45ed8dc30d8e32445238ae2969f406c7ff8c1d1702401c7b58a43147e30da7ffcb8116aa401c5d88cdf1a4216a46d18bb31af23ffc3258b06993b406c81b8bdb18323ef464e8b4f206e2f6c7de8c191e92395c4ed8e7320be08fc4a28eb520d23bd46038ba117362ac480c8f6d15aa196c5ea901514fe36a461d8dfa969f338c5a78d6f1a9e2f526b7cb81200e35bc61b4c9da06e2f6c7de8c19147e3274671823f1739277e6da8e4f16c1319e22983e719c5401e56790071ee2319c71582e719522d544ef8da30b5234846608e25190a3f9c56790071ee2319c715887519ae2d544ef8c8d180a29443688fdd19e53f9e7f38a2113de0dcc78c8d5715f93f9e65b8fe719122d544ef8da31ab63f045da8a3f0b523484660903717b639645e08a1719c532165c08b5513be368c2d48d211ae5277e63389df1ee22b3c7158c851b16277c5b38a0317c22f9c7568ce1206e29546a18af91f823dc44ef8c6717ae2c647158b73205e0b9c80a80271751350e5c08ead1fce403c6b94d8b970219ac2628af91f823ab47b889df18ce3f9c5678e2b05ce35cc670900f206e2ea46c58c1895f3319c24a8af89d5b319c44889df1fce38947b88ead180a)) (q (ReplayFast.packedGroup 6 0x34445768ddd201633a458c8ca9158240bc6468be10cd62bfa66cccd9184e293c4ef8ede99b342ec5308a4f19b2313401381871a2237745618ce899b3293c66c85a9147e34846b94c27a17629845278c2719b216a46ba8c4d004e061c6888ddd19d2402c5618edf1a422ac2561cac3158232326baca4f1aea42ec5278a61189633642d48ac1191a3d746908cd5198235cc6ef8aa9180639727aecf5d14c22a54621837321762b046938a4f19b216a48088c9f1a423a045fb8cc11552398c6bc887715d935d65158d749a23009c0c38d109ebb33642d48d211ae535e65308d791eba2f1a51fca3f14c22ed460e8f6a99531f1c58c86c319520b9c5558e2b1ca62bec7584a2b94c233642d48a2b1a423302527cedf2176293c5308ad715962ff45608c8d215e27bc3358aa518ca32ac57f90a1203e1b0a655c66b17fa2b2c655854b08622c5c6748b67161e3cb24f7d0af14c233642d489ef1a7633946ba88c7206a34846608b7719c533965608c8d15962b5c5eb8a9519ca310c5aa90d105461b0c6548a2705ce2954634908c94ab29547588b0d02922c3c6e850af94c22b046468acb15ae2f5c8578b190a9640ba857cbfd159642bc6c48a611582323466c85a91aea34847e48eb51afe32a41738ad8a15f2b2c53090af152a342462190d09a77260c6558aec9a23344469d50a183124282530cedf19b229847f18d5b1ff62ef452189ef1d1a290c5d88ff112d230747b04ffb94c23fec5408c6719b23f8c6ad8c4d13be3b7a633ccd914c22a047f18d5b1ff631346ba8cd90b5234846608edf18ce418c4f58ce303ae3bd24efccd90b52348466089df1d6a28fc60e85e51ed63da48318b9b0202338c64d9069155d2a067fd8c4d14c233642d48a8115062e046908a4f180a2b3411d8d732022327c5fb81811e9e1b0c63a8eab002a119c63f4c0594c230145278cd90b5234846ac8cf5189a35cc51f90111e92327c60181810cce32041b28d3d167641bc62b88b302023ce47b48d79098e35a46484b3b96762cfc7184c81959e3202602ca831502313466c85a9180a293c690906d159a08ec6b99011193e06047a786c318ea3aac00a846718fd41b6527906d0fba2bb46bc8d691ff23242554caa91922437462f8b62970333642d48d2117013fee5308cd91ff63f8c85d8d5b1e1e2d340f08edf19b216a46da8d2119822b345308fe31ab640dc66c85a91a4233045668bd7154a422c69d8bb31c9e2d8464a90c4a1173ad484586c31a1231d451386c1209e2d547da8c5b181231e281bd0371d6a422c65482e71b392d365a68a0b201633642d48d21198242ec5668c47198632a41738d9c998742ec8458eb51dbe40de7279036a18b077c6884db583c23b7c6da8cc119b216a46904db5959a33645308fe31ab636d47278eb521161b0c80f90c50bca2bb26dacdb5147e330c8588b2b1662423c6ee8f131936418c6714f139e262922858ccd90b5242c464f8c05159a2f5c80b86c31a12407c3608c0f1d621e2c7088beb182231ec5aa8a5d1919405e66c85a92162327c566901709ca33a26dacd9d05ce32a48458eb5206f40dc51f8bb31b6a2d846db8ce31446417c6278ecf0b79393e6da8e4e9e1f42ec7878b4d1416402c66c85a91a4229847fd90bb15623b7a661c1010ff23da2787cffb21763c3c76f4d759aea33642d48c91198643dc8204f0f9aea33645308fe31ab616a4787884d191a2c6c6908cc09e1f33642d48d21156335d466c8fe31ab633045588b1b191a2b3c56c82e719523c3c6c08fc91d6927ae4f590d5196a338a58dcab104ae27ac86a8cb519c5303e80f8c0f16362fec5508c091d653fee7fd8cd90b5232847cf8c0503c22b3464c8ca905ce36727cfccd90b5234845c04ca1969a34845058b8119d21fcc12f823b159a328465482e71b393fee66c85a91ff633642d48f9f14c2302c527902319b216a45308a4f1a4233041b98a5518163014262884d19463a447de9011219a327c32581811a0239b47a64ca394c2302c6028a4f098a21347318cd90b52328c559864b14ee21342628c05180e418470787e494ef34046744ab394c2293c6058cd9109a16a46908cc106e630145598ca320c22b0c6745023991a07844f78cd520460dcc66c85a91a42330453b8c051cc612f45e98fdd16a93e7e6908d729ff72d346908a0b170235cc7a48ce904be2d345058ce918063fec65482e7159e2c647cf8e4d129a41ba7a4ccd514c2293c7a48c9118be32d45b14bd3a09e04d45e989dd000d3ef67488fbd158621342628c051d623f6436182f7092a3d3454d8e1e9cc733642d48d211982398c53490c31a1242c45094e0fa0223424509ca13193d41865958b3120c22bb424a8e0f18223f745aa508f8ff2423a651c6c119462b62736cca91cd934062628ffb05aa3402603c8ab097a301a811d0231b262d8a7a4ca3f19b216a46908cc11e9227fc75b8fed146a27b469a8fbe981733642d48d211701423e0ef8ddc980f301c325884d211d29865308c0b1d6a09cc6ba8a6118163ad466c85a91a4215ec6608ab1183a41d276fccd90b5234846b94c0b93de0dcc60550a1954a2f5c33584ab15fe1b0c1b28ca918ea428476f8423002a374c7a88dce98f7213463d4cd599aa2fd2740ccd51d0135a666a8d691fd92ac64ed8ab0949f33545278cb696ab2d546dd4cd999aa) (ReplayFast.packedGroup 0 0x14c238245308a4f21762f5c6138acd19b2313422e8027030e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000002000040040061000000000040460000020040400000400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000002000040040061000000000040460000020040400000400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  exact peel_all [5,8,34,58,66,77,101,102,106,114,156,161,162,174,186,205,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b38,b50,b51,b53,b57,b78,b80,b81,b87,b93,b102,b120]) rfl
